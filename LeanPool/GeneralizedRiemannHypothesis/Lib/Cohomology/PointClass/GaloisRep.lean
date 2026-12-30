/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Luke Sernau, Anthropic contributors
-/
module

public import Mathlib.RingTheory.Ideal.MinimalPrime.Colon
public import LeanPool.GeneralizedRiemannHypothesis.Lib.Shimura.Eigenspace.EigenQuotient
public import LeanPool.GeneralizedRiemannHypothesis.Lib.PadicComparison.HodgeTate.HodgeTateVectors
public import LeanPool.GeneralizedRiemannHypothesis.Lib.General.Geometry.Lefschetz
public import LeanPool.GeneralizedRiemannHypothesis.Lib.Cohomology.PointClass.ProjectivePointClass

-- Adapted for Lean Pool from lsernau/grh-lean, compact edition (72fead1).

/-! Known result: Hodge–Tate images of point classes are non-zero and detect degrees of zero-cycles.
Only non-vanishing and linear independence of the distinct point classes are proved, without duality
or a trace map. The proof treats first P¹, then projective space by products, then a smooth
projective variety by transfer along a finite linear projection. Source: Faltings, p-adic Hodge
theory, JAMS 1 (1988) (compatibility with traces and cycle classes); for the transfer,
Suslin–Voevodsky, Singular homology of abstract algebraic varieties, Invent. Math. 123 (1996),
§§4–6.

Known result: Galois representation cut out of cohomology by a Hecke eigensystem; Eichler-Shimura.
Here the representation is a quotient of total cohomology, not an isotypic part. No dimension or
semisimplicity is claimed, only good reduction, annihilation by the Hecke polynomial and occurrence
of given Hodge-Tate weights. Source: Deligne, Formes modulaires et représentations l-adiques, Sém.
Bourbaki 355 (1969), Thm 4.9; Harris and Taylor, The geometry and cohomology of some simple Shimura
varieties (2001), ch. VII; Wedhorn, Congruence relations on some Shimura varieties, J. reine angew.
Math. 524 (2000).

Known result: Half of the holomorphic Lefschetz (Woods Hole) formula for h-forms and
correspondences. No trace is computed here. If a combination of pull-backs kills the Hodge–Tate
images of the Hodge classes of weight h, then the z^h coefficients of the local terms
det(1−zA)/det(1−A) at simple coincidences add up to zero. Source: M. F. Atiyah, R. Bott, A Lefschetz
fixed point formula for elliptic complexes II, Ann. of Math. 88 (1968) 451-491; G. Kondyrev, A.
Prikhodko, Holomorphic Atiyah-Bott formula for correspondences, Arnold Math. J. (2022); SGA5 III
6.12.

This file: Hodge–Tate images of distinct point classes on a projective variety are linearly
independent. Half of holomorphic Lefschetz formula: killed Hodge–Tate classes force vanishing local
term sums. Galois representation from cohomology: good reduction, Eichler–Shimura relation,
Hodge–Tate weights. -/

@[expose] public section

namespace GRH

open CategoryTheory Function CommAlgCat CutsOutLocus IsUnimodCoords projSpace MvPolynomial Finset
  RingHom Fin CommAlg IsLocalization Away Field Submodule Algebra Ideal EtaleChart
  CartesianMonoidalCategory MonoidalCategory

attribute [local instance] FractionRing.liftAlgebra FormallyEtale.of_isSeparable

private lemma isEtaleAt_bot_of_algebraic {A B : Type*}
    [CommRing A] [IsDomain A] [CharZero A] [CommRing B] [IsDomain B] [Algebra A B]
    (faithful : FaithfulSMul A B) (algebraic : Algebra.IsAlgebraic A B) :
    IsEtaleAt A (⊥ : Ideal B) := by
  delta IsEtaleAt Localization.AtPrime
  rw [primeCompl_bot]
  let F := FractionRing B
  have injection : Function.Injective (algebraMap A F) := by
    rw [IsScalarTower.algebraMap_eq A B F]
    exact (IsFractionRing.injective B F).comp (FaithfulSMul.algebraMap_injective A B)
  have : FaithfulSMul A F := (faithfulSMul_iff_algebraMap_injective A F).2 injection
  have algBase : Algebra.IsAlgebraic A F := (IsFractionRing.isAlgebraic_iff' A B F).1 algebraic
  have : Algebra.IsAlgebraic (FractionRing A) F := IsFractionRing.comap_isAlgebraic_iff.1 algBase
  exact .comp A (FractionRing A) F

private lemma hodgeTateMap_eq_zero_of_injective_pullback {p : ℕ} {k : Type}
    [Field k] [EmbeddedInQpBar p k] {N M : AbFunctor (CommAlg k)} {q j : ℕ}
    (f : M ⟶ N) (source : PairRestrictBijective N) (target : PairRestrictBijective M)
    (x : HodgeH N q)
    (injective : Function.Injective (H.map genericCoeff (genericOver.whiskerLeft f) (q + j)))
    (vanishing : hodgeTateMap j (HodgeH.map f x) = 0) :
    hodgeTateMap j x = 0 := by
  obtain ⟨η, lift⟩ := source.exists_hodgeTateMap_eq j x
  have pullbackZero : H.map genericCoeff (genericOver.whiskerLeft f) (q + j) η = 0 := by
    apply target.injective_restrictToPairs
    rw [map_zero, restrictToPairs_map, ← lift, ← hodgeTateMap_map, vanishing]
  have etaZero : η = 0 := injective (by simpa only [map_zero] using pullbackZero)
  exact lift.trans (etaZero ▸ map_zero _)

private lemma hodgeTateMap_eq_zero_of_span_pullback {p : ℕ} {k : Type}
    [Field k] [EmbeddedInQpBar p k] {N M : AbFunctor (CommAlg k)} {q j : ℕ}
    {I : Type*} [Fintype I] (f : M ⟶ N) (x : HodgeH N q) (z : I → HodgeH N q) (a : I → k)
    (relation : ∑ i, a i • hodgeTateMap j (z i) = hodgeTateMap j x)
    (vanishing : ∀ i, HodgeH.map f (z i) = 0) :
    hodgeTateMap j (HodgeH.map f x) = 0 := by
  rw [hodgeTateMap_map, ← relation, _root_.map_sum]
  simp only [_root_.map_smul, ← hodgeTateMap_map, vanishing, map_zero, smul_zero, sum_const_zero]

private lemma coincidence_at_image {k : Type} [Field k]
    {X W : CommAlg k ⥤ Type 1} (f : W ⟶ X)
    (injective : ∀ A, Function.Injective (f.app A)) (y : W.obj (of k k)) :
    IsCoincidenceSet (constMap (f.app _ y)) f {y} := by
  refine ⟨?_, ?_, ?_⟩
  · intro v equality
    have fixed : v = W.map structureMap y :=
      injective _ (equality.trans (f.naturality_apply _ y).symm)
    rw [fixed, ← Functor.map_comp_apply]
    congr 1
  · intro v hv
    rcases mem_singleton.1 hv with rfl
    simp [constMap]
  · intro K _ v equality
    exact ⟨y, mem_singleton_self y, injective _ (equality.trans (f.naturality_apply _ y).symm)⟩

/-- Let k be an algebraically closed field mapping to QBar_p, and Y projective over R with Y_k
having an atlas of dimension d. Then the images under λ_d of the distinct classes cl(z), z
in Y(k), form a k-linearly independent family.

Known result: Hodge–Tate images of point classes are non-zero and detect degrees of zero-cycles. -/
lemma linearIndepOn_hodgeTateMap_pointClass {p k} [Field k] [EmbeddedInQpBar p k] [IsAlgClosed k]
  {R} [Algebra R.carrier k] {Y d} [hX : HasAtlas d (algPointsOf k R Y)] (hE : HasProjEmbedding
      Y.hom) :
  LinearIndepOn k (hodgeTateMap d) (.range (pointClass
  (X := algPointsOf k R Y) d)) := hE.rec @fun _ L _ hL ↦ by
  simp_rw [linearIndepOn_iff_notMem_span, ← Set.image_compl_preimage, Set.image_image,
    mem_span_image_iff_exists_fun]
  rintro _ ⟨z, rfl⟩ ⟨t, ht, n, H⟩
  have := Fact.mk hL
  choose a ζ w₀ ez hw₀ using exists_chart_coords L z (toIsField _)
  obtain ⟨_, _, q, m, hζ⟩ := isReduced_of_etale a.etale, FiniteType.isNoetherianRing k a.R,
    @exists_minimalPrimes_le _ _ (.colon ⊥ {(1 : a.R)}) _ (ker_isPrime ζ.hom'.toRingHom)
      (by aesop_cat)
  obtain ⟨_, γ, hψ⟩ := m.1.1, exists_eq_colon_of_mem_minimalPrimes m
  have ⟨ψ, V⟩ : ∃ ψ : a.R →ₐ[k] q.ResidueField, ker ψ.toRingHom = q :=
    ⟨algHom k .., q.ker_algebraMap_residueField⟩
  simp only [univ_eq_attach, ← V, Set.mem_ofPred_eq, Ideal.ext_iff, mem_ker,
    AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, mem_colon_singleton, smul_eq_mul,
    Submodule.mem_bot] at *
  choose n Λ e h using
    exists_isNoetherNormalization (k := k) (ne_iff.2 (hw₀.2.imp fun _ h ↦ (h.map ψ).ne_zero))
  let β := γ * evalForms Λ w₀ 0; let c := a.away β
  obtain ⟨⟨κ, ⟨⟩⟩, w, hw, w₁⟩ := (exists_toAway_comp_iff β (ofHom ψ)).2 (by
    simpa [β, comp_aeval_apply, *, ← sq] using hψ 1), (⟨_, hw₀.map_unit_smul (toAway β)
    (isUnit_of_dvd β (dvd_mul_left ..)).unit⁻¹,
    by rw [Units.smul_def, evalForms_smul, Pi.smul_apply, ConcreteCategory.hom_ofHom,
      evalForms_map]; simp⟩ : ∃ w,
    IsUnimodCoords L _ w ∧ evalForms Λ w 0 = 1)
  obtain ⟨I, hg, u, E⟩ := injective_of_map_algebraMap_zero (M := .powers β) _ κ.hom'.toRingHom fun r
      e ↦
    (isUnit_of_dvd β ⟨_, rfl⟩).mul_right_cancel (by simp [← map_mul, (hψ r).1 e]),
    hw.comp κ, (hw.comp κ).exists_unit_smul_eq ((hw₀.comp _).comp κ)
  obtain ⟨_, h, _, m, B⟩ := I.isDomain, eq_inv_smul_iff.2 E ▸ h _,
    hg.exists_mem_open_of_isUnit c.isOpenSub ⟨_, rfl⟩
  let y := aeval (R := k) (evalForms Λ w ∘ succ)
  algebraize [y.toRingHom, (κ.hom.comp y).toRingHom, κ.hom'.toRingHom,
      κ.hom'.toRingHom.comp y.toRingHom]
  let S := MvPolynomial (Fin n) k
  let M := IntermediateField.mk (.restrictScalars k (.algebraicClosure S q.ResidueField))
    fun _ ↦ .inv
  obtain ⟨⟨_, ⟨⟨φ⟩, ⟨⟩⟩, e⟩, faithful⟩ := @B (of k M)
    (⟨_, IsIntegral.isAlgebraic <| h.2 _ (cons 1 X) _
    .refl (funext (by simp [forall_fin_succ, y, *])) ·⟩) (.of_ker M.val 1 (by simp) .refl)
    (by rw [isUnit_iff_ne_zero]; exact fun H ↦ m (by
      have H' := congrArg M.val H
      rw [map_zero, comp_aeval_apply] at H'
      exact H')),
    (faithfulSMul_iff_algebraMap_injective ..).2 (.of_ker y fun a _ ↦ by
    choose G c D using exists_homogenization (isHomogeneous_X _ 0) (a.rename succ) .refl
    simpa [D, comp_def, S, aeval_rename, aeval_X_left_apply] using
      h.1.map (aeval (cons (1 : S) X)) c (by
      erw [evalForms_map, ← comp_aeval]; simp [aeval_rename, y, *]))
  have G := IsAlgebraic.mk fun r ↦ (isAlgebraic_algebraMap_iff I).1
    (congr($(c.eq_comp_of_map_point_eq _ ((e.comp (ofHom M.val)).ext hg).symm) r ∈ M).mpr
        (φ.hom' r).property)
  have ⟨δ, hδ, et⟩ := @exists_etale_of_isEtaleAt _ _ _ _ y.toRingHom.toAlgebra
    (.of_restrict_scalars_finitePresentation k ..) ⊥ _ (by
    let _ : IsDomain c.R := I.isDomain
    exact isEtaleAt_bot_of_algebraic faithful G)
  let U := { c.away δ with
      coordinate := _
      etale := congr($(comp_aeval _ (toAway δ).hom').toRingHom.Etale).mp
                             (etale_algebraMap.2 et) }
  have e₃ := (c.mem_locus_away δ κ).2 (by simpa using! I.ne hδ)
  have o {A x v} (h : IsUnimodCoords L x v) h' ⦃T⦄ (b : T ⊆ (pointClass d ⁻¹' {pointClass d z})ᶜ) :
    x ∈ offPoints T A := fun K φ I ⟨y, m, e⟩ ↦ let := I.toField
    b m (pointClass_eq_of_functions_eq (hg.exists_function_const · |>.elim fun _ H ↦
      ez ▸ H (hw₀.comp ζ) (.of_ker (κ.hom'.comp (toAway β).hom') ζ.hom' (fun _ h ↦ hζ h)
        (E ▸ .smul (.id ..) _ .refl)) ▸ structureMap.hom'.injective
        (by simpa [e] using! H (h.comp φ) (.map _ h'))))
  choose b hb _ B T using hg.exists_mem_open_of_isUnit U.isOpenSub e₃
  obtain ⟨_, oU, F, q, r⟩ := e₃.choose.down.hom'.domain_nontrivial,
    o hw (.of_ker κ.hom' 1 (by simp [← I.eq_iff]) .refl),
    (G.isAlgebraic (aeval w b)).exists_coeff_ne_zero_and_aeval_eq_zero
      (let _ := I.isDomain; mem_nonZeroDivisors_iff_ne_zero.2 fun H ↦
        hb (by simpa [comp_aeval_apply, comp_def] using congrArg κ.hom H))
  obtain ⟨⟨⟩, ⟨q, m⟩, _, f, D⟩ := equiv_iff_eq.1 ⟨(c.away δ).nonempty_basis_kaehler.some.indexEquiv
    U.nonempty_basis_kaehler.some⟩,
    not_forall.1 (funext.mt q),
    exists_homogenization (Λ 0).property
      (F.eval₂ (aeval (R := k) fun i : Fin n ↦ (Λ i.succ).val).toRingHom b) .refl
  let Q := projSpace.affinePoint (A := of k k) 0 q
  let Γ : Subfunctor (algPointsOf k R Y ⊗ projSpace k d) := {
    obj := fun A => {x | ∃ v h, IsUnimodCoords L x.1 v ∧ x.2 = projSpace.mk (evalForms Λ v) h}
    map := fun φ _ ⟨v, _, a, e⟩ ↦
      ⟨φ ∘ v, evalForms_map Λ φ.hom' _ ▸ ⟨_, a.comp φ, congrArg _ e⟩⟩ }
  let π := Γ.ι ≫ fst ..
  have : Mono π := mono_of_app_injective (by
    rintro _ ⟨⟨⟩, _, _, a, ⟨⟩⟩ ⟨⟨⟩, _, _, a', ⟨⟩⟩ ⟨⟩
    congrm ⟨(_, $(mk_eq_mk_iff_exists_unit.2 ((a.exists_unit_smul_eq a').imp fun _ ↦
      (· ▸ (evalForms_smul _).symm)))), _⟩)
  let O := (offPoints t).preimage π ⊓ fieldLocus fun K x ↦ constMap Q K x = x.val.2 →
    x.val.1 ∈ U.locus K
  let j := O.ι ≫ π
  have hj {A} := injective_of_mono (j A)
  let C := U.comap j ⟨⟨(_, _), _, span_eq_top_of_isUnit 0 (by simp [*]), hw.comp _, rfl⟩,
    (offPoints _).map _ (oU ht), fun _ _ _ _ ↦ ⟨_, rfl⟩⟩ rfl
  have P {A y} b : y ∈ C.locus A := (U.locus_comap j rfl).ge _
    (U.isOpenSub.fieldLocus_le _
      (y.property.2 · · · (map_map_structureMap _ Q ▸ (congrArg _ b).symm)))
  obtain ⟨hV, s, hs⟩ := IsChartCovered.comap _ (h := ⟨fun K hK ↦ let := hK.toField
    by rintro ⟨⟨x⟩, _, H, ⟨a⟩⟩
       obtain ⟨c, κ, w, ⟨⟩, a'⟩ := exists_chart_coords L x hK
       obtain ⟨⟨u, ⟨⟩⟩, j, e⟩ := (a'.comp κ).exists_unit_smul_eq a, exists_isUnit_of_span_eq_top H
       exact ⟨(c.away _).comap π ⟨(_, _), _, span_eq_top_of_isUnit j
         (by simpa using (c.mem_locus_away ..).1 (point_mem_locus _)), a'.comp _, rfl⟩ rfl,
         (locus_comap _ π rfl).ge _ ((c.mem_locus_away ..).2 (by simpa [u.smul_def] using e))⟩⟩)
    (O.range_ι.substr (.inf (isOpenSub_offPoints.preimage _) (isOpenSub_fieldLocus fun _ _ ↦
    (IsSepFunctor.exists_ideal ..).elim fun _ h ↦
    (U.isOpenSub ..).imp' _ fun _ g _ φ f ↦ let := f.toField
    by erw [← map_map_structureMap φ Q, h, g, ← isAtom_top.ne_bot_iff_eq le_top, Ne,
      map_eq_bot_iff_le_ker, sup_le_iff, not_and]))),
    exists_isCoincidenceSet (constMap Q) (O.ι ≫ Γ.ι ≫ snd ..) (fun y b ↦ by
    obtain ⟨⟨ψ : U.R ⟶ _⟩, ⟨⟩⟩ := P b
    erw [← Functor.map_comp_apply, (U.lift_unique (π :=
      SqZeroExt.fst) fst_surjective_and_kerIdeal_sq ?_ fun j ↦ ?_ : _ ≫ _ = ψ)] <;> try rfl
    have := mk_eq_mk_iff_cross_mul (v := ψ ∘ _).1 b j.succ 0
    simp only [evalForms_map, Function.comp_apply, structureMap, ConcreteCategory.hom_ofHom,
      insertNth_zero', cons_zero, ofId_apply, map_one, mul_one, cons_succ, w₁,
      CommAlgCat.hom_comp, AlgHom.coe_comp] at this ⊢
    erw [this]
    rfl) ![C] fun _ _ _ ↦ (⟨0, P ·⟩)
  have E {X} [HasAtlas d X] x := @(exists_diagonal_pointClass (X := X).choose_spec x).2.2 _
    ⟨fun A a b ↦ (hX.exists_ideal A (j.app A a) (j.app A b)).imp fun _ h B φ ↦
      hj.eq_iff.symm.trans (by erw [j.naturality_apply, j.naturality_apply]; exact h B φ)⟩ hV
  have J x t a := E x j t ⟨fun _ e ↦ hj (by erw [j.naturality_apply, e, map_map_structureMap]; rfl),
    a⟩
  let projection := freeAb.map (O.ι ≫ Γ.ι ≫ snd ..)
  refine hodgeTateMap_pointClass_ne_zero Q
    (hodgeTateMap_eq_zero_of_injective_pullback projection
      IsChartCovered.pairRestrictBijective hV.pairRestrictBijective (pointClass d Q) ?_ ?_)
  · exact h.pullback_injective hg (O := O) (fun V a ↦ ⟨⟨_, _, a, rfl⟩, o a V ht,
      fun K φ I e ↦
        let := I.toField
        (mk_eq_mk_iff_exists_unit.1 e.symm).rec fun u e ↦
          ((T ..).ext (a.map_unit_smul φ u) ▸ B (V.smul ..) (.mk0 _ fun H ↦ m (by
            simpa [comp_aeval_apply _, *, congrFun (((evalForms_smul _).trans
              (congrArg _ _)).trans e), ← comp_def, aeval_algebraMap_apply, F.eval₂_eq_sum_range,
              sum_range_succ'] using V.smul φ.hom u f (IsHomogSolution.refl.map _ f (by
                simpa [*, F.aeval_def, F.eval₂_eq_sum_range, comp_aeval_apply _] using! r)))) :)⟩)
  · rw [show HodgeH.map projection (pointClass d Q) = ∑ y ∈ s, pointClass d y from E Q _ _ hs,
      map_sum]
    apply sum_eq_zero
    intro y hy
    obtain ⟨ζ, a⟩ := P (hs.2.1 _ hy)
    have pointEquality : pointClass d (j.app _ y) = pointClass d z :=
      not_ne_iff.1 (oU .rfl _ (_ ≫ ζ.down) (toIsField _) ⟨_, ·, by simp [← a]; rfl⟩)
    have singletonPullback :
        HodgeH.map (freeAb.map j) (pointClass d (j.app _ y)) = pointClass d y :=
      (E (j.app _ y) j {y} (coincidence_at_image j (fun _ ↦ hj) y)).trans (sum_singleton ..)
    rw [← singletonPullback, pointEquality]
    apply hodgeTateMap_eq_zero_of_span_pullback (freeAb.map j) (pointClass d z)
      (fun i : t ↦ pointClass d i.val) n H
    intro i
    exact (J i.val ∅ ⟨nofun, fun K hK x e ↦
      ((mem_offPoints_iff hK).1 x.property.1 ⟨_, i.property, e⟩).elim⟩).trans sum_empty

open AlgebraicGeometry Polynomial Functor

private lemma select_polynomial_power {k : Type*} [Field k] (L : (k → k) →ₗ[k] k) (h : ℕ)
    (select : ∀ P : k[X], L (fun t ↦ P.eval t) = P.coeff h) (indices : Finset ℕ) (f : ℕ → k) :
    L (fun t ↦ ∑ i ∈ indices, t ^ i * f i) = if h ∈ indices then f h else 0 := by
  classical
  calc
    _ = L (fun t ↦ (∑ i ∈ indices, Polynomial.X ^ i * Polynomial.C (f i)).eval t) := by
      congr 1
      funext t
      simp only [eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_pow,
        Polynomial.eval_X, Polynomial.eval_C]
    _ = _ := by
      rw [select]
      simp [Polynomial.coeff_X_pow]

private lemma baseChange_cup {E k : Type}
    [Field E] [CharZero E] [Field k] [CharZero k] [Algebra E k]
    {X Y : CommAlg E ⥤ Type 1} {a b d : ℕ}
    (x : HodgeH (freeAb.obj X) a) (y : HodgeH (freeAb.obj Y) b) (degree : b + a = d) :
    HodgeH.baseChange (k := k) (N := abTensor (freeAb.obj X) (freeAb.obj Y))
      (_root_.GRH.cup exteriorAlg.mulPairing x y degree) =
      _root_.GRH.cup exteriorAlg.mulPairing (x.baseChange (k := k)) y.baseChange degree := by
  exact Comparison.pull_cup
    (Θ := HodgeTest.sqZeroExt (k := E))
    (Θ' := HodgeTest.sqZeroExt (k := k) ⋙ restrictAlg E k)
    (η := 𝟙 _) (c := HodgeTest.baseComparison)
    (μ := exteriorAlg.mulPairing) (μ' := exteriorAlg.mulPairing)
    (abTensor_hom_ext (fun _ _ _ ↦ rfl)) x y degree

/-- Half of the Atiyah–Bott formula. Let Y/R be proper, W/R projective, k algebraically closed,
Y_E and W_k with atlases of dimension d. If h > d, or ∑ b_i λ_h(u_i^*x) = 0 for all x ∈
Hdg^q(Y_E), q ≤ d, then ∑ b_i[u_i] is h-null (`IsNullFamily`).

Known result: Half of the holomorphic Lefschetz (Woods Hole) formula for h-forms and
correspondences. -/
lemma ellAdicCohom.woods_hole {p A E k d h I} [CommRing A] [Field E] [CharZero E] [Algebra A E]
  [Field k] [IsAlgClosed k] [EmbeddedInQpBar p k] [Algebra E k] {R : Subalgebra A E} {W Y :
  Over (Spec (.of R))} [IsProper Y.hom] {u} {b : I →₀ k} (hX : HasAtlas d (algPointsOf E _ Y)) (hW :
  HasAtlas d (algPointsOf k _ W)) (hE : HasProjEmbedding W.hom) (hF : h ≤ d → ∀ q ≤ d, ∀ x :
  HodgeH _ q, (b.linearCombination k fun i ↦ hodgeTateMap h (x.map
  (freeAb.map ((algPoints E _).map (u i : W ⟶ Y)))).baseChange) = 0) : IsNullFamily u b d h := by
  intro c S P hP
  obtain ⟨⟨φ, _⟩, ⟨δ, hδ⟩, ⟨_, a, _⟩, L, e⟩ := Module.exists_dual_forall_apply_eq_one
    (linearIndepOn_hodgeTateMap_pointClass hE), exists_diagonal_local_terms hX,
        hW.exists_finite_charts,
    (LinearMap.pi (@leval k
    _)).dualMap_surjective_of_injective (fun _ _ ↦ funext ∘ congrFun) (Polynomial.lcoeff k h)
  let D u : algPointsOf k _ W ⟶ restrictAlg E k ⋙ algPointsOf E _ Y := (algPoints ..).map u
  let Φ t (i : b.support) : type_of% δ →+ HodgeH (freeAb (algPointsOf ..)) _ :=
    (H.map _ (freeAb.map (scaledGraph t (D (u i)) (D c))) d).comp HodgeH.baseChange
  have T := (hP · · |>.elim (IsTangentPoly.hasJacobianRatio (c := D c) hW.isChartCovered))
  choose s _ B A using fun i : b.support ↦ exists_isCoincidenceSet (D (u i)) _ (hX :=
    isSepFunctor_algPoints) (fun _ e ↦ (T ⟨i, _⟩ (by congrm _ ≫ $(e).down)).2 _ rfl e) a (by tauto)
  have hδ i t : Φ t i δ = _ := (hδ _ _ _ _ _ (by tauto) (T ⟨i, ·⟩ congr($(B _ _ ·).down) |>.1 t)).2
  have selectCoefficient (P : k[X]) : L (fun t ↦ P.eval t) = P.coeff h :=
    LinearMap.congr_fun e P
  have productCoefficient (P : k[X]) (a : k) : L (fun t ↦ P.eval t * a) = P.coeff h * a := by
    simpa only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.coeff_mul_C] using
      selectCoefficient (P * Polynomial.C a)
  refine (Set.ext fun _ ↦ ULift.down_inj.trans ⟨(by simpa using A _ _ (Field.toIsField k) _ ·),
    B _ _ ∘ by simp⟩ : S = univ.sigma s) ▸ ⟨finite_toSet _, .trans (by
    simp [*, ↓finsum_mem_coe_finset, ← sum_fn, mul_sum, sum_sigma, division_def, mul_assoc,
    AddMonoidHom.pi]) ((∑ i, b i.val • L.toAddMonoidHom.comp
    (.pi ((φ ∘ₗ hodgeTateMap d).toAddMonoidHom.comp <| Φ · i))).ker.toAddSubmonoid.closure_le.2 ?_
    (kunneth δ))⟩
  intro δ ⟨q, _, degree, x, y, r⟩
  have F t i : Φ t i δ = .map (freeAb.map (CartesianMonoidalCategory.lift (𝟙 _) (𝟙 _)) ≫
    freeAb.prod ..) _ := (congrArg _ (((congrArg _ r).trans (HodgeH.baseChange_map ..)).trans
    (congrArg _ (baseChange_cup (k := k) x y degree)))).trans
    ((H.map_comp ..).symm.trans (cup_map (Functor.mulPairing _) x.baseChange _ _
    (HodgeTest.scaleModule t _ ≫ Functor.whiskerLeft _ (freeAbMap (D _)))
    (Functor.whiskerLeft _ (freeAbMap (D c))) freeAb.hom_ext))
  have natural t i := (congrArg (hodgeTateMap d) (F t i)).trans (hodgeTateMap_map _ _)
  simp_rw [hodgeTateMap_cup, H.map_comp, hodgeTateMap_scale] at natural
  let points := algPointsOf k _ W
  let pullback : freeAb.obj points ⟶ abTensor (freeAb.obj points) (freeAb.obj points) :=
    freeAb.map (CartesianMonoidalCategory.lift (𝟙 points) (𝟙 points)) ≫ freeAb.prod points points
  let first (i : I) := x.baseChange.map (freeAbMap (D (u i)))
  let second := y.baseChange.map (freeAbMap (D c))
  let probe (j : ℕ) : PairH (freeAb.obj points) →ₗ[k] k := φ ∘ₗ PairH.map pullback ∘ₗ
    (d.choose j • (-1 : k) ^ ((q + j) * (d - j)) •
      HodgeTatePair.cross (M := HodgeTatePair.pairAlg ⋙ freeAb.obj points)
        (hodgeTateMap (d - j) second))
  have value (i : b.support) (t : k) :
      φ (hodgeTateMap d (Φ t i δ)) =
        ∑ j ∈ Finset.range (d + 1), t ^ j * probe j (hodgeTateMap j (first i)) := by
    rw [natural]
    let composed := φ ∘ₗ PairH.map pullback
    change composed _ = _
    refine (_root_.map_sum composed _ _).trans ?_
    apply sum_congr rfl
    intro j _
    change probe j (t ^ j • hodgeTateMap j (first i)) = _
    exact _root_.map_smul (probe j) _ _
  suffices (∑ i ∈ b.support.attach, b i.val * L (fun t ↦ φ (hodgeTateMap d (Φ t i δ)))) = 0 by
    simpa [AddMonoidHom.pi] using! this
  let comparison : freeAb.obj points ⟶ restrictAlg E k ⋙ freeAb.obj (algPointsOf E _ W) :=
    freeAbMap ((algPoints k _).map (𝟙 W))
  have square (i : I) : freeAbMap (D (u i)) =
      comparison ≫ Functor.whiskerLeft (restrictAlg E k) (freeAb.map ((algPoints E _).map (u i))) :=
    freeAb.hom_ext fun _ _ ↦ rfl
  have transport (i : I) : hodgeTateMap h (first i) =
      PairH.map comparison (hodgeTateMap h (
        (x.map (freeAb.map ((algPoints E _).map (u i)))).baseChange)) := by
    change hodgeTateMap h (HodgeH.map (freeAbMap (D (u i))) x.baseChange) = _
    rw [square, HodgeH.map_comp, ← HodgeH.baseChange_map, hodgeTateMap_map]
  simp_rw [value, select_polynomial_power L h selectCoefficient]
  by_cases upper : h ≤ d
  · have present : h ∈ Finset.range (d + 1) := Finset.mem_range.2 (Nat.lt_succ_of_le upper)
    simp only [ite_eq_left present]
    have vanishing :
        ∑ i ∈ b.support.attach, b i.val • hodgeTateMap h (first i) = 0 := by
      refine (sum_attach b.support (fun i ↦ b i • hodgeTateMap h (first i))).trans ?_
      have zeroBefore := congrArg (PairH.map comparison) (hF upper q (by omega) x)
      simpa [transport, Finsupp.linearCombination, Finsupp.sum, _root_.map_sum, _root_.map_smul]
        using zeroBefore
    simpa only [_root_.map_sum, _root_.map_smul, smul_eq_mul, map_zero] using
      congrArg (probe h) vanishing
  · simp [Finset.mem_range, upper]

seal ellAdicCohom

open Matrix Module ellAdicCohom LinearMap Flat Filter IsEigenQuotient ModuleCat.Algebra Int

attribute [local simp] Model.cosetSum cosetFn smul_sum baseChange_comp
  ValuationSubring.valuation_eq_one_iff

/-- For a model of neat level over a localisation of O_E where safe primes survive, σ : ℂ ≅
ℚBar_ℓ, and J supported at σ|E, in weights where θ occurs, some continuous ρ : Gal(Ω/E) →
GL_N(ℚBar_ℓ) satisfies `SphericalClause` at each safe w, with jumps including J and the
Hecke polynomial of σθ_w.

Known result: Galois representation cut out of cohomology by a Hecke eigensystem;
Eichler-Shimura. -/
lemma Model.exists_galois_rep {E} [Field E] [CMBase E] {a d₀} [HasQuadSubfield _ E] {𝔑 ν R}
    (X : Model (Fin a) d₀ 𝔑 ν R) {ℓ} [NeZero a] (hN : IsNeat (Fin a) 𝔑) [ThePrime ℓ] [Algebra E Ω] M
    (hM : ∀ w, IsSafe 𝔑 w → M ≤ w.asIdeal.primeCompl) [_root_.IsLocalization M R] [PadicIso ℓ] (θ :
  SafePlace 𝔑 → _) J (hJ : ∀ u ∈ J, 0 ≤ u ∧ OccursInWeight a ν θ u.toNat) : ∃ ρ : PadicRep _ ℓ,
  Continuous ρ.rep ∧ ∀ w, SphericalClause ρ.rep
  OccursIn (if algebraMap E ℂ = · then J else 0) w.val.val (heckePoly w.val.val.q a (ιℓ <|
      θ w ·)) := by
  rcases X.smooth, X.proper, X.projective, X.reduction,
    IsLocalization.isNoetherianRing M R inferInstance
  have := (X.covering · |>.smoothOfRelativeDimension_baseChange X.d)
  have ⟨_, _, _⟩ : IsCharted X.Z R ∧ IsCharted X.Z Ω ∧ ∀ i, IsCharted (X.W i) Ω := by
    and_intros <;> intros <;> exact ⟨(hasAtlas_algPoints X.d).exists_isCharting⟩
  choose hV V using fun n i ↦ transfer (X.covering i) ℓ n
  choose l p _ using fun w : SafePlace 𝔑 ↦
    (Eventually.all (X.eventually_translate ∅ <| heckeIsogeny_mem_GUPlus w.val ·)).exists
  choose T hT' ht hW using fun n : Set.Iic (X.d + X.d) ↦ exists_commuting_tau_ops (hV n) (V n) p
  have e n w b := congr((baseChangeHom ℤ_[ℓ] Bcris .. ∘ₗ restrictScalarsₗ ..) $(ht n w b))
  simp only [LinearMap.coe_comp, Function.comp_apply, restrictScalarsₗ_apply,
    restrictScalars_comp, baseChangeHom_apply, baseChange_comp, cosetSum, cosetFn, heckeSum, ne_eq,
    MonoidAlgebra.of_apply, _root_.map_sum, Representation.asAlgebraHom_single, one_smul,
    LinearMap.coe_sum, Finset.sum_apply, Representation.ofMulAction_single,
    MulAction.Quotient.smul_mk, smul_eq_mul, mul_one, MonoidAlgebra.coeff_sum,
    MonoidAlgebra.coeff_single, Finsupp.linearCombination_single, LinearMap.ext_iff] at e ht
  have hT i s (g : Gal(Ω/E)) : Commute (T i s) ((galoisAction ..) g) :=
    LinearMap.ext fun x ↦ hV _ (l s.1) (by simp [ht, map_galoisAction])
  obtain ⟨N, r, F, ⟨h₃, H⟩, hr⟩ := exists_isEigenQuotient (ιℓ ∘ ↿θ) hT (continuous_galoisAction · E)
  use ⟨r⟩, hr, fun w A hA ↦ ?_
  have hR r : algebraMap (CommRingCat.of R) Ω r ∈ A :=
    A.mem_of_valuation_le_one _ ((IsLocalization.surj M r).rec
    fun x e ↦ le_of_mul_le_of_one_le_left (by simpa using! A.valuation_le_one ⟨_, congr(algebraMap
    R Ω $e ∈ A).mpr (algebraMap_ringOfIntegers_mem ..)⟩) (not_lt.1 (hM _ w.property x.2.property ∘
    (hA _).1)))
  have hcr [PadicPlaceEmbedding E A ℓ] i := (isCrystalline_and_linearFrob_rel E hR i
    (X.m ∘ ![]) 0 1 0 (by simp [CongruenceRelation, Cancels]) nofun).1
  obtain ⟨⟨t, f, -, hp, _, hq⟩, C⟩ := w.val.val.asIdeal.exists_prime_and_absNorm_eq_pow,
    X.congruence _ w.property _ (algebraMap _ Ω ⁻¹' A.nonunits) (hA · |>.2) (p w)
  rw [heckePoly, ← hA, ← @fact_iff t.Prime] at *; norm_cast at *
  refine ⟨⟨fun _ _ _ ↦ Units.ext (toLin'.injective (ext_on_range H.1 fun _ ↦ (h₃ ..).trans (by
    simp [*, galoisAction_eq_one_of_inertia hR _ hp]))), isCrystalline ⟨by tauto, H⟩ (hcr ·)⟩,
    fun he γ s hs u hu z ↦ ?_, fun s hs ↦ ⟨fun h ↦ ?_, @fun he _ k o ↦ ?_⟩⟩
  · simp only [apply_ite, Multiset.notMem_zero, not_false_eq_true,
      Multiset.count_eq_zero_of_notMem, ne_eq, ite_eq_right_iff, Multiset.count_eq_zero,
      not_imp, Decidable.not_not] at hu
    obtain ⟨⟨h, rfl⟩, hO⟩ := (hJ u hu.2).imp_left le.dest
    let ε := ιℓ.trans s.toRingEquiv
    let : EmbeddedInQpBar ℓ ℂ := {ε.toRingHom.toAlgebra with}
    refine (exists_word_kill_of_jump_eq_zero ⟨by tauto, H⟩ (hcr ·) hs (by tauto) hT' z).rec fun c
      ⟨_, n⟩ ↦ hO _ (ε.symm ∘ c) (ε.injective (by simpa [map_list_prod])) fun b ↦
      X.isNullHecke_of_isNullFamily hN ((c.support.eventually_all.2 fun L _ ↦ .all (hW · ℂ L _
      b.property.1)).mono fun l a m ↦ woods_hole (hasAtlas_algPoints _) (hasAtlas_algPoints _)
      (X.projective l) fun hh q hq x ↦ (exists_hasHodgeTateWeight hR (fun r ↦ congr(ε
      ($(hu.1) r)).trans (by simp [ε])) X.d ε.symm ε.right_inv (x.map (freeAb.map
      ((algPoints ..).map (X.m m))))).rec fun v ⟨Θ, hv, K⟩ ↦ .trans ?_ ((sum_congr rfl fun L hL ↦
      congrArg (ε.symm (c L) • ·) (a L hL ⟨_, add_le_add hq hh⟩ (.mk' (Θ <| ·.restrictScalars _
      |>.baseChange _ v) (by simp)))).trans ?_))
    · simp [← K, HodgeH.map_comp]
    simpa [Finsupp.linearCombination, Finsupp.sum, c.support.sum_comm, smul_comm (ε.symm _)]
      using congr(cosetSum (fun g ↦ Θ (baseChange _ _ $(n ⟨_, _⟩ v hv))) b.val)
  · refine toLinAlgEquiv'.injective (ext_on_range H.1 fun ⟨i, x⟩ ↦ ?_)
    simp only [reduceNegSucc, reduceNeg, ne_eq, map_mul, map_pow, _root_.map_sum,
      Polynomial.aeval_C, Polynomial.aeval_X, AlgEquiv.commutes, LinearMap.coe_sum,
      FunLike.coe_mul_eq_comp, Finset.sum_apply, Function.comp_apply, algebraMap_end_apply,
      _root_.map_smul, map_zero, LinearMap.zero_apply]
    conv_lhs => enter [2, b]; erw [cast_smul_eq_zsmul, ← map_pow (matrixRep r),
      h₃, smul_comm (ιℓ (θ w b)), ← H.2.1 _ (w, b), ← _root_.map_zsmul]
    rw [← _root_.map_sum, congrArg (F i) (hV _ (l w) ?_), map_zero]
    simpa [ht, sum_filter, sum_comm, (finrank_le _).trans_eq]
      using ellAdicCohom.congruence_relation hR (by simpa) hp (hq.rec hs) _ _ _ (C hq) x
  exact IsEigenQuotient.isKilledBy ⟨by tauto, H⟩ (w, ·) (hcr ·) o fun i y ↦
    lTensor_preserves_injective_linearMap (.restrictScalars ℤ_[ℓ] _) (hV i (l w)) (by
    simpa [← baseChange_eq_lTensor, e, sum_filter, sum_comm, (finrank_le _).trans_eq,
      ↓LinearMap.sum_apply] using! congr($((isCrystalline_and_linearFrob_rel E hR _ _ _ _ _ (C
      (o.eq_pow_of_isFrob (_root_.map_inv he.toGp _ ▸ he.isFrob_iff.2 hs))) fun _ ↦ o.pow _).2) y))

end GRH
