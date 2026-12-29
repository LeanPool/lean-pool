/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Luke Sernau, Anthropic contributors
-/
module

public import Mathlib.Topology.Instances.ZMod
public import LeanPool.GeneralizedRiemannHypothesis.Lib.PadicComparison.Descent.AlmostAcyclic
public import LeanPool.GeneralizedRiemannHypothesis.Lib.PadicComparison.HodgeTate.HodgeTatePairs

-- Adapted for Lean Pool from lsernau/grh-lean, compact edition (72fead1).

/-! Part of: Primitive comparison theorem and period isomorphism (known result; see
Lib.PadicComparison.CrystallineFrobenius.CrystallineCohomology).

This file: Comparison map from F_p to the tilt; tilted coefficients form a theory with supports. -/

@[expose] public section

namespace GRH

noncomputable section

open CategoryTheory TensorProduct PrimeSpectrum Functor CommRingCat Ideal PadicTest MonoidalCategory
  Quotient RingHom IsLocalization Away NeZero Perfection LocallyConstant Submodule CommAlgCat ZMod

section

variable {p} [ThePrime p]

/-- The natural map of 𝔽_p-algebras LC(S[1/p]) ≅ LC(S) → S^♭ for p-adic tests S, LC the locally
constant 𝔽_p-valued functions on the spectrum; x goes to the constant sequence of its image
in S/p. -/
def locConstToTilt : genericTest ⋙ testIncl ⋙ locConstAlg ⟶ tilt ⋙ restrictAlg _ _ := by
  choose φ h using fun c : PadicTest ↦
    @exists_ringHom_of_locallyConstant _ (ModP c.ProdRing p) _ _ (algebra ..)
  refine Iso.inv (NatIso.ofComponents (F := ringFunctor ⋙ locConstAlg) (fun c ↦
    isoMk (.ofBijective (locConstAlg.map (ofHom
    (algebraMap c.ProdRing _))).hom' ⟨(coe_injective <|
    ((denseRange_comap_iff_ker_le_nilRadical _).2
    (bot_le.trans' c.eq_zero_of_algebraMap_genericRing)).equalizer ·.continuous ·.continuous <|
    coe_inj.2 ·), locConst_comap_surjective _ (c.isTest.isComparableRing_of_associated
    exists_associated_localization)⟩)) fun f ↦ .symm (locConstAlg.map_commSq ⟨hom_ext
    (ext (mapGeneric_algebraMap f))⟩).w) ≫ ⟨fun c ↦ ConcreteCategory.ofHom (.mk' (.codRestrict
    (.pi fun _ ↦ (φ c).comp (locConstAlg.map (ofHom (mk _))).hom'.toRingHom) (subring ..) fun _ _ ↦
    (map_pow ..).symm.trans congr(φ c $(by ext; apply pow_card))) (map_smul _)), fun c _ f ↦ ?_⟩
  ext; exact ext fun _ ↦ toPiLocalization_injective _ (funext fun _ ↦ .trans
    (by
      erw [h, eq_comm, ← RingHom.comp_apply, ext_zmod (.comp ..)]
      all_goals
        symm
        apply h)
    (Localization.localRingHom_to_map _ _ (quotientMap _ f.toRingHom (by
    simp)) (comap_asIdeal ..) _))

/-- The functor from test rings to O^♭-algebras sending S to O^♭ ⊗ LC(S), the tensor product
over 𝔽_p, LC(S) the locally constant functions Spec S → 𝔽_p. -/
abbrev oFlatLocConst := (testIncl ⋙ locConstAlg) ⋙ algBaseChange OFlat

/-- The natural map of O^♭-algebras from O^♭ ⊗ LC(Spec R[1/p], F_p) to the tilt R^♭, for p-adic
tests with ring R, LC denoting locally constant functions. -/
def primitiveMap : genericTest ⋙ oFlatLocConst ⟶ tilt :=
    (baseChangeTranspose ..).invFun locConstToTilt

end

variable {p} (Ω) [CommRing.{0} Ω] [InvertsPrime Ω p] [Algebra Ω ℂ_[p]] (M)

omit [Algebra Ω ℂ_[p]] in
/-- If the tilt map kills the ideal of sections vanishing near `I`, the generic map kills `I`. -/
lemma killsGeneric_of_tiltNearZeros {c d : PadicTest} {f : c ⟶ d}
    {I : Ideal c.GenericRing} (hf : c.nearZeros I (tilt.map · |>.hom'.toRingHom |> ker) ≤
        ker (tilt.map f).hom'.toRingHom) :
    I ≤ ker (mapGeneric f).toRingHom := by
  intro a ha
  let ι : c.ProdRing →+* c.GenericRing := algebraMap c.ProdRing c.GenericRing
  obtain ⟨r, associated⟩ : ∃ r : c.ProdRing, Associated (ι r) a := exists_associated_localization a
  suffices vanishes : f.toRingHom r = 0 from
    mem_of_dvd _ associated.dvd (by
      change mapGeneric f (algebraMap _ _ r) = 0
      rw [mapGeneric_algebraMap, vanishes, map_zero])
  refine eq_of_forall_pow_dvd_sub (p : d.ProdRing) fun n ↦ ?_
  obtain ⟨e, idempotent, hdiv, hdiv'⟩ := c.isTest.isComparableRing r (p ^ n)
  have eMem : ι e ∈ I := I.mem_of_dvd
    (associated.dvd'.trans ((algebraMap_pow_isUnit (p : c.ProdRing) n).dvd_mul_right.mp
      (by simpa only [map_mul, map_pow] using map_dvd ι hdiv))) ha
  let ε : c.TiltRing := ⟨fun _ ↦ e, fun _ ↦ congrArg _ (idempotent.pow_eq (NeZero.ne p))⟩
  have εMem : ε ∈ c.nearZeros I (tilt.map · |>.hom'.toRingHom |> ker) := by
    refine ⟨ι e, eMem, fun d' g hg ↦ ?_⟩
    have value : mapGeneric g (1 - ι e) = 1 :=
      hg.mul_eq_left.mp ((idempotent.map ι).one_sub.map _).eq
    rw [_root_.map_sub, map_one, sub_eq_self, mapGeneric_algebraMap] at value
    have kills : g.toRingHom e = 0 := d'.eq_zero_of_algebraMap_genericRing _ value
    exact Subtype.ext (funext fun _ ↦ (congrArg (Ideal.Quotient.mk _) kills).trans (map_zero _))
  have eMod : f.toRingHom e ∈ Ideal.span {(p : d.ProdRing)} := eq_zero_iff_mem.mp <|
    (congrArg (Perfection.coeff (ModP d.ProdRing p) p 0) (hf εMem)).trans (map_zero _)
  have eJac : f.toRingHom e ∈ Ring.jacobson d.ProdRing := by
    simpa only [Ideal.jacobson_bot] using HenselianRing.jac eMod
  have unit : IsUnit (1 - f.toRingHom e) := by
    simpa [neg_add_eq_sub] using (Ring.mem_jacobson_iff.1 eJac) (-1)
  exact unit.dvd_mul_left.mp (by simpa using map_dvd f.toRingHom hdiv')

/-- The theory (ℓ = p) on p-adic tests along R ↦ R[1/p] with coefficient R^♭ ⊗ M over O^♭, assuming
the coefficient satisfies `IsAcyclicOnPerfect` (acyclicity on every perfect O^♭-algebra). -/
def tiltTheory (ac : IsAcyclicOnPerfect (moduleCoeff (tensorCoeff M))) :
  Theory (genericTestOver Ω) := let J c I := nearZeros c I (tilt.map · |>.hom'.toRingHom |> ker)
  have B c I := surjective_and_dies_of_quotient_sieve tilt (R := killingMaps (ringOf
    (genericTestOver Ω)) I) (ofHom (mkₐ _ (J c I))) (fun f h ↦ ⟨ofHom (liftₐ _ _ fun _ ⟨_, k, l⟩ ↦ l
    _ f ⟨1, .symm (by simpa using! le_comap_of_map_le h.le k)⟩), rfl, fun _ e ↦ hom_ext (algHom_ext
    _ congr($(e).hom'))⟩) (fun f g h ↦ (map_eq_bot_iff_le_ker _).2
    (killsGeneric_of_tiltNearZeros Ω (f := f) (I := I) (by
      intro x hx
      rw [← h, RingHom.mem_ker]
      change g.hom' ((mkₐ OFlat (J c I)) x) = 0
      have killed : (mkₐ OFlat (J c I)) x = 0 := Ideal.Quotient.eq_zero_iff_mem.2 hx
      rw [killed, map_zero]))) (@ac _ (@perfectRing_of_pow_surjective _ _
    _ _ p_eq_zero_of_algebra_oFlat ((isRadical_iff_quotient_reduced _).1 fun _ ⟨n, h⟩ ↦ by
    obtain ⟨a, ha, dies⟩ := h
    refine ⟨a, ha, fun d f hf ↦ ?_⟩
    have : IsReduced (tilt.obj d) := isReduced_of_perfectRing (isPerfectTorsionFree_tilt _).1
    exact isRadical_bot.comap _ ⟨n, dies d f hf⟩)
    (Quot.ind (c.isPerfectTorsionFree_tilt.1.bijective_frobenius.2.forall.2 (⟨⟦·⟧, rfl⟩)))))
  ⟨⟨tilt ⋙ moduleCoeff (tensorCoeff M),
    fun c x ↦ congr(⟨$(by simp [← Nat.cast_smul_eq_nsmul OFlat])⟩),
    let _ : EmbeddedInQpBar p ℚ := {}
    hasZariskiDescent_genericOver (𝟭 _) ⟨exists_isIdemQuotient, (bijective_prod_tilt · · ·
    |>.map_prod (moduleCoeff (tensorRight _) ⋙ forget _))⟩⟩,
    (B · · |>.1 (ULift.map_surjective.2 (LinearMap.rTensor_surjective _ exists_rep))),
    fun c I x h n _ l ↦ (mem_span.1 ((range_map_eq_span_tmul ..).le ((rTensor_mkQ M ((J c
    I).restrictScalars OFlat)).le congr($((B ..).2 x h).down))) (c.nearZeros I ((tilt ⋙ tensorCoeff
    M).map · |>.hom'.ker)) (by
      rintro _ ⟨y, m, rfl⟩
      obtain ⟨a, ha, dies⟩ := y.property
      refine ⟨a, ha, fun d f hf ↦ ?_⟩
      simpa using! congr($(dies d f hf) ⊗ₜ m))).elim
    fun a h ↦ ⟨_, (n.sub_mem_iff_left (l h.1)).1.mt n.one_notMem, (congr(⟨$(h.2 · · ·)⟩))⟩⟩

end

end GRH
