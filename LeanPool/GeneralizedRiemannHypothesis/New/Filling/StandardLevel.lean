/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Luke Sernau, Anthropic contributors
-/
module

public import LeanPool.GeneralizedRiemannHypothesis.New.Filling.EichlerFlag
public import LeanPool.GeneralizedRiemannHypothesis.New.RealPlace.WeightPlancherel
public import LeanPool.GeneralizedRiemannHypothesis.Lib.Adelic.Adeles.FinitePlaceDensity

-- Adapted for Lean Pool from lsernau/grh-lean, compact edition (72fead1).

/-! Set-up for this proof: records of the data and parameters of this proof, names for its objects.

Set-up for this proof: general results applied to the objects of this proof.

Part of: Phase sums are sharply dominated by local Bessel kernels (see New.Filling.Moments).

This file: Finite place carries a level and gauges for the tower method; masses of K. -/

@[expose] public section

namespace GRH

open Filter Fintype Level MatMul Matrix MeasureTheory NNReal Place Pointwise SemilocalField Sum
  Topology MeasureTheory.Measure

attribute [local simp] HyperbolicBasis.floorBasis Finset.mul_sum IsIntMatrix mul_mem
  IntegralPlace.data_mem flatChart IsStarStable.star_mem Size.HasMatSize Size.vecsOfSize
  ascConv funext_iff inclMatrix intVectors ite_mem mul_add mul_assoc sub_mem sum_mem

/-- The vector x − (ππBar)⁻¹t z of X₀ ⊕ Az, for x in A^κ and t in A, in lattice coordinates. -/
noncomputable def tailVector {A : Type} {𝔰} [CommRing A] [StarRing A] (π : Aˣ) t x :=
  (besselLatticeBasis 𝔰 π)⁻¹.val *ᵥ (0 ⊕ᵥ ((x ⊕ᵥ fun _ ↦ -(π * star π)⁻¹ * t) ⊕ᵥ 0))

variable {A ι : Type} {𝔰 : Shape} [CommRing A] [StarRing A] [TopologicalSpace A] [MeasureSpace A]
  [Fintype ι] {m : ℕ} {π : Aˣ} {N : A} [P : Place A] {t : A} {x : 𝔰.κ → A}

omit [TopologicalSpace A] [MeasureSpace A] [Place A] in
lemma form_tailVector (hN : π * star ↑π = N) : let J :=
    (latMiddleGram 𝔰 N).splitGram; let e := tailVector π t x; star e ⬝ᵥ
      J *ᵥ e = star x ⬝ᵥ x - (π * star π)⁻¹.val * t * star t ∧ (J *ᵥ e) 𝔰.z = t := by
  simp [← gram_besselLatticeBasis π N hN, ← mulVec_mulVec, ← star_mulVec_dotProduct, tailVector]
  simp [besselLatticeBasis, splitGram, middleGram, entrywise]; grind [π.mul_inv, star_mul, star_one]

@[fun_prop] lemma continuous_tailVector : Continuous fun z : A × (𝔰.κ → A) ↦
  tailVector π z.1 z.2 := by
  simp only [tailVector, coe_units_inv, _root_.mul_inv_rev, Units.val_mul, Units.coe_star_inv,
    neg_mul, mul_assoc, mulVec_eq_sum, op_smul_eq_smul, sum_sum_type, elim_inl, Pi.zero_apply,
    zero_smul, Finset.sum_const_zero, elim_inr, Finset.univ_unique, PUnit.default_eq_unit,
    neg_smul, Finset.sum_neg_distrib, Finset.sum_singleton, add_zero, zero_add]
  fun_prop

private noncomputable def tailCoordinateMatrix (𝔰 : Shape) (π : Aˣ) :
    Matrix 𝔰.MiddleIndex 𝔰.MiddleIndex A :=
  (middleBaseChange 𝔰 π).fromCols (fromRows 0 (-(π * star π)⁻¹.val • 1))

omit [TopologicalSpace A] [MeasureSpace A] [Place A] in
private lemma tailCoordinateMatrix_eq (τ : A) (y : 𝔰.κ → A) :
    inclMatrix A (inr ∘ inl) *ᵥ tailCoordinateMatrix 𝔰 π *ᵥ (y ⊕ᵥ fun _ ↦ τ) =
      tailVector π τ y := by
  simp [tailCoordinateMatrix, tailVector, besselLatticeBasis, middleBaseChange, entrywise]

private lemma tailCoordinateMatrix_map :
    volume.map (tailCoordinateMatrix 𝔰 π *ᵥ ·) = P.md π • volume := by
  have detT : (tailCoordinateMatrix 𝔰 π).det = -π⁻¹.val := by
    simp [tailCoordinateMatrix, middleBaseChange, Filling.scaleAt, Matrix.det_diagonal,
      ← mul_assoc, ← star_mul]
  rw [P.map_mulVec_volume _ _ (detT ▸ (π⁻¹.isUnit.neg)), detT, (P.md_star_and_neg _).2,
    md_inv, inv_inv]

/-- Slabs near the quadric h(e, e) = −N, N = ππBar: for Φ ≥ 0 continuous of compact support and c
> ∫Φ dδ_{−N}, all small measurable S have ∫∫_{y*y − ττBar/N + N ∈ S} Φ(y − τz/N) dy dτ ≤
md(π)·ν(δS)·c, ν on skew elements. -/
lemma HyperbolicBasis.eventually_mass_near_quadric_le [IsHermUnit (latMiddleGram 𝔰 N).splitGram]
  (F : HyperbolicBasis ι (latMiddleGram 𝔰 N) m) (hN : π * star ↑π = N) {Φ : _ → ℝ≥0} (hΦ :
  Continuous Φ) (cΦ : HasCompactSupport Φ) {c} (hc : ∫⁻ e, Φ e ∂F.floorQuadric 𝔰.top < c) : ∀ᶠ S in
  (𝓝 0).smallSets, MeasurableSet S → ∫⁻ τ, ∫⁻ y in {y | star y ⬝ᵥ y - ((π * star π)⁻¹ * τ * star τ -
  N) ∈ S}, Φ (tailVector π τ y) ≤ P.md π * P.skewMeasure {Γ | P.skewUnit⁻¹.val * Γ ∈ S} * c := by
  filter_upwards [eventually_smallSets_forall.2
    (((continuous_sub_right N).const_mul skewUnit.val).tendsto' 0 _ (by simp [splitGram,
    latMiddleGram]) (eventually_comap.1 ((nhds_subtype ..).ge (((F.isDisintegration_floorVolume _
    rfl).continuousOn_lintegral hΦ cΦ).1.upperSemicontinuous _ _ hc))))] with S k mS
  grw [mul_right_comm, mul_assoc, ← measure_preimage_add_right _
    (P.skewUnitMul _ (star_mul_star π.val π))]
  grw [← lintegral_indicator_const_le]
  let density (a : A × (𝔰.BesselIndex → A)) : ENNReal :=
    S.indicator 1 (a.1 + N) * Φ a.2
  have split := (F.isDisintegration_floorVolume 𝔰.top
    (map_inclMatrix_eq_floorVolume (inr ∘ inl))).lintegral_eq density (by
      unfold density
      fun_prop)
  let translated : Set (skewAdjoint A) :=
    (fun h ↦ h + P.skewUnitMul (π.val * star π.val) (star_mul_star π.val π)) ⁻¹'
      {Γ : skewAdjoint A | P.skewUnit⁻¹.val * Γ.val ∈ S}
  have bounded (Γ : skewAdjoint A) :
      (∫⁻ e, density (P.skewUnit⁻¹.val * Γ, e) ∂F.floorQuadric 𝔰.top Γ) ≤
        translated.indicator (fun _ ↦ c) Γ := by
    have member : Γ ∈ translated ↔ P.skewUnit⁻¹.val * Γ.val + N ∈ S := by
      change P.skewUnit⁻¹.val * (Γ.val + (P.skewUnitMul (π.val * star π.val) _).val) ∈ S ↔ _
      simp [skewUnitMul, mul_add, ← mul_assoc, hN]
    have equality : Γ.val = P.skewUnit.val * (P.skewUnit⁻¹.val * Γ.val + N - N) := by
      simp [← mul_assoc]
    by_cases hΓ : P.skewUnit⁻¹.val * Γ.val + N ∈ S
    · rw [Set.indicator_of_mem (member.mpr hΓ)]
      simpa [density, hΓ] using (k _ hΓ Γ equality).le
    · rw [Set.indicator_of_notMem (fun h ↦ hΓ (member.mp h))]
      simp [density, hΓ]
  refine le_trans ?_ (mul_le_mul' le_rfl (lintegral_mono bounded))
  erw [← split]
  erw [lintegral_map] <;> try fun_prop
  let T := tailCoordinateMatrix 𝔰 π
  have mapT := tailCoordinateMatrix_map (𝔰 := 𝔰) (π := π)
  have pullback (f : (𝔰.MiddleIndex → A) → ENNReal) (hf : Measurable f) :
      P.md π * ∫⁻ a, f a = ∫⁻ a, f (T *ᵥ a) := by
    calc
      _ = ∫⁻ a, f a ∂volume.map (T *ᵥ ·) := by
        rw [mapT, lintegral_smul_measure, smul_eq_mul]
      _ = _ := lintegral_map hf (by fun_prop)
  erw [pullback _ (by unfold density; fun_prop)]
  rw [← measurePreserving_sumElim.lintegral_comp, volume_eq_prod, lintegral_prod_symm,
    ← (volume_preserving_funUnique ..).symm.lintegral_comp] <;> try (unfold density; fun_prop)
  have measurableSlice τ : MeasurableSet {y : 𝔰.κ → A |
      star y ⬝ᵥ y - ((π * star π)⁻¹ * τ * star τ - N) ∈ S} :=
    mS.preimage (by fun_prop [dotProduct])
  simp only [← lintegral_indicator (measurableSlice _)]
  apply le_of_eq
  refine lintegral_congr fun τ ↦ lintegral_congr fun y ↦ ?_
  have coordinate : (MeasurableEquiv.funUnique Unit A).symm τ = fun _ ↦ τ := rfl
  dsimp only [Prod.fst, Prod.snd, T]
  rw [coordinate, tailCoordinateMatrix_eq]
  have hform := (form_tailVector (t := τ) (x := y) hN).1
  rw [hform]
  simp [density, Set.indicator, sub_add]

attribute [-simp] splitGram_eq_ite_oppositeIndex

variable {A : Type} [SemilocalField A] [StarRing A] [P : IntegralPlace A] {T :
  𝔰.Form A} [IsHermUnit T.splitGram] (F : Level ι T m)

/-- The principal congruence subgroup K(g) of the level: integral isometries congruent to 1
modulo the unit g of F. -/
noncomputable abbrev Level.congGroup := unitaryLevel O F.g T.splitGram

/-- F is the level of the lattice R^r: unimodular form, integral basis and g, box K, ball R^r,
positions y⁻¹uy·K(g) with u in 𝐔, μH(K) = 1, θ(K) ≥ vol R^×, and an isotropic u with h(u, ·)
the z-coordinate. -/
structure IntegralPlace.IsLatticeLevel where
  integral_data : IsUnimodular R T.splitGram ∧ IsIntMatrix R F.basisMatrix ∧ F.g.val ∈ R ∧
    star F.g.val = F.g
  box_eq : volume P.intUnits ≤ F.θ F.boxSet ∧ F.boxSet = unitaryLevel R 1 T.splitGram ∧
    F.measureH F.boxSet = 1 ∧ F.𝔅 = intVectors P.R 𝔰.BesselIndex ∧ F.positions =
    {y⁻¹ * u * y | (y) (u ∈ T.besselU)} * F.congGroup
  exists_isotropic : ∃ u, star u ᵥ* T.splitGram = Pi.single (𝔰.besselFrame 𝔰.top) 1 ∧
    u (𝔰.besselFrame 𝔰.top) = 0

/-- A lattice level with m+1 further hyperbolic pairs, ζ_R(m)^(ϱ+1) ≤ 1 + 2^(−ϱ−1), m < 9(ϱ+1)
and 13(ϱ+1) ≤ |ι|, in a unimodular unitary group. -/
class IntegralPlace.IsStdLevel (F : Level ι T (m + 1)) extends P.IsLatticeLevel F where
  zeta_rank : idealZeta P.R m ^ 𝔰.n ≤ .ofReal (1 + 2⁻¹ ^ 𝔰.n) ∧ m < 9 * 𝔰.n ∧ 13 * 𝔰.n ≤ card ι
  unimodular : ∃ ν : Measure T.G, ν.IsHaarMeasure ∧ ν.IsMulRightInvariant

variable {g : Aˣ} {F : Level ι T (m + 1)} [h : P.IsStdLevel F]

private lemma exists_integral_hyperbolic_basis {N : A} (hN : N ∈ P.R ∧ star N = N)
    (hm : 𝔰.k = card ι + 2 * m + 1) :
    ∃ F : HyperbolicBasis ι (latMiddleGram 𝔰 N) m, IsIntMatrix P.R F.basisMatrix ∧
      F.basisMatrix (inr ()) = Pi.single (inl (1 : Fin 2)) 1 := by
  obtain ⟨c, hc, norm_c⟩ := P.isAdelic.exists_norm_neg_one
  let equiv : SplitIndex m ι ≃ {i : 𝔰.κ // 𝔰.k₀ ≠ i} := equivOfCardEq (by simp +arith [hm])
  let C : Matrix (SplitIndex m ι) (SplitIndex m ι) A :=
    fromBlocks 1 (fromCols 0 (P.τ • 1)) (fromRows 0 (c • 1))
      (fromBlocks 1 0 0 ((-star P.τ * c) • 1))
  let E : Matrix 𝔰.MiddleIndex (Fin 2 ⊕ SplitIndex m ι) A :=
    inclMatrix A (![inl 𝔰.k₀, inr ()] ⊕ᵥ fun i ↦ inl (equiv i)) *
      fromBlocks !![-1, -N * P.τ; 0, 1] 0 0 C
  have integral_E : IsIntMatrix P.R E := by
    dsimp only [E]
    apply IsIntMatrix.mul
    · simp [IsIntMatrix, inclMatrix, Matrix.one_apply, ite_mem]
    · simp [C, hc, hN.1, IsIntMatrix, IntegralPlace.data_mem, Matrix.one_apply, ite_mem]
  have gram_E : Eᴴ * latMiddleGram 𝔰 N * E = planeSumGram (hyperbolicGram _ 1) := by
    have h_ne (i : SplitIndex m ι) : (equiv i : 𝔰.κ) ≠ 𝔰.k₀ := (equiv i).prop.symm
    have trace_tau := P.tau_add_star
    dsimp only [E]
    rw [gram_mul, gram_inclMatrix]
    simp [← Matrix.ext_iff, Matrix.mul_apply, C, latMiddleGram, diagonal, h_ne,
      Subtype.val_inj, fromBlocks_conjTranspose, conjTranspose_fromRows_eq_fromCols_conjTranspose,
      conjTranspose_fromCols_eq_fromRows_conjTranspose, mul_assoc, mul_add, Finset.mul_sum,
      Finset.sum_add_distrib, Matrix.one_apply]
    grind
  have det_E : P.md (latMiddleGram 𝔰 N).det = 1 := by
    obtain ⟨V, hV, hV_eq⟩ := (isUnimodular_latMiddleGram 𝔰 hN).2
    rw [← hV_eq]
    exact P.md_det_eq_one hV
  refine ⟨⟨E, gram_E, by lia, det_E⟩, integral_E, ?_⟩
  have row : (inclMatrix A (![inl 𝔰.k₀, inr ()] ⊕ᵥ
      fun i ↦ inl (equiv i))) (inr ()) = Pi.single (inl (1 : Fin 2)) 1 := by
    ext i
    rcases i with i | i
    · fin_cases i <;> simp [inclMatrix, Matrix.one_apply ]
    · simp [inclMatrix, Matrix.one_apply ]
  have product_row : E (inr ()) =
      (Pi.single (inl (1 : Fin 2)) 1 : Fin 2 ⊕ SplitIndex m ι → A) ᵥ*
        fromBlocks !![-1, -N * P.τ; 0, 1] 0 0 C := by
    ext i
    simp only [E, Matrix.mul_apply, Matrix.vecMul, dotProduct, row]
  change E (inr ()) = _
  rw [product_row]
  ext i
  rcases i with i | i
  · fin_cases i <;> simp [Matrix.vecMul, dotProduct, Pi.single_apply]
  · simp [Matrix.vecMul, dotProduct, Pi.single_apply]

private lemma floorBasis_top_row {N : A} (F : HyperbolicBasis ι (latMiddleGram 𝔰 N) m)
    (h_last : F.basisMatrix (inr ()) = Pi.single (inl (1 : Fin 2)) 1) :
    (F.floorBasis 𝔰.top) 𝔰.z = Pi.single (inl (1 : Fin 2)) 1 := by
  ext p
  rw [HyperbolicBasis.floorBasis, mul_inclMatrix, submatrix_apply, Matrix.mul_apply]
  simp only [inclMatrix, Matrix.submatrix_apply, id_eq, Fintype.sum_sum_type]
  rcases p with p | (p | p | p)
  · simp [Matrix.one_apply, h_last, Sum.map]
  · rcases p with p | p <;> simp [Matrix.one_apply, h_last, Sum.map,
      Matrix.fromBlocks]
  · simp [Matrix.one_apply, h_last, Sum.map]
  · rcases p with p | p <;> simp [Matrix.one_apply, h_last, Sum.map,
      Matrix.fromBlocks]

/-- At a finite place, for self-conjugate N in R and a self-conjugate unit g of A lying in R,
and |κ| = |ι| + 2m + 1, the form in the lattice basis has a lattice level
`IntegralPlace.IsLatticeLevel` of modulus g. -/
lemma IntegralPlace.exists_isLatticeLevel {N} [IsHermUnit (latMiddleGram 𝔰 N).splitGram] (hN :
  N ∈ R ∧ star N = N) (hg : g.val ∈ R ∧ star g.val = g) (hm : 𝔰.k = card ι + 2 * m + 1) : ∃ F :
  Level ι (latMiddleGram 𝔰 N) m, P.IsLatticeLevel F ∧ F.g = g := by
  have u := isUnimodular_latMiddleGram 𝔰 hN
  obtain ⟨F, hE, h_last⟩ := exists_integral_hyperbolic_basis hN hm
  let l := 𝔰.besselFrame 𝔰.top; let x : 𝔰.BesselIndex → A := Pi.single (𝔰.indexX₀ 𝔰.k₀) (-1)
  let J := (latMiddleGram 𝔰 N).splitGram; let φ p :=
    F.floorBasis 𝔰.top *ᵥ flatChart (hyperbolicGram _ 1) (P.skewUnitMul (J l l)) p
  obtain ⟨t, hx⟩ : (∀ p, φ p 𝔰.z = p.1.1) ∧ star x ᵥ* J = Pi.single l 1 ∧ x l = 0 :=
    by
      refine ⟨?_, ?_, ?_⟩
      · intro p
        simp only [φ, Matrix.mulVec, dotProduct, floorBasis_top_row F h_last]
        simp [flatChart]
      all_goals simp [x, J, l, splitGram, latMiddleGram, diagonal]
  have measurablePhi : Measurable φ := by
    dsimp only [φ]
    fun_prop
  have inverseMeasurable : Measurable (Ring.inverse : A → A) := measurable_inverse
  have topMeasurable : Measurable (fun p ↦ φ p l) :=
    (measurable_pi_apply l).comp measurablePhi
  have M := measurable_unitary_of_coe (f := fun p ↦
    U.of IsHermUnit.isUnit _ (exists_eichler_orbitPoint_eq (e := φ p) hx).1) (by
      let z : 𝔰.BesselIndex → A := Pi.single l 1
      let pair (u v : 𝔰.BesselIndex → A) := star u ⬝ᵥ J *ᵥ v
      change Measurable (fun p ↦ (1 : Matrix 𝔰.BesselIndex 𝔰.BesselIndex A) +
        Ring.inverse (φ p l) • (vecMulVec (φ p l • x) (star (φ p - z) ᵥ* J) -
          vecMulVec (φ p - z + (pair (φ p - z) (φ p) -
            P.τ * (pair (φ p) (φ p) - pair z z)) • x) (star x ᵥ* J)))
      dsimp only [pair]
      fun_prop)
  have C := isClosed_of_entries_eq_one (J := J) (mem_floorGroup (l := 𝔰.n))
  have w := MeasurableEmbedding.subtypeVal C.measurableSet
  let ν : Measure besselH := .inv (haarMeasure ⟨⟨_, unitaryLevel_open_compact.2.inv.preimage_val
    C⟩, 1, by simp [unitaryLevel_open_compact.1.preimage_val.interior_eq]⟩)
  have n := (w.map_apply ν (unitaryLevel R 1 J)).trans
    ((Measure.inv_apply ..).trans haarMeasure_self)
  refine ⟨.mk F _ _ g _ _ _ (neZero_measureH := ⟨(by simp [·] at n)⟩) ⟨(ae_map_iff M.aemeasurable
    measurableSet_floorGroup).2 (.of_forall fun _ ↦ (exists_eichler_orbitPoint_eq hx).2.1 fun i
    k ↦ by
      simp only [HyperbolicBasis.floorBasis, Fin.val_last, inclMatrix, diagonal_classical,
        diagonal_one', Matrix.mul_assoc, flatChart, skewUnitMul_coe, Units.inv_mul_cancel_left,
        mul_assoc, ← mulVec_mulVec, φ]
      exact Finset.sum_eq_zero (by simp; grind [floorOf])),
    (Measure.map_map (by fun_prop) M).trans (.trans (Measure.map_congr
    ((quasiMeasurePreserving_fst.ae (quasiMeasurePreserving_fst.ae ae_isUnit)).mono fun p k ↦
    (exists_eichler_orbitPoint_eq hx).2.2 ?_ (by simpa [t])))
    (Measure.map_map (g := mulVec _) (by fun_prop) (by fun_prop)).symm)⟩ ⟨w.ae_map_iff.2 (by simp),
    fun s k ↦ (mconv_dirac ..).trans ((w.measurable.measurePreserving _).of_semiconj
    (measurePreserving_mul_right ν ⟨s, k⟩) (by tauto) (by fun_prop)).map_eq, fun y ↦ by
    simp_rw [← n, w.map_apply]; exact measure_le_of_div_mem fun x ⟨v, b, c⟩ ↦ ⟨x, fun k ⟨w, e, f⟩ ↦
      mem_unitaryLevel_of_besselU_mul (mul_mem e ((besselS_le_normalizer_besselU
      (mem_unitriGroup_of_mem_floorGroup (k / x).property) _).1 (inv_mem b))) (k / x).property (by
      simpa [div_eq_mul_inv] using div_mem f c)⟩⟩ hg.2 ⟨intVectors_open_compact_vol.1, by simp,
    intVectors_open_compact_vol.2.1.closure⟩ ⟨unitaryLevel_open_compact.2,
    unitaryLevel_open_compact.1.mul_left.measurableSet⟩, ⟨⟨u.splitGram, hE, hg⟩, ⟨.trans (by
    simp [intVectors_open_compact_vol, -intVectors]) ((measure_mono (s := (intUnits ×ˢ intVectors R
    _) ×ˢ {b | b.val ∈ R}) ?_).trans (le_map_apply M.aemeasurable _)), by tauto⟩, x, hx⟩, rfl⟩
  · dsimp; erw [star_mulVec_dotProduct, mulVec_mulVec, mulVec_mulVec, F.gram_floorBasis,
      form_flatChart] <;> simp +zetaDelta [k]
  rintro ⟨⟨_, w⟩, b⟩ ⟨⟨⟨d, v, r, rfl⟩, y⟩, a⟩
  refine (fun c : ∀ i, φ ((v, w), b) i ∈ R ↦ u.splitGram.mem_unitaryLevel ?_ ?_) (IsIntMatrix.mulVec
    ?_ ?_) <;> simp (maxDischargeDepth := 19) [-sum_sum_type, entrywise, vecMulVec_apply, add_mem,
    vecMul, x, u.splitGram.isIntMatrix _, hE _, J, y _, a.out, *]

namespace IntegralPlace.IsStdLevel

/-- The gauge of depth α, for a self-conjugate unit α of A lying in R: x has size j if α^j x ∈
R, and Λ = 2/md(α). -/
@[simp, no_expose] noncomputable def gauge (α : Aˣ := 1) (hα : α.val ∈ R := by simp)
    (sα : star α.val = α := by simp [*] <;> ring) : Gauge F := by
  have l : (2 : ENNReal) ≤ 2 / P.md α := by
    simpa using ENNReal.div_le_div_left (md_le_one α hα) 2
  obtain ⟨J, c, _, G, o⟩ := h.integral_data.1.isIntMatrix, le_two_of_pow_le_ofReal h.zeta_rank.1,
    h.zeta_rank, h.integral_data.2, one_le_two.trans l
  have L j : (md (α ^ j).val)⁻¹ ≤ (2 / P.md α) ^ j := by grw [← one_le_two]; simp [ENNReal.inv_pow]
  have Z {j n k} (e : j * n + 1 ≤ k) := (mul_le_mul' (c.trans l) (pow_le_pow_left (L j) n)).trans
    ((pow_le_pow_right o e).trans_eq' (by ring))
  refine { ofSize j := {x | α ^ j * x ∈ R}
           Λ := 2 / P.md α
           mul_mem_ofSize := ?_
           sum_mem_ofSize := ?_
           neg_star_mem_ofSize := ?_
           zero_one_mem_ofSize := ?_
           gram_mem_ofSize := ?_
           isCompact_ofSize := ?_
           two_le_and_pairs_le := ?_
           one_le_c_and_ne_top := ?_
           data_mem_ofSize := ?_
           hasMatSize_box := ?_
           hasVecSize_ball := ?_
           md_le := ?_
           volume_le := ?_
           fib := ?_
           com := ?_ }
  rotate_right
  · simp_rw -zeta [closePairs, h.box_eq]
    rintro x hx _ ⟨_, ⟨y, u, hu, rfl⟩, k, hk, rfl⟩ v W
    have σ : SplitIndex 𝔰.ϱ (Fin 𝔰.ϱ) ⊕ Fin (F.volumeExponent + (m + 5)) ≃ ι :=
      equivOfCardEq (by simp; lia)
    let N := (y * x⁻¹).val.val * F.orthonormalPart
    obtain ⟨V, hV, z⟩ := valPair.exists_mul_clear_cols (v.fromRows
      (N ∘ inr ∘ inr ⊕ᵥ ((u⁻¹.val.val - 1) * N) ∘ inl)) (.trans .inl σ.toEmbedding)
    let Y := V.val.submatrix id (σ ∘ inr)
    have w t (a : t ∈ intVectors R _) : Y *ᵥ t ∈ W := by
      have z a j := z a (σ (inr j)) (by simp)
      have integralBasis : IsIntMatrix R F.orthonormalPart := by
        intro i j
        rcases i with i | (i | i)
        · exact zero_mem _
        · exact G.1 i (inr (inr (inl j)))
        · exact zero_mem _
      have integralY : IsIntMatrix R Y :=
        fun i j ↦ hV.isIntMatrix i (σ (inr j))
      have r := hx.1.isIntMatrix_inv.mul (integralBasis.mul integralY)
      have NY_at_star (i : Fin 𝔰.ϱ) j : (N * Y) (eStar i) j = 0 := z (inr (inl i)) j
      have fixed : (u⁻¹.val.val - 1) * N * Y = 0 := by
        ext i j
        rcases i with i | i
        · exact z (inr (inr i)) j
        · rw [Matrix.mul_assoc, Matrix.mul_apply]
          apply Finset.sum_eq_zero
          intro a _
          by_cases ha : ∃ b, a = eStar b
          · obtain ⟨b, rfl⟩ := ha
            rw [NY_at_star, mul_zero]
          · have ha' : ∀ b, a ≠ eStar b := by simpa only [not_exists] using ha
            rw [Matrix.sub_apply, apply_inr_of_mem_besselU (inv_mem hu) _ _ ha',
              Matrix.one_apply, sub_self, zero_mul]
      have vanish : v * Y = 0 := Matrix.ext fun i j ↦ z (inl i) j
      have v_zero : v *ᵥ Y *ᵥ t = 0 := by rw [mulVec_mulVec, vanish, zero_mulVec]
      have first : (x⁻¹.val.val * (F.orthonormalPart * Y)) *ᵥ t ∈ intVectors R _ := r.mulVec a
      have once : u⁻¹.val.val * (N * Y) = N * Y := by
        apply sub_eq_zero.mp
        simpa only [Matrix.sub_mul, Matrix.mul_assoc, Matrix.one_mul] using fixed
      have productAction : (x * (y⁻¹ * u * y) * k)⁻¹.val.val *ᵥ F.orthonormalPart *ᵥ Y *ᵥ t =
          k⁻¹.val.val *ᵥ (x⁻¹.val.val * (F.orthonormalPart * Y)) *ᵥ t := by
        simp only [_root_.mul_inv_rev, Subgroup.coe_mul, GeneralLinearGroup.coe_mul, inv_inv,
          mulVec_mulVec, Matrix.mul_assoc]
        have step : u⁻¹.val.val * (y.val.val * (x⁻¹.val.val * (F.orthonormalPart * Y))) =
            y.val.val * (x⁻¹.val.val * (F.orthonormalPart * Y)) := by
          simpa only [N, Subgroup.coe_mul, GeneralLinearGroup.coe_mul, Matrix.mul_assoc] using once
        rw [step, ← Matrix.mul_assoc y⁻¹.val.val y.val.val]
        simp
      refine ⟨v_zero, ?_, ?_⟩
      · change x⁻¹.val.val *ᵥ F.orthonormalPart *ᵥ Y *ᵥ t ∈ intVectors R _
        simpa only [mulVec_mulVec, Matrix.mul_assoc] using first
      · dsimp only
        rw [← _root_.mul_assoc x (y⁻¹ * u * y) k, productAction]
        simp only [mulVec_mulVec]
        have congruent : IsIntMatrix R (F.g⁻¹.val • (k⁻¹.val.val - 1)) := (inv_mem hk).2
        have integral : IsIntMatrix R (x⁻¹.val.val * (F.orthonormalPart * Y)) := r
        have result := (congruent.mul integral).neg.mulVec a
        simp only [Matrix.smul_mul, Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mulVec,
          Matrix.sub_mulVec, ← smul_neg, neg_sub] at result
        exact result
    refine ⟨P.contentIndex 0 ∘ Yᴴ.mulVec, by fun_prop,
      fun u ↦ ⟨le_iInf (exists_content · |>.elim fun t ⟨r, a, b, f⟩ ↦
        .trans_eq (ENNReal.inv_le_inv.2 (md_le_volume (u := star t) fun x k ↦
          ⟨_, w (x • star r) (by simp [k, a _]), by
            simp [← b, ← star_dotProduct_star, dotProduct_mulVec, star_vecMul, mul_comm]⟩))
          (by simp [f])), le_iInf fun _ ↦ measure_mono fun c a i ↦ ?_⟩, fun j ↦
      (lintegral_contentIndex_pow_le c σ 0 _ hV ⟨rfl, card_fin _, by lia⟩).trans
        (Z (by simp; nlinarith))⟩
    have H {v w} (a : v ∈ intVectors R _) b : star v ⬝ᵥ T.splitGram *ᵥ w ∈ R :=
      sum_mem fun i _ ↦ mul_mem (isAdelic.toIsStarStable.star_mem (a i)) (J.mulVec b i)
    obtain ⟨_, ⟨a, b⟩, _, ⟨c, d⟩, e⟩ := a _ (w _ (single_mem_intVectors i))
    simpa [entrywise, mul_comm] using isAdelic.toIsStarStable.star_mem
      ((e.trans (by simp [mulVec_sub, ← inverse_star_unit, G]; grind)).symm.subst
      (sub_mem (add_mem (H a d) (H b c)) (mul_mem G.2.1 (H b d))))
  exacts [(by grind [R.mul_mem · ·]), by simp_all [pow_succ'], ⟨by simp, by constructor
    <;> exact (by simpa [*] using isAdelic.toIsStarStable.star_mem ·)⟩, by simp [pow_mem hα], by
    simp_all
    [h.integral_data.1.isUnit_det_and_isIntMatrix_inv.2 _], (isCompact_O.preimage_smul <|
    α ^ ·), by lia, by simp [ENNReal.div_eq_top_iff], by simp [*, G.1 _], by
    simp_all [h.box_eq, unitaryLevel, mem_intGL, -Sum.forall], by simp_all [h.box_eq], fun j u k ↦
    (L j).trans' (by simpa [mul_comm] using md_le_one (α ^ j * u) k),
    (L · |>.trans (by bound) |> (volume_setOf_mul_mem _).trans_le),
    fun σ _ j k n ↦ (quadricMeasure_cone_le c k _).trans (Z (by nlinarith))]

@[simp] lemma gauge_ofSize (α : Aˣ) (hα : α.val ∈ R) (sα : star α.val = α) (j : ℕ) :
    (h.gauge α hα sα).ofSize j = {x : A | (α.val ^ j) * x ∈ R} := by
  simp [gauge]

@[simp] lemma gauge_Lambda (α : Aˣ) (hα : α.val ∈ R) (sα : star α.val = α) :
    (h.gauge α hα sα).Λ = 2 / P.md α := by
  simp [gauge]

/-- For a standard level, a self-conjugate unit g in R, a < ϱ and a subgroup S of 𝒩_{<a}, the
set S·K(g) has η_a-mass md(g)^(k + 1 + 2(ϱ − a − 1) + 1/2), the number `Level.floorModulus`. -/
lemma heisenbergMeasure_eq_floorModulus (hg : g.val ∈ R ∧ star g.val =
    g) (a : Fin 𝔰.ϱ) {S} (hS : S ≤
  unipotentBelow a) : heisenbergMeasure a {y | ∃ u ∈ S,
  u * (y * 1) ∈ unitaryLevel R g T.splitGram} = F.floorModulus a g := by
  rw [heisenbergMeasure, dite_eq_left a.isLt, map_apply (by fun_prop)
    measurableSet_exists_mul_mem_level,
    (Set.ext fun p ↦ ?_ : _ ⁻¹' _ = Set.univ.pi (fun _ ↦ {x | g⁻¹.val * x ∈ R}) ×ˢ _), prod_prod,
    skewMeasure_setOf_mul_mem g⁻¹ (by simp [← inverse_star_unit, *])]
  · simp [volume_pi_pi, floorModulus, ↓card_succ_le_floorOf, ENNReal.inv_rpow]
  · obtain ⟨w, e⟩ := MulAction.surjective g (inclMatrix A Subtype.val *ᵥ p.1)
    rw [Set.mem_prod, show p.1 ∈ _ ↔
      g⁻¹.val • g • w ∈ intVectors R _ by simp [e, inclMatrix_val_mulVec, dite_mem, -inclMatrix]]
    refine ⟨fun ⟨u, b, k⟩ ↦ (h.gauge.mem_vecsOfSize_of_heisenbergElem (i := 0) ⟨u, hS b,
      (by simpa using! k.2 · _)⟩).elim ?_,
      (⟨1, S.one_mem, h.integral_data.1.mem_unitaryLevel hg.1 <| ·.elim ?_⟩)⟩ <;> simp +contextual
      (maxDischargeDepth := 19) [-Sum.forall, -sum_sum_type, TraceOne.heisenbergElem, eichlerMap,
      vecMulVec, Units.smul_def, ← mul_assoc, ↓← e, hg, mul_right_comm _ _ g.val, sub_eq_add_neg,
      add_mem_cancel_right, vecMul, mulVec, dotProduct, add_assoc, h.integral_data.1.isIntMatrix _]

lemma ascConv_unitaryLevel (hg : g.val ∈ R ∧ star g.val = g) j : j ≤ 𝔰.ϱ →
  ascConv heisenbergMeasure j (SetLike.coe (unitaryLevel R g T.splitGram)) = ∏ l ∈ .range j,
  F.floorModulus l g := j.rec (by simp) fun j i a ↦ by rw [Finset.prod_range_succ, ← i (by lia),
  ← heisenbergMeasure_eq_floorModulus hg ⟨j, a⟩ le_rfl, ← ascConv_mconv_unfolding]; simp

lemma unfold_besselU {c} {θ : Measure T.G} [SFinite θ] (hg : g.val ∈ R ∧ star g.val = g) :
    (ascConv heisenbergMeasure (𝔰.ϱ + 2) ∗ₘ θ) {y | y * c ∈ unitaryLevel R g _} =
  (∏ l ∈ .range 𝔰.ϱ, F.floorModulus l g) * θ {y | ∃ u ∈ T.besselU, u * (y * c) ∈ unitaryLevel R g
  _} := by simp [↓ascConv_mconv_unfolding, unipotentBelow_eq_besselU, h.ascConv_unitaryLevel hg]

/-- For a standard level F at a finite place, the group K of integral isometries has measure
M(K) at most 1 + 2^(−(ϱ+1)). -/
lemma groupMeasure_boxSet_le : F.groupMeasure F.boxSet ≤ .ofReal (1 + 2⁻¹ ^ 𝔰.n) :=
  h.zeta_rank.1.trans' (.trans (by simpa [h.box_eq, floorModulus, IsNear, stackMeasure_zero_eq]
  using (h.unfold_besselU (g := 1) (c := 1) (by simp)).le) (F.upperMeasure_isNear_le
  (h.gauge.floorMassLe_one · (Gauge.hasFibreBound_floorQuadric_of_le
  (quadricMeasure_cone_le (le_two_of_pow_le_ofReal h.zeta_rank.1) (by simp) (1 ^ _))) ·
  |>.trans_eq (by simp [volume_O])) 0 1))

/-- For a standard level at a finite place with integers R and l + i = ϱ, the measure
`Level.stackMeasure` l (i+2) of U(V_l) gives the group K of integral isometries mass at least
vol(R^×)^(i+1). -/
lemma le_stackMeasure_boxSet i l (c : l + i = 𝔰.ϱ) : volume P.intUnits ^ (i + 1) ≤
  F.stackMeasure l (i + 2) F.boxSet := h.box_eq.elim fun v ⟨B, n, _⟩ ↦ by
  have k σ θ [SFinite θ] : σ F.boxSet * θ F.boxSet ≤ (σ ∗ₘ θ) F.boxSet := (prod_prod ..).ge.trans
    ((measure_mono fun _ ↦ by simp_all).trans (le_map_apply (by fun_prop) _))
  induction i generalizing l with
  | zero =>
    simpa [descConv, floorMeasure, ← c] using (mul_le_mul' n.ge v).trans (k ..)
  | succ i ih =>
    have := by simpa [floorModulus, ← B] using
      h.heisenbergMeasure_eq_floorModulus (g := 1) (by simp) ⟨l, by lia⟩ bot_le
    grw [pow_succ, stackMeasure, descConv, ← k, ← ih _ (by lia), ← k, floorMeasure,
      ite_eq_left (by lia), ← k, this, one_mul, mul_one, ← le_map_apply (by fun_prop), B,
      ← withDensity_apply_le, ← meas_le_lintegral₀ (by fun_prop), restrict_eq_self] <;> rintro _ ⟨d,
        c, b, rfl⟩
    exacts [inv_mem (h.integral_data.1.mem_unitaryLevel R.one_mem (by simp [floorWeyl, weylOn, *])),
      one_le_pow₀ (by simpa using md_le_one _ b)]

instance isHaarMeasure_groupMeasure : F.groupMeasure.IsHaarMeasure := h.unimodular.elim fun ν ⟨_,
  _⟩ ↦ (exists_eq_smul_haar ν F.isMulRightInvariant_groupMeasure).elim fun d e ↦ e ▸ .smul _ (by
  simp [·, stackMeasure_ne_zero] at e) (by simpa [e, ·, h.box_eq,
  unitaryLevel_open_compact.1.measure_ne_zero ν] using h.groupMeasure_boxSet_le)

end IntegralPlace.IsStdLevel

end GRH
