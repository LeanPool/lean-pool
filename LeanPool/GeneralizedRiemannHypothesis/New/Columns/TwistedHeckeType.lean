/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Luke Sernau, Anthropic contributors
-/
module

public import LeanPool.GeneralizedRiemannHypothesis.New.TwistedHecke.ElementaryDivisors
public import LeanPool.GeneralizedRiemannHypothesis.New.Seesaw.LiftCharacters

-- Adapted for Lean Pool from lsernau/grh-lean, compact edition (72fead1).

/-! A Frobenius-twisted Hecke operator has small elementary divisors. An integrally scaled Hecke
operator above p, on forms at tops linked in a circle by Frobenius and conjugation, has elementary
divisors of small mean exponent outside a small share, so using it once per theta lift to keep
divisibility when the partner of a top is a top costs little index. Integral scalings of Hecke
operators and, for GL(2) over Q and regular p, slopes of T_p of at most about k/(p+1) are known.
Related work: Arsovski, Limiting measures of supersingularities, 2019; Liu–Truong–Xiao–Zhao, Slopes
of modular forms and geometry of eigencurves, 2023; Fakhruddin–Pilloni, Hecke operators and the
coherent cohomology of Shimura varieties, 2021.

Trading denominators at the level prime for a column operator. On columns ramified at the level
prime N, a chain of lifts whose data have denominator N equals a scalar of controlled denominator
times a chain with data given mod N, applied after a power of a Gauss-sum-weighted Hecke operator at
N, so the chain loses little divisibility at N on a submodule of small index. Hecke-type operators
passing through a theta lift, for data with ramified characters at a split prime, are known. Related
work: Z. Liu, Test Schwartz functions at p for theta lifts of Hida families, 2025; Rallis,
Langlands' functoriality and the Weil representation, 1982.

This file: Valuation at N of character factors and of data given modulo N. Chain with denominators N
equals scalar times chain mod N after Gauss-sum operator. Valuation of the restricted chain at the
level prime N on a submodule. Scaled Hecke operator on algebraic forms has elementary divisors of
small mean exponent. -/

@[expose] public section

namespace GRH

seal Finset.univ Finset.sum Finset.prod

open Ideal IsSplitLevel QuadField Matrix NumberField Parameters Real Ideal.Quotient Data Finset
  Space
variable {P} (D : Data P) (ϑ) [PadicPlace D.N] [l : IsSplitLevel D.nonInducedPlaces D.N]

lemma Data.norm_detCharAt_diagN_le {i} (hi : i ≤ 2 * D.m) k j S : ‖ιₚ (detCharAt
  (D.chainChar ϑ i).baseChange k (l.diagN (D.InitIndex j) S))‖ ≤ D.N ^ (2 * D.f * D.b) := by
  grw [norm_detCharAt_diagN_anti (n' := InitIndex _ j) bot_le, ← atPlaces_embedGL (diagN ..)]
  · simp only [detCharAt, Nat.bot_eq_zero, CharP.cast_eq_zero, neg_zero, MulChar.toUnitHom_eq,
      MonoidHom.coe_comp, Function.comp_apply, MulChar.coe_equivToUnitHom,
      GeneralLinearGroup.val_det_apply, localChar_det, zpow_ofNat, pow_zero, mul_one]
    erw [D.hasWeight_liftChar.norm_padic_eq_prod ιₚ _ (unitary _).one_mem.2,
      ← G.det_of_supportedOn (s := 1) disjoint_star
      (embedGL_mem_supportedOn _), mul_right_comm, rpow_mul_natCast (by simp), ← Finset.prod_const]
    gcongr
    erw [G.det_snd, ← star_star (det _), adeleExtension_star, ← det_conjTranspose,
      ← U.inv_val_eq_conjTranspose, RingHom.map_det,
      congr($(adeleExtension_map_diagN ..)⁻¹.val.det)]
    split <;> grw [← D.w_le_two_mul_b hi τ] <;> simp [norm_p_eq_inv, NeZero.one_le, one_le_pow₀]

omit [IsSplitLevel D.nonInducedPlaces D.N] in
private lemma good_induced_integer :
    ∃ δ : 𝓞 P.K, 1 ≤ ‖ιₚ (star ↑δ * P.d)‖ ∧
      ∀ τ : D.Φ, algebraMap (𝓞 P.K) (𝓞 D.E) δ ∈ (D.inducedPlace τ).asIdeal := by
  let q : 𝓞 P.K →+* 𝓞 D.E ⧸ (D.inducedPlace 1).asIdeal := algebraMap _ _
  have kernel (x : 𝓞 P.K) : q x = 0 ↔ ‖ιₚ x‖ < 1 :=
    phi_algebraMap .. ▸ eq_zero_iff_mem.trans (mem_placeOfEmb ..)
  have cardResidue : Nat.card (𝓞 D.E ⧸ (D.inducedPlace 1).asIdeal) = D.N := by
    rw [← Ideal.absNorm_eq_natCard]
    exact q_eq_of_modEq_one D.N_modEq_one (D.p_mem_inducedPlace 1)
  obtain ⟨c, hc⟩ : ∃ c : ℕ, c • 1 = q (c₀ P.d) :=
    mem_multiples_of_prime_card cardResidue one_ne_zero
  let δ : 𝓞 P.K := c₀ P.d - c
  refine ⟨δ, ?_, fun τ ↦ ?_⟩
  · have nonzero : q (star δ * P.d) ≠ 0 := by
      suffices 1 - q (c₀ P.d) - c ≠ 0 ∧ q P.d ≠ 0 by simpa [δ] using this
      grind [two_mul, map_natCast, map_sqrtNegDInt_sq q,
        (FinPlace.charP_quotient _ (D.p_mem_inducedPlace 1)).cast_eq_zero_iff,
        not_dvd_N₁_mul_d_of_modEq_one D.N_modEq_one]
    simpa using (kernel _).2.mt nonzero
  · erw [mem_placeOfEmb, ιₚ.comp_apply, phi_algebraMap, ← kernel]
    simp [δ, ← hc]

private lemma projected_translate_standardData (x : D.Translations) (j : ℕ) (δ : 𝓞 P.K)
    {𝔪 : Modulus D.E} (places : 𝔪.places = Set.range ((↑) : D.nonInducedPlaces → FinPlace D.E)) :
    (D.homX j).projOn 𝔪.places (D.translateDatum x j).val ∈
      Parameters.standardData (p := D.N) (D.homX j) δ := by
  erw [Space.projOn_finHeisOp _ (by simp [intVacuum]), boxIndicator_apply]
  split_ifs with box
  · rw [one_smul]
    refine Submodule.subset_span ⟨_, fun i w hw ↦ ?_, rfl⟩
    have localPlace : w ∈ 𝔪.places.conjClosure := by
      simp_all [l.natCast_mem_iff]
    have integral : idem 𝔪.places.conjClosure * x j i ∈ Ô D.E := by tauto
    exact mul_mem (w.coe_algebraMap_mem _ _ (algebraMap (𝓞 P.K) (𝓞 D.E) δ))
      (idem_mul_mem_Ô.1 integral w localPlace)
  · simp

/-- For ι : ℂ → ℂ_N and j < m, cut the j-th datum of x by the indicator of integral matrices
with last column ≡ the last basis vector at the primes `Data.nonInducedPlaces`. Its kernel
multiplies ι-gauges by at most N^{fb}. -/
lemma Data.name_lastColDatum_mem_raises x {j} (hj : j < D.m) :
    IsSplitLevel.name (P := D.nonInducedPlaces) (lastColDatum lastBasisVector)
      (translateDatum x j) ∈ (liftKernel ϑ j).raises 1 1 (D.N ^ (D.f * D.b)) := by
  obtain ⟨δ, normLower, inInduced⟩ := good_induced_integer D
  obtain ⟨𝔪, places, contains⟩ : ∃ 𝔪 : Modulus D.E,
      𝔪.places = Set.range ((↑) : D.nonInducedPlaces → FinPlace D.E) ∧
      (univ.inf fun w : D.nonInducedPlaces ↦ w.val.asIdeal) ≤ 𝔪.ideal :=
    exists_modulus_places_eq (by simp [star_notMem])
  let weight : ℕ := absNorm (span {(D.N : 𝓞 D.E)}) ^ Fintype.card (D.X (j + 1) × D.X j)
  let Θ : (D.homX j).finitePart := IsSplitLevel.name (P := D.nonInducedPlaces)
    (lastColDatum lastBasisVector) (translateDatum x j)
  let conjugate : 𝓞 D.E := star (algebraMap (𝓞 P.K) (𝓞 D.E) δ)
  have natMem : (D.N : 𝓞 D.E) * (1 : ℕ) ∈ 𝔪.ideal :=
    contains (by simpa using IsSplitLevel.natCast_mem)
  have conjugateMem : conjugate ∈ 𝔪.ideal := by
    apply contains
    suffices ∀ w ∈ D.nonInducedPlaces, conjugate ∈ w.asIdeal from by simpa
    simpa [conjugate, nonInducedPlaces] using inInduced
  let test (T : D.X (j + 1) × D.X j → 𝔪.ResRing) : ℂ :=
    if (fun a w ↦ residueEquiv (w : D.nonInducedPlaces)
      (modulusResidue 𝔪 (places.ge ⟨w, rfl⟩) (vecToMat T a (.inr ())))) = lastBasisVector
      then 1 else 0
  have equals : (D.homX j).name 𝔪.places (𝔪.liftFn test) (D.translateDatum x j).val = Θ.val := by
    simp [Θ, IsSplitLevel.name, lastColDatum, test, IsSplitLevel.liftFn_eq_residueDatum,
      ← GRH.liftFn_eq_residueDatum places, places]
    rfl
  have integral (T : D.X (j + 1) × D.X j → 𝔪.ResRing) : test T ∈ integralAway 1 := by
    unfold test
    split_ifs
    exacts [one_mem _, zero_mem _]
  have translate (z : D.X (j + 1) × D.X j → 𝔸f D.E)
      (hz : z ∈ (translations _ 1 (star (conjugate : 𝔸f D.E))).carrier) :
      (D.homX j).finHeisOp z ((D.homX j).projOn 𝔪.places (D.translateDatum x j).val) ∈
        Parameters.standardData (p := D.N) (D.homX j) δ :=
    finHeisOp_mem_standardData (fun i w _ ↦ by simpa [conjugate, one_notMem] using! hz i w)
      (projected_translate_standardData D x j δ places)
  have standard : (weight : ℂ) • Θ.val ∈ Parameters.standardData (p := D.N) (D.homX j) δ := by
    rw [← equals]
    exact (isAdmissibleComb_name _ 𝔪 (B := 0) natMem integral id rfl
      ⟨algebraMap _ _ conjugate, by simpa using eq_zero_iff_mem.2 conjugateMem⟩).smul_mem
      (by simp) translate
  have δNonzero : δ ≠ 0 := fun h ↦ by norm_num [h] at normLower
  change Θ ∈ _
  have weightNe : (weight : ℂ) ≠ 0 := by simp [weight, NeZero.ne]
  rw [← inv_smul_smul₀ (a := (weight : ℂ)) weightNe Θ]
  unfold liftKernel
  refine Kernel.smul_mem_raises _ (mem_raises_of_standardData δNonzero standard) ?_
  unfold weight
  grw [norm_star_piG_le_one, ← normLower, absNorm_span_natCast, RingOfIntegers.rank,
    finrank_eq_two_mul_card_infinitePlace, ← pow_mul]
  simp only [Fintype.card_prod, ↓card_X, Nat.cast_pow, map_inv₀, map_pow, map_natCast, norm_inv,
    norm_pow, norm_p_eq_inv, inv_pow, ← rpow_natCast, Nat.cast_mul, Nat.cast_ofNat, inv_inv, ne_eq,
    one_ne_zero, not_false_eq_true, div_self, one_pow, mul_one, Nat.one_lt_cast, D.N_prime.one_lt,
    rpow_le_rpow_left_iff]
  grw [D.n_mono hj, n_mono _ hj.le]
  exact D.le_of_hasLogBound

seal liftKernel Kernel.lift SmoothForm

/-- Some t with ‖ι t‖ ≤ N^{4fb(ϱ+1)} serves all data v_j and ramified columns φ: the chain of ϱ+1
pairs `Data.pairTranslates` of projected v_j at φ is t times the chain with data ω(d_j,
d_{j+1})(𝐛 ⊗ v_j) at F^{ϱ+1}φ (`IsSplitLevel.lastColDatum` of the last basis vector,
`Data.diagPointN`, `IsSplitLevel.fourierOp`). -/
lemma Data.chain₂_pairTranslates_eq_smul_chain {P} (D : Data P) [PadicPlace _] ϑ (l :=
  D.isSplitLevel_nonInducedPlaces) : ∃ t, ‖ιₚ t‖ ≤ D.N ^
  (2 * D.m * D.f * D.b) ∧ ∀ (v : ∀ _, _), ∀ φ ∈ D.ramifiedColumns,
  chain₂ (D.liftKernel ϑ) (D.pairTranslates (projOnFinPart _ D.piPlaces <| v ·)) (D.ϱ + 1) φ = t •
  chain (D.liftKernel ϑ) (fun j ↦ (D.liftKernel ϑ j).ω (D.diagPointN j, D.diagPointN _) <|
    IsSplitLevel.name (P := D.nonInducedPlaces) (lastColDatum lastBasisVector) (v j)) _
    ((fourierOp (D.nonInducedRep 0) ^ (D.ϱ + 1)) φ) := by
  let factor (j : ℕ) : ℂˣ :=
    ((detCharAt (D.chainChar ϑ (j + 1)).baseChange (D.n j)
        (diagN (P := D.nonInducedPlaces) (D.InitIndex (j + 1)) D.nonInducedPlaces)) *
      ((detCharAt (D.chainChar ϑ (j + 1)).baseChange (D.n (j + 1))
        (diagN (P := D.nonInducedPlaces) (D.InitIndex j) D.nonInducedPlaces)))⁻¹)⁻¹
  refine ⟨_, ?_, fun v φ a ↦ have o j f g k := eq_inv_smul_iff.2 (congr($(D.liftKernel_ω ϑ j) _ _
    ).trans (l.pairWeilFinite_name g f _ _ k (v j))).symm
    have w j a b Φ φ := by simpa using
      (D.liftKernel ϑ j).lift_equivariant a b Φ (smoothFormRep _ _ a⁻¹ φ)
    .trans (congrArg (compUpTo · _ _) (by
      ext
      simp only [TensorChain.liftInPairs, pairTranslates,
        l.translateSum_eq_sum_name D.isSplitLevel_piPlaces, lastColDatum,
        by simpa [↓spaceChar_rankTwist] using And.intro (o · · · 1) (o · · 1 ·⁻¹),
        charDatum, TensorProduct.tmul_smul, map_sum,
        LinearMap.map_smul_of_tower, TensorProduct.lift.tmul, LinearMap.smul_apply,
        LinearMap.flip_apply, LinearMap.compl₁₂_apply, smul_smul, LinearMap.coe_sum,
        LinearMap.coe_smul, Finset.sum_apply, Pi.smul_apply, LinearMap.llcomp_apply, w, map_one,
        one_apply_eq_self, inv_one, AddSubmonoidClass.coe_finsetSum, SetLike.val_smul_of_tower,
        smoothFormRep_apply_apply_coe, rightRegular_apply_apply, conjEmbedGL,
        MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_comp, MonoidHom.coe_ofClass,
        Function.comp_apply, map_inv, diagN_eq_sdiff_mul D.piPlaces, map_mul, _root_.mul_inv_rev,
        MulAut.conj_apply, LinearMap.coe_comp, LinearMap.applyₗ_apply_apply,
        FunLike.coe_mul_eq_comp, Representation.inv_self_apply, smul_sum, smul_eq_mul]
      simp only [inv_inv, mul_assoc, inv_mul_cancel_left]
      rfl))
      (compUpTo_pairs_eq_smul D.nonInducedRep (γ := fun j ↦ ↑(factor j))
        (L := fun j ↦ (D.liftKernel ϑ j).lift ∘ₗ _ ∘ₗ .applyₗ _ ∘ₗ name)
        (fun j ↦ ⟨fun b c f ↦ by
          simp [↓← funext (liftIntegralFn_mul (M := ·) l.reduction f b c), w, conjEmbedGL,
            by simpa [detCharAt_inclGL _ (D.charUnramifiedAt_rankTwist_of_N_mem _ _
              _ · <| l.natCast_mem _ ·)] using o j f (inclGL b) (inclGL c)⁻¹],
          fun φ ↦ by
          simp only [conjEmbedGL, MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_comp,
            MonoidHom.coe_ofClass,
            Function.comp_apply, map_inv, MulAut.conj_apply, lastRowDatum, LinearMap.coe_comp,
            LinearMap.applyₗ_apply_apply, w,
            ← funext lastRowDatum_conj_u₀, inv_inv, coe_units_inv,
            by simpa [↓spaceChar_rankTwist, ↓card_X] using (o j · l.diagNInv l.diagNInv),
            LinearMap.map_smul_of_tower, LinearMap.smul_apply]
          rw [← Units.smul_def, smul_smul]
          simp [factor]⟩) (mem_ramified_of_mem_ramifiedColumns _ a) _)⟩
  dsimp only [factor]
  simp only [Units.val_mul, isUnit_iff_ne_zero, ne_eq, Sum.exists, Subtype.forall,
    _root_.mul_inv_rev,
    inv_inv, Units.val_inv_eq_inv_val, prod_mul_distrib, prod_inv_distrib, nsmul_eq_mul,
    map_mul, map_prod, map_natCast, map_inv₀, norm_mul, norm_prod, norm_inv]
  grw [norm_detCharAt_diagN_le, norm_detCharAt_diagN_le,
    IsUltrametricDist.norm_natCast_le_one, mul_inv_le_one_of_le₀] <;>
    (try gcongr) <;> simp [← rpow_mul_natCast, ← sq, m_eq_two_mul_varrho_add_two, prod_nonneg,
    norm_detCharAt_diagN_anti, D.n_mono _] <;> grind

open GeneralLinearGroup Function TwistingData Gf ComplexConjugate WithZero Fintype

private lemma named_omega_commute {P} (D : Data P) [PadicPlace D.N]
    (l := D.isSplitLevel_nonInducedPlaces) (ϑ : D.TameChar) (j : ℕ) (x : D.Translations)
    (a : D.columnLevel j) (b : D.columnLevel (j + 1)) :
    let t := (D.liftKernel ϑ j).ω (D.diagPointN j, D.diagPointN (j + 1)) ∘ₗ
      IsSplitLevel.name (P := D.nonInducedPlaces) (lastColDatum lastBasisVector)
    (D.liftKernel ϑ j).ω (a, b) (t (translateDatum x j)) =
      t ((D.liftKernel ϑ j).ω (a, b) (translateDatum x j)) := by
  dsimp
  obtain ⟨⟨A, r, e⟩, B, s, f⟩ := D.atPlaces_conj_mem_mirabolic a,
    D.atPlaces_conj_mem_mirabolic b⁻¹; ext1
  simp only [liftKernel_ω, lastColDatum, pairWeilFinite_name, card_sum, Fintype.card_fin,
    card_unique, LinearMap.map_smul_of_tower, SetLike.val_smul_of_tower,
    pairWeilFinite_apply_apply_coe, smul_left_cancel_iff]
  dsimp [IsSplitLevel.name, comp_def]
  rw [← atPlaces_embedGL (diagN ..), ← atPlaces_embedGL (diagN (InitIndex _ j) _),
    pairWeil_name_of_mem disjoint_star (hΨ := by
    simpa only [onHom_snd_inv_mulVec, vecToMat_matToVec, Matrix.map_mul, comp_def] using!
      (l.isSchwartzBruhat_liftFn _).comp_mulVec
      (G.onHom (s := 1) (s' := 1) ((1, _), 1, _)).2⁻¹.val)
    (levelOf_le_Kf a.property.1) (levelOf_le_Kf b.property.1)]
  congr! 3; convert liftIntegralFn_mul l.reduction _ A B using 2 <;> simp [*, Matrix.mul_assoc,
    mul_apply_eq_vecMul, vecMul_transpose, -val_map_apply, show _ᵀ _ = _ from (mulVec_single_one ..
    ).symm.trans r, (mulVec_injective_of_isUnit (Units.isUnit _)).eq_iff' s] <;> norm_cast

/-- For ι : ℂ → ℂ_N, Ψ good for ϑ, and a ramified column φ with F^{ϱ+1}φ a column integral at
`Data.diagPointN` (F = `IsSplitLevel.fourierOp` of `Data.nonInducedRep`), B_μφ has ι-gauge at most
N^{3mfb} everywhere. -/
lemma Data.gaugeLe_Bmu_at_N {P} (D : Data P) [PadicPlace D.N] (l := D.isSplitLevel_nonInducedPlaces)
  {ϑ Ψ} (H : IsGoodDatum ϑ Ψ) {φ} (r : φ ∈ D.ramifiedColumns) (hφ : (fourierOp (D.nonInducedRep 0) ^
  (D.ϱ + 1)) φ ∈ integralFormsAt D.Column (D.diagPointN 0)) : GaugeLe 1 (D.N ^ (3 * D.m
  * D.f * D.b)) (Bμ ϑ Ψ φ) := (D.chain₂_pairTranslates_eq_smul_chain ϑ).rec fun t h ↦
  GaugeLe.restrictToY_of_diag D (D.adeleExtension_map_diagN _ _) fun g ↦ by
  have b := H.gaugeLe_chain ϑ.toTameChar.coprime.coprime_mul_left (fun j ↦ (D.liftKernel ϑ j).ω (_,
    _) ∘ₗ IsSplitLevel.name (P := D.nonInducedPlaces) (lastColDatum lastBasisVector))
    (fun j x _ a b hb ↦ named_omega_commute D l ϑ _ x a ⟨b, hb⟩) _ (φ := ⟨_, hφ.1⟩)
    (fun x _ _ h _ _ _ ↦ by
      simpa [Kernel.ω_ω] using name_lastColDatum_mem_raises _ _ x h ..) hφ.2 g
  have := by simpa [*, smul_comm _ t, ← Ψ.smul_sum] using H.chain_at_N φ
  simp only [Nat.mul_zero, Subtype.forall, mem_levelSpace, MonoidHom.one_apply, one_smul,
    LinearMap.coe_comp, Function.comp_apply, LinearMap.finsupp_sum_apply, LinearMap.smul_apply,
    sum_const, Finset.card_range, nsmul_eq_mul, Submodule.coe_subtype,
    @id (_ = 2 * (_ + 1)) D.m_eq_two_mul_varrho_add_two ▸ this, SetLike.val_smul, Pi.smul_apply,
    weylGauge_smul, ge_iff_le] at *
  grw [b, h.1]; simp [← rpow_add, NeZero.pos]; grind

private lemma letterMatrix_of_unitary {E : Type} [Field E] [CMType E]
    {n : Type} [Fintype n] {k r N p : ℕ} [Fact p.Prime] [NeZero p] [PadicPlace p]
    {w : ValuationSubring E} (T : TwistingData N ↥w embValRing) (e : T.p = p)
    (q : n ≃ Fin k) (s : ZMod N) (φ : E →+* ℂ)
    (hι : ∀ x : w, (T.ι s x : ℂ) = (if T.isEven s then φ else φ.comp conj) x)
    (γ : U (stdSpace E n).J) (g β : GL (Fin k) w)
    (hγ : γ.val =
      (GeneralLinearGroup.map w.subtype ∘ reindexGL q.symm) β *
        diagGL (if q · < r then Units.mk0 (p : E) (by exact_mod_cast NeZero.ne p) else 1) *
        (GeneralLinearGroup.map w.subtype ∘ reindexGL q.symm) g) :
    (if T.isEven s then (p : ℂ) else 1) •
      (γ.val.val.map (φ.comp conj))ᵀ.submatrix q.symm q.symm =
      (T.letterMatrix s g⁻¹ * diagonal (fun i : Fin k ↦
        (T.p : embValRing) ^ T.deepIndicator r (i, s)) *
        T.letterMatrix s β⁻¹).map embValRing.subtype := by
  let ψ : E →+* ℂ := if T.isEven s then φ else φ.comp conj
  let F : Matrix n n E →+* Matrix (Fin k) (Fin k) ℂ :=
    (reindexRingEquiv ℂ q).toRingHom.comp ψ.mapMatrix
  let lift : GL (Fin k) w →* GL n E :=
    (GeneralLinearGroup.map w.subtype).comp (reindexGL q.symm).toMonoidHom
  let d : GL n E := diagGL (if q · < r then Units.mk0 (p : E)
    (by exact_mod_cast NeZero.ne p) else 1)
  change γ.val = lift β * d * lift g at hγ
  have liftMap (x : GL (Fin k) w) : F (lift x).val = (x.val.map (T.ι s)).map embValRing.subtype :=
    Matrix.ext fun i j ↦ by simp [F, ψ, lift, hι]
  have diagonalMap (v : n → E) :
      F (diagonal v) = diagonal fun i ↦ ψ (v (q.symm i)) :=
    Matrix.ext fun i j ↦ by simp [F, diagonal_apply]
  rw [Matrix.map_mul, Matrix.map_mul]
  cases parity : T.isEven s
  · have depth : (F d.val)ᵀ =
        (diagonal fun i ↦ (T.p : embValRing) ^ T.deepIndicator r (i, s)).map
          embValRing.subtype := by
      rw [show d.val = diagonal _ from coe_diagGL _, diagonalMap, diagonal_transpose,
        diagonal_map (map_zero _)]
      congr with i
      by_cases h : i < r <;> simp [deepIndicator, parity, e, h, ψ]
    have letter (x : GL (Fin k) w) : (F (lift x).val)ᵀ =
        (T.letterMatrix s x⁻¹).map embValRing.subtype := by
      simp [liftMap, letterMatrix, parity, transpose_map, -map_inv]
    calc
      _ = (F γ.val.val)ᵀ := Matrix.ext fun i j ↦ by simp [F, ψ, parity]
      _ = _ := by
        simp only [hγ, Units.val_mul, map_mul, transpose_mul, depth, letter, Matrix.mul_assoc]
  · have inverse : γ.val⁻¹ = lift g⁻¹ * d⁻¹ * lift β⁻¹ := by
      rw [hγ]
      simp only [_root_.mul_inv_rev, map_inv, mul_assoc]
    have depth : (p : ℂ) • F d⁻¹.val =
        (diagonal fun i ↦ (T.p : embValRing) ^ T.deepIndicator r (i, s)).map
          embValRing.subtype := by
      rw [show d⁻¹.val = diagonal _ by rfl, diagonalMap, ← diagonal_smul,
        diagonal_map (map_zero _)]
      congr with i
      by_cases h : i < r <;>
        simp [deepIndicator, parity, e, h, ψ, apply_ite, NeZero.ne p, ← not_lt]
    have letter (x : GL (Fin k) w) : F (lift x).val =
        (T.letterMatrix s x).map embValRing.subtype := by simp [liftMap, letterMatrix, parity]
    calc
      _ = (p : ℂ) • F γ.val⁻¹.val := by
        have unitary : γ.val⁻¹.val = γ.val.valᴴ := U.inv_val_eq_conjTranspose γ
        simp only [unitary, F, ψ, parity, ite_true]
        rfl
      _ = _ := by
        simp only [inverse, Units.val_mul, map_mul, ← depth, letter, Matrix.mul_smul,
          Matrix.smul_mul]

private lemma parahoric_conj_local_iff {E n : Type} [Field E] [CMType E] [Fintype n]
    {k r p : ℕ} [Fact p.Prime] {l : FinPlace E} (q : n ≃ Fin k)
    (hl : l.valuation E (p : E) = WithZero.exp (-1))
    (β : GL (Fin k) (l.valuation E).valuationSubring) :
    let W := (l.valuation E).valuationSubring
    let ϖ : Eˣ := .mk0 p NeZero.out
    let d := diagGL (fun i : n ↦ if q i < r then ϖ else 1)
    let jw := (GeneralLinearGroup.map W.subtype).comp (reindexGL q.symm).toMonoidHom
    let j := GeneralLinearGroup.map (n := n) (algebraMap E (@LocField E _ _ l))
    j (d⁻¹ * jw β * d) ∈ Kw n l ↔ β ∈ parahoric W (twoBlock k r) := by
  intro W ϖ d jw j
  let P := parahoric W (twoBlock k r)
  change _ ↔ β ∈ P
  have hM {x} : j x ∈ Kw n l ↔ x ∈ intGL _ (l.valuation E).valuationSubring.toSubring := by
    simp [j, mem_intGL, ← v_algebraMap_eq_valuation, -coe_units_inv]
    rfl
  have entries (β : GL (Fin k) W) : β ∈ P ↔
      ∀ i j : Fin k, i < r → r ≤ j → β i j ∈ IsLocalRing.maximalIdeal W := by
    refine forall₂_congr fun i j ↦ ?_
    have blocks : twoBlock k r i < twoBlock k r j ↔ i < r ∧ r ≤ j := by grind [twoBlock]
    change (twoBlock k r i < twoBlock k r j → IsLocalRing.residue W (β i j) = 0) ↔ _
    rw [blocks, and_imp, IsLocalRing.residue_eq_zero_iff]
  have diagonalInv : d⁻¹ = diagGL (fun i : n ↦ if q i < r then ϖ⁻¹ else 1) := by
    dsimp only [d]
    rw [← map_inv]
    congr 1
    funext i
    by_cases hi : q i < r <;> simp [hi]
  have H (β : GL (Fin k) W) : (∀ i j, l.valuation E ((d⁻¹ * jw β * d) i j) ≤ 1) ↔ β ∈ P := by
    rw [entries]
    refine q.forall₂_congr q fun {i j} ↦ ?_
    have entry : l.valuation E ((d⁻¹ * jw β * d) i j) =
        (if q i < r then WithZero.exp 1 else 1) * l.valuation E (β (q i) (q j)) *
          if q j < r then WithZero.exp (-1) else 1 := by
      have left : d⁻¹.val = diagonal (fun t : n ↦ ↑(if q t < r then ϖ⁻¹ else 1)) := by
        rw [diagonalInv, coe_diagGL]
      have right : d.val = diagonal (fun t : n ↦ ↑(if q t < r then ϖ else 1)) := coe_diagGL _
      have middle : (jw β : Matrix n n E) i j = ↑(β (q i) (q j)) := rfl
      change l.valuation E ((d⁻¹.val * (jw β).val * d.val) i j) = _
      rw [left, right, mul_diagonal, diagonal_mul, middle]
      simp [ϖ, hl, apply_ite Units.val, apply_ite (l.valuation E)]
    rw [entry, Valuation.mem_maximalIdeal_iff]
    have integral : l.valuation E (β (q i) (q j)) ≤ 1 := (β (q i) (q j)).property
    split_ifs with hi hj hj
    · simp [mul_right_comm, ← WithZero.exp_add, hj.not_ge, integral]
    · rw [mul_one, ← le_inv_mul_iff₀ WithZero.exp_pos, ← WithZero.exp_neg,
        ← lt_mul_exp_iff_le (by simp)]
      simp [hi, not_lt.1 hj, ← WithZero.exp_add]
    · have small : WithZero.exp (-1 : ℤ) ≤ 1 :=
        WithZero.exp_le_exp.2 (by norm_num)
      simp [hi, mul_le_one integral small]
    · simp [hi, integral]
  have inverse : (d⁻¹ * jw β * d)⁻¹ = d⁻¹ * jw β⁻¹ * d := by simp [mul_assoc]
  rw [hM, mem_intGL, inverse]
  exact and_congr (H β) (H β⁻¹) |>.trans (by simp)

private lemma marked_cosets_cover {E n : Type} [Field E] [CMType E] [Fintype n]
    {k r p : ℕ} [Fact p.Prime] {l : FinPlace E} (hl : star l ≠ l) (hpl : (p : 𝓞 E) ∈ l.asIdeal)
    (ρ : Gf E n) (hρ : ρ.atPlace l ∈ Kw n l) (d : GL n E)
    (jw : GL (Fin k) (l.valuation E).valuationSubring →* GL n E)
    (image : ∀ {x}, GeneralLinearGroup.map (algebraMap E (LocField l)) x ∈ Kw n l ↔
      x ∈ jw.range)
    (dMem : GeneralLinearGroup.map (algebraMap E (LocField l)) d ∈ basicDoubleCoset n l r)
    (hη : ∀ η : U (stdSpace E n).J, ((stdSpace E n).embFin η).atPlace l =
      GeneralLinearGroup.map (algebraMap E (LocField l)) η.val)
    (z : GL n (LocField l)) (hz : (basicDoubleCoset n l r).indicator 1 z ≠ (0 : ℂ)) :
    ∃ β : GL (Fin k) (l.valuation E).valuationSubring,
      ((ρ.atPlace l)⁻¹ * (GeneralLinearGroup.map (algebraMap E (LocField l)) (jw β) *
        GeneralLinearGroup.map (algebraMap E (LocField l)) d) :
          GL n (LocField l) ⧸ Kw n l) = z := by
  let j := GeneralLinearGroup.map (n := n) (algebraMap E (LocField l))
  obtain ⟨k₁, hk₁, k₂, hk₂, hz'⟩ := by
    simpa [basicDoubleCoset_eq dMem, DoubleCoset.mem_doubleCoset] using hz
  obtain ⟨η, atFirst, atSecond⟩ := exists_mul_mem_integralAbove p (ρ * atSplit hl k₁)
    (atSplit hl (j d)⁻¹)
  have source : ρ.atPlace l * k₁ ∈ Kw n l := mul_mem hρ hk₁
  have ηintegral : j η.val ∈ Kw n l := (mul_mem_cancel_right source).1 (by
    simpa only [map_mul, atPlace_atSplit, hη] using atFirst l hpl)
  obtain ⟨β, eq⟩ := image.1 ηintegral
  refine ⟨β⁻¹, QuotientGroup.eq.2 ?_⟩
  have localIntegral : (j d)⁻¹ * j η.val * ρ.atPlace l * k₁ * j d ∈ Kw n l := by
    simpa [hη, mul_assoc] using atSecond l hpl
  have equal : z = k₁ * j d * k₂ := hz'
  change ((ρ.atPlace l)⁻¹ * (j (jw β⁻¹) * j d))⁻¹ * z ∈ Kw n l
  rw [equal]
  simpa [eq, mul_assoc] using mul_mem localIntegral hk₂

/-- Let l lie in a marked set Λ, T be twisting data on the tops inducing l or lBar, and `HeckeSizes`
hold. Then Y = `Data.IsMarked.markOperator` keeps the integral columns 𝒜, and [𝒜 : Y𝒜 + p^s𝒜] ∣ p^c,
c ≤ (z + xs + y)·dim.

A Frobenius-twisted Hecke operator has small elementary divisors. -/
lemma Columns.hasType_markOperator {P p} {D : Data P} [Fact p.Prime] [PadicPlace p] {Λ l N W ℓ x y z
  Q} [NeZero N] (L : D.IsMarked Λ) (a : l ∈ Λ) (hW : W = (l.valuation D.E).valuationSubring)
  (T : TwistingData N W embValRing) (hp : ¬IsUnit (T.p : embValRing)) (e : T.p = p) (t : _ ≃ Subtype
  Q) (hS : ∀ σ, Q σ ↔ σ ∈ D.tops ∧ (inducedPlace σ = l ∨ inducedPlace σ = star l)) (hc : ∀ s x,
  T.ι s x = ite (T.isEven s) (Φ (t s).val) ((Φ (t s)).comp conj) x) (hA : markExponent l = D.a * #{s
  | T.isEven s}) (big : HeckeSizes T.P T.o₀ N D.k D.a (D.ceilLogM p) ℓ x y z) s : HasType ↑T.p
  D.integralColumns s (L.markOperator ⟨l, a⟩) ((z + x * s + y) * Module.finrank ℂ D.Column) := by
  have q : D.X 0 ≃ Fin D.k := equivFinOfCardEq (by simp [↓card_X, n])
  let P := parahoric W (twoBlock D.k (D.ceilLogM p))
  let ϖ : D.Eˣ := .mk0 p NeZero.out
  let d := diagGL (if q · < D.ceilLogM p then ϖ else 1)
  let jw := (GeneralLinearGroup.map W.subtype).comp (reindexGL q.symm).toMonoidHom
  let j v := GeneralLinearGroup.map (n := D.X 0) (algebraMap D.E (@LocField D.E _ _ v))
  have hM {v x} : j v x ∈ Kw .. ↔ x ∈ intGL _ (v.valuation D.E).valuationSubring.toSubring := by
    simp [mem_intGL, ← v_algebraMap_eq_valuation, -coe_units_inv]; rfl
  obtain ⟨rfl, _, ⟨ρ, hρ, hρ'⟩, hl, hv, hpl, hl', ⟨⟩⟩ := hW, T.finite_residueField,
    exists_reps_integralAbove (K := D.columnLevel 0) p, L.star_ne a,
    L.maxCompactAt_le_columnLevel a, L.p_mem a, L.valuation_p a, id big
  have hP {β} : j l (d⁻¹ * jw β * d) ∈ Kw .. ↔ β ∈ P :=
    parahoric_conj_local_iff q hl' β
  choose ψ hψ using fun {τ b} (h : ite (τ ∈ D.tops) D.a 0 = b) ↦ schur_one_row_eq_symPowMatrix (k :=
    D.κ τ) (a := b) q.symm (by simp [↓card_X, n]; omega) (by grind only [card_X, κ, n])
  have hj v γ : ((stdSpace ..).embFin γ).atPlace v =
    j v γ := congr(.map (_root_.GRH.evalAt v) $(stdSpace_embFin γ))
  have hw' {x} : _ ↔ x ∈ jw.range := hM.trans (reindex_equiv (reindexGL _)).2.1
  have hD : j l d ∈ basicDoubleCoset _ l (D.ceilLogM p) := by convert (diagGL_mem_basicDoubleCoset
    (ϖ := ϖ.map _) ((v_algebraMap_eq_valuation _).trans hl') (q.finsetCongr.symm
    (Iio ⟨D.ceilLogM p, by omega⟩))).1 <;> simp [Units.ext_iff, j, d, Fin.lt_def, apply_ite,
      Equiv.finsetCongr]
  obtain ⟨_, r1, hKw⟩ := ofFinite (_ ⧸ P), (hρ' · ·), fun k : D.columnLevel 0 ↦
    mem_Kf_iff.1 (IsLevel.le k.property)
  let δ x β := ((ρ x).atPlace l)⁻¹ * (j l (jw β) * j l d)
  choose o γ u G using fun b : _ × _ ⧸ P ↦
    exists_eq_map_mul_rep_mul _ _ hρ (ρ b.1 * atSplit hl (δ b.1 b.2.out))
  have H b := eq_mul_inv_of_mul_eq (eq_mul_inv_of_mul_eq (G b).symm)
  have localAtMark b : (j l) ((jw b.2.out * d)⁻¹ * γ b) ∈ Kw (D.X 0) l := by
    rw [map_mul, ← hj l (γ b), H b]
    simp only [map_mul, map_inv, atPlace_atSplit, δ]
    convert mul_mem (inv_mem (hKw (u b) l)) (inv_mem (r1 (o b) l hpl)) using 1
    group
  choose g hg using fun b ↦ (@hw' ((jw b.2.out * d)⁻¹ * γ b)).1 (localAtMark b)
  have hγ b := eq_mul_of_inv_mul_eq (hg b).symm
  let ε : D.Column ≃ₗ[ℂ] _ := freeLevelEquiv _ _ 1 D.classAut_columnLevel_eq_bot hρ
  let f := ε.symm.toLinearMap.restrictScalars _ ∘ₗ ((Algebra.linearMap embValRing ℂ).compLeft
      _).compLeft _
  let c := embValRing.subtype
  have hε F y : (f F).val.val _ = c ∘ F y := congrFun (ε.right_inv _) y
  have integralAway b (v : FinPlace D.E) (hpv : (p : 𝓞 D.E) ∈ v.asIdeal)
      (hv₁ : v ≠ l) (hv₂ : star v ≠ l) :
      j v (γ b).val ∈ Kw (D.X 0) v := by
    have supported : (atSplit hl (δ b.1 b.2.out)).atPlace v = 1 :=
      Gf.mem_supportedOn.1 (show atSplit hl (δ b.1 b.2.out) ∈
        supportedOn (D.X 0) {l} from atSplit_mem_supportedOn hl (δ b.1 b.2.out)) v
        (by simpa only [Set.mem_singleton_iff] using hv₁)
        (by simpa only [Set.mem_singleton_iff] using hv₂)
    rw [← hj v (γ b), H b]
    simp only [map_mul, map_inv, supported, mul_one]
    exact mul_mem (mul_mem (r1 _ v hpv) (inv_mem (hKw (u b) v))) (inv_mem (r1 _ v hpv))
  have integralOtherWeight b (τ : Subtype (¬Q ·)) (top : ↑τ ∈ D.tops) :
      (γ b).val ∈
        intGL _ ((placeOfEmb (weightEmbedding ιₚ (τ.val : D.Φ))).valuation
            D.E).valuationSubring.toSubring :=
      by
    let v := placeOfEmb (weightEmbedding ιₚ (τ.val : D.Φ))
    have avoid (h : inducedPlace (↑τ : D.Φ) = l ∨ inducedPlace (↑τ : D.Φ) = star l) : False :=
      τ.property ((hS (↑τ)).2 ⟨top, h⟩)
    have induced : v = star (inducedPlace (↑τ : D.Φ)) := by
      simp [v, placeOfEmb_comp_star, inducedPlace]
    apply hM.1
    refine integralAway b v (natCast_mem_placeOfEmb _) ?_ ?_
    · exact fun h ↦ avoid (.inr (((star_star _).symm.trans (congrArg star (induced.symm.trans h)))))
    · rw [induced, star_star]
      exact fun h ↦ avoid (.inl h)
  choose m hm using fun b (τ : Subtype (¬Q ·)) ↦ (if h : ↑τ ∈ D.tops then
    (integralOtherWeight b τ h).elim (⟨.map
      (.restrict ((Φ τ).comp conj) _ _ fun _ ↦ (isEquiv_placeOfEmb _).le_one_iff_le_one.2) ·, · ▸
      rfl⟩) else ⟨1, Matrix.ext (by simp [by simpa using hψ (ite_eq_right h) 0])⟩ :
    ∃ m : GL _ _, schur (fun () ↦ D.κ τ) (fun _ ↦ (γ b).val.val.map (Φ τ ∘ conj)) =
      schur _ fun _ ↦ m.val.map c)
  convert T.hasType_twisted_hecke hp big f o g⁻¹ ((weylRep _ 0).toHomUnits ∘ m) (.trans
    (.piEquivPiSubtypeProd Q _) (.prodCongr (t.piCongr fun s ↦ (ψ (ite_eq_left ((hS _).1 (t
    s).property).1)).symm.trans (.piUnique _)).symm (.refl _))) ?_ (fun F ↦
    eq_of_eq_on_class_reps hρ ?_) _
  · refine le_antisymm (fun φ H ↦ ⟨fun c ↦ (⟨_, (weylGauge_le_one_iff _ (r1 c)).1
      (by simpa using H.2 _) ·⟩), ε.left_inv φ⟩) fun | _, ⟨F, rfl⟩ => ⟨by simp, fun g ↦ ?_⟩
    choose c γ k _ using exists_eq_map_mul_rep_mul _ _ hρ g
    simp only [mul_one, LinearMap.coe_restrictScalars, Submodule.subtype_apply,
      levelSpace_smoothFormRep_apply (f F).property, MonoidHom.one_apply, one_smul, mem_localLevel,
      Set.mem_ofPred_eq, implies_true, weylGauge_mul, ↓weylGauge_embFin, weylGauge_le_one_iff,
      Function.comp_apply, *]
    exact fun i ↦ (F c i).property
  · simp [finrank_levelSpace_smoothFormRep D.classAut_columnLevel_eq_bot]
  · simp_intro b b' h
    have coset : transposeGL (g b)⁻¹ * (transposeGL (g b')⁻¹)⁻¹ ∈ P :=
      QuotientGroup.eq.1 h.2
    have transpose (u : GL (Fin D.k) _) : invTransposeGL (jw (transposeGL u⁻¹)) = jw u := by
      ext i j
      rfl
    have diagonal : invTransposeGL d = d⁻¹ := Units.ext (diagonal_transpose _)
    have middle : j l (d * jw (g b * (g b')⁻¹) * d⁻¹) ∈ Kw (D.X 0) l := by
      have member := (hP (β := transposeGL (g b)⁻¹ * (transposeGL (g b')⁻¹)⁻¹)).2 coset
      have inverse := (invTransposeGL_mem_intGL _).2 (hM.1 member)
      apply hM.2
      simpa only [map_mul, map_inv, diagonal, inv_inv, transpose] using inverse
    have localImage (β : GL (Fin D.k) _) : j l (jw β) ∈ Kw (D.X 0) l :=
      hw'.2 ⟨β, rfl⟩
    have marked : j l ((γ b * (γ b')⁻¹).val) ∈ Kw (D.X 0) l := by
      have product : (γ b * (γ b')⁻¹).val =
          jw b.2.out * (d * jw (g b * (g b')⁻¹) * d⁻¹) * jw b'.2.out⁻¹ := by
        change (γ b).val * (γ b').val⁻¹ = _
        rw [hγ b, hγ b']
        simp only [map_mul, map_inv, _root_.mul_inv_rev, mul_assoc]
      simpa only [product, map_mul] using
        mul_mem (mul_mem (localImage b.2.out) middle) (localImage b'.2.out⁻¹)
    let product := (ρ b.1)⁻¹ * (stdSpace ..).embFin (γ b * (γ b')⁻¹) * ρ b'.1
    let transition := (u b')⁻¹ * u b
    have integral : (product * transition).atPlace l ∈ Kw (D.X 0) l := by
      change ((ρ b.1)⁻¹ * (stdSpace ..).embFin (γ b * (γ b')⁻¹) * ρ b'.1 *
        transition).atPlace l ∈ _
      simp only [map_mul, map_inv, hj]
      have mark : j l (γ b).val * (j l (γ b').val)⁻¹ ∈ Kw (D.X 0) l := by
        simpa only [Subgroup.coe_mul, InvMemClass.coe_inv, map_mul, map_inv] using marked
      exact mul_mem (mul_mem (mul_mem (inv_mem (r1 b.1 l hpl)) mark) (r1 b'.1 l hpl))
        (hKw transition l)
    have support : product * transition ∈ supportedOn (D.X 0) {l} := by
      apply Gf.mem_supportedOn.2
      intro v hv hv'
      have trivial (b : _ × _ ⧸ P) : (atSplit hl (δ b.1 b.2.out)).atPlace v = 1 :=
        Gf.mem_supportedOn.1 (atSplit_mem_supportedOn hl (δ b.1 b.2.out)) v hv hv'
      dsimp only [product, transition]
      simp only [Subgroup.coe_mul, InvMemClass.coe_inv, map_mul, map_inv, H b, H b',
        trivial, mul_one, h.1]
      group
    have belonging : product ∈ D.columnLevel 0 :=
      (mul_mem_cancel_right transition.property).1
        (hv ⟨(mem_Kf_iff_of_supportedOn support).2 (by simpa using integral), support⟩)
    obtain ⟨sameClass, samePart⟩ :=
      eq_and_eq_one_of_doubleCoset_rep hρ (fun η hη ↦ (map_eq_one_iff _ Fact.out).1 <|
        (D.classAut_columnLevel_eq_bot _).le ⟨⟨η, rfl⟩, hη⟩) (γ b * (γ b')⁻¹) belonging
    have relationship : b.2.out⁻¹ * b'.2.out ∈ P := by
      apply (hP (β := b.2.out⁻¹ * b'.2.out)).1
      refine hw'.2 ⟨g b * (g b')⁻¹, ?_⟩
      simp [hg, mul_inv_eq_one.1 samePart, mul_assoc]
    have sameCoset : b.2 = b'.2 :=
      Quotient.out_equiv_out.1 (QuotientGroup.leftRel_apply.2 relationship)
    exact Prod.ext sameClass sameCoset
  ext x : 1
  have covers := marked_cosets_cover (p := p) (k := D.k) hl hpl (ρ x) (r1 x l hpl)
    d jw hw' hD (hj l)
  change (p : ℂ) ^ markExponent l •
    ((heckeFun ((algFormRep D.κ (D.lastEntry 0)).comp (atSplit hl)) (Kw (D.X 0) l)
      ((basicDoubleCoset (D.X 0) l (D.ceilLogM p)).indicator 1) (f F).val).val (ρ x)) = _
  have invariant : ∀ (g : GL (D.X 0) (LocField l)) (k : Kw (D.X 0) l),
      (basicDoubleCoset (D.X 0) l (D.ceilLogM p)).indicator
          (1 : GL (D.X 0) (LocField l) → ℂ) (g * k) =
        (basicDoubleCoset (D.X 0) l (D.ceilLogM p)).indicator 1 g := by
    rw [basicDoubleCoset_eq hD]
    exact fun g k ↦ ((isBiInvariant_doubleCoset (A := ℂ) (isOpen_Kw ..) (j l d)).2 g k k.property).1
  have support : ∀ b, (basicDoubleCoset (D.X 0) l (D.ceilLogM p)).indicator
      (1 : GL (D.X 0) (LocField l) → ℂ) (δ x (b : _ ⧸ P).out) = 1 := by
    intro b
    apply Set.indicator_of_mem
    simpa only [δ, mul_one, mul_assoc] using mul_mul_mem_basicDoubleCoset hD
      (mul_mem (inv_mem (r1 x l hpl)) (hw'.2 ⟨b.out, rfl⟩)) (one_mem _)
  have enumeration := (heckeFun_eq_sum_pullback (J := P) invariant
    ((mem_sphericalAt_iff hl).1 (levelSpace_anti hv (f F).property)) univ (δ x) covers
    (by simp [δ, ← hP, mul_assoc]) (fun b hb ↦ (hb (Finset.mem_univ b)).elim)).2
  rw [enumeration]
  change _ = (f _).val.val (ρ x)
  rw [hε]
  ext i : 1
  simp only [support, one_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    Function.comp_apply, Submodule.coe_sum, mul_sum, map_sum, map_mul]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  change (p : ℂ) ^ markExponent l *
    (f F).val.val (ρ x * atSplit hl (δ x b.out)) i = _
  have translate : ρ x * atSplit hl (δ x b.out) =
      (stdSpace ..).embFin (γ (x, b)) * ρ (o (x, b)) * u (x, b) := G (x, b)
  rw [translate]
  simp only [levelSpace_smoothFormRep_apply (f F).property, MonoidHom.one_apply, hε,
    stdSpace_weightRep_apply, weylRep, lastEntry, ↓reduceIte, zpow_ofNat, pow_zero,
    prod_const_one, one_smul, map_comp, map_comp_apply, MonoidHom.coe_mk, OneHom.coe_mk,
    val_map_apply, Matrix.map_map, Pi.smul_apply, mulVec, dotProduct, Function.comp_apply,
    smul_eq_mul, one_mul, Pi.zero_apply, Equiv.trans_apply, Equiv.piEquivPiSubtypeProd_apply,
    Equiv.prodCongr_apply, Equiv.coe_piCongr_symm, Equiv.symm_trans, Equiv.symm_symm,
    Equiv.piUnique_symm_apply, Equiv.coe_refl, Prod.map_apply, id_eq,
    MonoidHom.coe_toHomUnits, Pi.inv_apply]
  rw [mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← mul_assoc]
  congr 1
  rw [hA, pow_mul', ← prod_const, prod_filter, ← prod_pow]
  rw [schur_apply_eq_prod (κ := D.κ) .refl,
    schur_apply_eq_prod (κ := fun τ : Subtype (¬Q ·) ↦ D.κ τ) .refl]
  rw [← prod_subtype_mul_prod_subtype Q, ← t.prod_comp, ← mul_rotate',
    diagonal_pow_depth, map_prod]
  simp_rw [letterRep_apply, ← kroneckerPi_mul, ← map_mul, ← prod_mul_distrib, kroneckerPi, of_apply,
    map_prod]
  have matrix s := letterMatrix_of_unitary T e q s (Φ (t s).val) (hc s)
    (γ (x, b)) (g (x, b)) b.out (hγ (x, b))
  refine congr((∏ τ, $((hm ..).trans (schur_map .refl ..)) _ _) * ∏ s, $((hψ ..).trans
    (congrFun₂ ((congrArg _ (matrix s)).trans (symPowMatrix_map c _)) ..)))

end GRH
