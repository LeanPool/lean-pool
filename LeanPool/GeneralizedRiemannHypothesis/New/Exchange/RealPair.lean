/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Luke Sernau, Anthropic contributors
-/
module

public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import LeanPool.GeneralizedRiemannHypothesis.Lib.Weil.MixedModel.RapidSections
public import LeanPool.GeneralizedRiemannHypothesis.New.Exchange.LowRankIdentity

-- Adapted for Lean Pool from lsernau/grh-lean, compact edition (72fead1).

/-! Part of: Exchange theorem for theta integrals of complementary rank (see
New.Exchange.ExchangeTheorem).

This file: Matched real data giving the exchange identity at the top of the tower. -/

@[expose] public section

namespace GRH

open Matrix NumberField MeasureTheory Complex Space Filter ContDiff Norms.Elementwise Finset
  Function Splitting Measure MixedModel GeneralLinearGroup ENNReal IsHermInvolution U MatMul
variable {E n a b m} [Field E] [CMType E] [WeilData E] [Fintype n] [Fintype a] [Fintype b]
  [Fintype m] {s r} {X : Space E m r} {W₁ : Space E n s} (D : X.Splitting W₁ b) [IsBaseAdapted D]

/-- For an adapted splitting D, τ ≥ 0 smooth, compactly supported, not identically zero, and v
rapid (`IsRapidDatum`), there
are κ in ℂ and a rapid Λ with real slices τ(x_∞)κ·v at all x, whose slice at 0 for the
opposite splitting is v. -/
lemma exists_rapid_with_realSlice {t'} (V' : Space E a t') (τ : _ → ℝ) (c :
  ContDiff ℝ ∞ τ) {v} (hv : IsRapidDatum v) (k : HasCompactSupport τ) (h : 0 ≤ τ) y (o : τ y ≠ 0) :
  ∃ κ Λ, IsRapidDatum Λ ∧ realSlice D.symm V' 0 Λ = v ∧ ∀ x,
  (isAdapted_homSource D V').mixedModel.slice x Λ = (τ x • (κ : ℂ)) • realWeil 1 v := by
  have positive : 0 < ∫ x, τ x ∂realMeasure _ :=
    c.continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero k h o
  let model := (isAdapted_homSource D V').mixedModel
  obtain ⟨κ, normalization⟩ : ∃ κ : ℂ,
      (∫ x, model.slice x vacVector 0 ∂realMeasure _) = (∫ x, τ x ∂realMeasure _ : ℝ) * κ :=
    ⟨_, (mul_div_cancel₀ _ (ofReal_ne_zero.2 positive.ne')).symm⟩
  refine ⟨κ, (exists_section _ (c.smul_const _) k.smul_right contDiff_const hv).imp fun Φ ↦
    .imp_right fun l ↦ ⟨eq_of_integrated_zeroTerm_eq (isAdapted_homSource D.symm V') fun f ↦ ?_, l⟩⟩
  let basis : GL (a × b) (𝔸 E) := adaptedHomBasis b V'
  let vac : Measure (a × b → 𝔸 E) := vacuumMeasure
  let _ : MeasurableConstSMul (GL (a × b) (𝔸 E)) (a × b → 𝔸 E) :=
    ContinuousConstSMul.toMeasurableConstSMul
  let ν : Measure (a × b → 𝔸 E) := DomMulAct.mk (star basis) • vac
  have scaled := isAddLeftInvariant_eq_smul volume ν
  let term (x : a × b → 𝔸 E) := (D.homSource V').mixedTerm (basis⁻¹.valᴴ *ᵥ x)
  suffices slices : (∫ x, term x ((X.hom V').integrated Φ f) ∂vacuumMeasure) =
      ∫ x, (W₁.hom V').integrated v (term x ((X.hom V').projReal f)) ∂vacuumMeasure by
    erw [← zeroTerm_integrated, symm_homSource_zeroTerm_eq_integral,
      symm_homSource_zeroTerm_eq_integral, ← (integrated _ v).integral_comp_comm (by fun_prop)]
    rw [scaled]
    simpa [ν, vac, term, integral_domSMul, star, -coe_units_inv] using
      congrArg (volume.addHaarScalarFactor ν • ·) slices
  have term_eq (Φ : PairFock E r t') (x : a × b → 𝔸 E) :
      term x ((X.hom V').integrated Φ f) =
        (W₁.hom V').integrated (model.slice (realCoord x) Φ)
          (term (fun i ↦ (0, (x i).2)) ((X.hom V').projReal f)) :=
    mixedTerm_integrated (isAdapted_homSource D V') x Φ f
  let ψ (x : a × b → 𝔸f E) := (W₁.hom V').integrated v
    (term (fun i ↦ (0, (WeilData.scaleIdele E).val.2 * x i)) ((X.hom V').projReal f))
  let μ := (realMeasure (InfinitePlace E × a × b)).prod (latticeMeasure E (a × b))
  have products : (∫ x, ((τ x.1 : ℂ) * κ) • ψ x.2 ∂μ) =
      ∫ x, model.slice x.1 vacVector 0 • ψ x.2 ∂μ := by
    rw [integral_prod_smul (fun x ↦ (τ x : ℂ) * κ) ψ]
    erw [integral_mul_const, integral_complex_ofReal,
      integral_prod_smul (fun x ↦ model.slice x vacVector 0) ψ, normalization]
  let sumMap := (adelicSum E (1 : a × b → ℤˣ)).equiv
  have coordinates (x : (InfinitePlace E × a × b → ℂ) × (a × b → 𝔸f E)) :
      realCoord (sumMap x) = x.1 := by
    ext ⟨w, i⟩
    simp [sumMap, adelicSum, realCoord.eq_unfold]
  have finiteCoordinates (x : (InfinitePlace E × a × b → ℂ) × (a × b → 𝔸f E)) :
      (fun i ↦ ((0 : InfinitePlace E → ℂ), (sumMap x i).2)) =
        fun i ↦ (0, (WeilData.scaleIdele E).val.2 * x.2 i) := by
    rfl
  have left (x : (InfinitePlace E × a × b → ℂ) × (a × b → 𝔸f E)) :
      term (sumMap x) ((X.hom V').integrated Φ f) = ((τ x.1 : ℂ) * κ) • ψ x.2 := by
    erw [term_eq, coordinates, finiteCoordinates]
    simp [ψ, model, l, Complex.real_smul]
  have right (x : (InfinitePlace E × a × b → ℂ) × (a × b → 𝔸f E)) :
      (W₁.hom V').integrated v (term (sumMap x) ((X.hom V').projReal f)) =
        model.slice x.1 vacVector 0 • ψ x.2 := by
    erw [term_eq, coordinates, finiteCoordinates]
    simp [ψ]
  erw [(adelicSum E 1).integral_eq_integral_prod, (adelicSum E 1).integral_eq_integral_prod]
  exact (integral_congr_ae (Filter.Eventually.of_forall left)).trans
    (products.trans (integral_congr_ae (Filter.Eventually.of_forall right)).symm)

/-- Witt's theorem, smooth local form: for `J` Hermitian and a frame `x` with invertible Gram
matrix, elements `k y` of `U J`, smooth in `y`, carry the span of `x` to that of `y` near
`x`. -/
lemma exists_contDiff_witt {J : Matrix m m ℂ} (hJ : Jᴴ = J) {x : Matrix m b ℂ}
    (d : (xᴴ * J * x).det ≠ 0) : ∃ k : _ → U J, ContDiff ℝ ∞ (fun y ↦ (k y).val.val) ∧
      ∀ᶠ y in nhds x, ∃ c : Matrix b b ℂ, (k y).val.val * x * c = y := by
  let w := (xᴴ * J * x)⁻¹ * xᴴ
  let L a := (a * x * w - x * w * aᴴ) * J
  let p y := 1 - (x - y) * w * J
  obtain ⟨derivative, i⟩ := (by fun_prop : ContDiff ℝ 1 L).differentiable_one 1
  have zeroAtOne : L 1 = 0 := by simp [L]
  have expDerivative : HasFDerivAt (fun a ↦ NormedSpace.exp (L a)) derivative 1 := by
    have atZero : HasFDerivAt NormedSpace.exp (ContinuousLinearMap.id ℝ (Matrix m m ℂ)) (L 1) := by
      rw [zeroAtOne]
      open Norms.L2Operator in exact hasFDerivAt_exp_zero (𝕂 := ℝ) (𝔸 := Matrix m m ℂ)
    exact (atZero.comp 1 i).congr_fderiv (ContinuousLinearMap.id_comp derivative)
  open Norms.L2Operator in have hT := expDerivative.fun_mul' ((hasFDerivAt_id 1).fun_sub i)
  have ⟨A, smoothA, e⟩ := exists_contDiff_eventuallyEq (.to_localInverse (f' := 1) (by fun_prop)
    (hT.congr_fderiv (by
      simp only [id_eq, zeroAtOne, sub_zero, NormedSpace.exp_zero,
        one_smul, MulOpposite.op_one, ContinuousLinearEquiv.toContinuousLinearMap_one]
      erw [one_smul]
      exact sub_add_cancel (ContinuousLinearMap.id ℝ (Matrix m m ℂ)) derivative)) (by simp))
  refine ⟨(expU ⟨L <| A <| p ·, by simp [unitaryLie, L, w, *, conjTranspose_nonsing_inv]⟩),
    ?_, .mono ((by fun_prop : Continuous p).tendsto' _ _ (by simp [L, p]) ((e.fun_comp _).trans
    (HasStrictFDerivAt.eventually_right_inverse _))) fun y e ↦ ⟨_, by
    simpa +zetaDelta [xᴴ.mul_assoc J x ▸ d] using congr($e * x)⟩⟩
  change ContDiff ℝ ∞ (fun y ↦ NormedSpace.exp (L (A (p y))))
  exact contDiff_matrix_exp.comp ((by fun_prop : ContDiff ℝ ∞ L).comp
    (smoothA.comp (by fun_prop)))

private lemma smoothly_extend_matrix_inverse {A : Matrix b b ℂ} (hd : A.det ≠ 0) :
    ∃ f : Matrix b b ℂ → Matrix b b ℂ,
      ContDiff ℝ ∞ f ∧ f =ᶠ[nhds A] fun B ↦ B⁻¹ := by
  have determinant : ContDiffAt ℝ ω (fun B : Matrix b b ℂ ↦ B.det) A := by
    simp only [det_apply]
    fun_prop
  have adjugate : ContDiffAt ℝ ω (fun B : Matrix b b ℂ ↦ B.adjugate) A := by
    refine contDiffAt_pi.2 fun i : b ↦ contDiffAt_pi.2 fun j : b ↦ ?_
    simp only [adjugate_apply, det_apply, updateRow_apply, prod_ite]
    fun_prop
  simp only [Matrix.inv_def, Ring.inverse_eq_inv']
  exact exists_contDiff_eventuallyEq ((determinant.inv hd).smul adjugate)

/-- For adapted splittings of X over W₁ (even rank) and of W₁ along a line, and rapid v, v₁,
some x, x' satisfy `StdExchange` for (X, V' ⊕ W₁, V') with factor `equalRankThetaRatio` of v₁,
and x' has slice v at 0 for the opposite splitting. -/
lemma exists_stdExchange_top {t t'} {W : Space E a t} (D₁ :
  W₁.Splitting W Unit) [IsBaseAdapted D₁] (V' : Space E b t') σ' (hn : 2 ∣ Fintype.card n) μ {v v₁ :
  PairFock ..} (hv : IsRapidDatum v) (r₁ : IsRapidDatum v₁) : ∃ x x', realSlice D.symm V' 0 x' = v ∧
  StdExchange X (V'.sum W₁) V' μ σ' x x' (equalRankThetaRatio W₁ · v₁) := by
  obtain ⟨⟨j, hj⟩, d⟩ := id hn, IsHermInvolution.det_ne_zero (signMatrix t')
  let M := Int.toNat ∘ μ
  let J := signMatrix (t' ⊕ᵥ s); let x₀ := @fromRows ℂ b n b 1 0
  have g₁ : x₀ᴴ * J * x₀ = signMatrix t' := by simp [x₀, J, ← signMatrix_sum]
  obtain ⟨⟨γ, _, eg⟩, k, _, N⟩ :=
    smoothly_extend_matrix_inverse d, exists_contDiff_witt isHermitian (g₁ ▸ d)
  set S := (k · |>.val.val) with ← hk
  obtain ⟨σ, sσ, kσ, _, rσ, _⟩ := exists_contDiff_tsupport_subset (nhds_pi.le (eventually_pi fun _ :
    InfinitePlace E ↦ N.and ((by fun_prop : ContinuousAt (_ * _ * ·) _) (g₁ ▸ eg.and
    (ContinuousAt.eventually_ne (by fun_prop) d)))))
  let cuL {a} [Fintype a] : _ ≃L[ℝ] InfinitePlace E → Matrix a b ℂ :=
    (LinearEquiv.curry .. ≪≫ₗ .piCongrRight fun v ↦ .curry ..).toContinuousLinearEquiv
  let z (x : type_of% x₀) := x * (γ (xᴴ * J * x) * (xᴴ * J * x₀))
  let w (y x : InfinitePlace E → type_of% x₀) v := (k (y v))⁻¹.val.val * x v
  have P x (h : σ (z ∘ x) ≠ 0) v : ∃ c, S ((z ∘ x) v) * x₀ * c = x v ∧ cᴴ * signMatrix t' * c =
    (x v)ᴴ * J * x v := have ⟨⟨_, e⟩, _⟩ := sσ (subset_closure h) v
    (Matrix.mul_assoc ..).symm.trans (congr($e * _).trans (mul_nonsing_inv_cancel_right _ _ (by
    simp_all [z, gram_mul (x v), -conjTranspose_mul]))) ▸ ⟨_, rfl, by rw [gram_mul _ J,
      U.gram_invariant, g₁]⟩
  have ⟨κ, Λ', r, e', l'⟩ := exists_rapid_with_realSlice D V' ((fun x ↦ σ (x₀ * x ·) * ‖∏ w,
    (x w).det ^ (j + M w)‖ ^ 2) ∘ cuL) (.mul (by fun_prop) (.norm_sq ℂ
    (by simp only [det_apply]; fun_prop))) hv ((kσ.image_auto
    (cuL.symm ∘ (x₀ᴴ * · ·))).closure_of_subset fun x h ↦ ⟨_, subset_closure (left_ne_zero_of_mul
    h), by simp [x₀]⟩) (fun _ ↦ mul_nonneg (rσ ⟨_, rfl⟩).1 (sq_nonneg _)) (cuL.symm 1) (by simp [*])
  let τ y x := ((σ y * σ (w y x)) • ((∏ v, (w y x v).toRows₁ᴴ.det ^ (M v * 2)) * κ)) • realPairWeil
    (j - M ·) 0 (1, k ∘ y) (realBoxProd (realSigns_comp_split homSigns_sum_target) v v₁)
  have ⟨Φ, R, l⟩ : ∃ Φ, IsRapidDatum Φ ∧ ∀ x,
    (isAdapted_homSource D (V'.sum W₁)).mixedModel.slice (cuL.symm x) Φ = τ (z ∘ x) x := by
    let coefficient (x : InfinitePlace E × (b ⊕ n) × b → ℂ) : ℂ :=
      (σ (z ∘ cuL x) * σ (w (z ∘ cuL x) (cuL x))) •
        ((∏ i, star (w (z ∘ cuL x) (cuL x) i).toRows₁.det ^ (M i * 2)) * κ *
          ((∏ i, (k (z (cuL x i))).val.val.det ^ j) *
            ∏ i, star (k (z (cuL x i))).val.val.det ^ M i))
    suffices sectionExists : ∃ Φ, IsRapidDatum Φ ∧
        ∀ (x : InfinitePlace E × (b ⊕ n) × b → ℂ),
          (isAdapted_homSource D (V'.sum W₁)).mixedModel.slice x Φ =
            coefficient x • realWeil (pairHomInf (1, k ∘ z ∘ cuL x))
              (realBoxProd (realSigns_comp_split homSigns_sum_target) v v₁) by
      simpa [coefficient, τ, realPairWeil, ← smul_assoc, -real_smul, zpow_sub₀, division_def,
        inv_eq_conj, reindex_equiv cuL] using sectionExists
    have smoothCurry : ContDiff ℝ ∞ fun x : InfinitePlace E × (b ⊕ n) × b → ℂ ↦ cuL x :=
      (cuL (a := b ⊕ n)).contDiff
    exact exists_section _ (by
      simp only [w, ↓U.coe_inv IsHermInvolution.mul_self, congrFun hk, det_apply,
        Function.comp_apply, Matrix.toRows₁_apply, RCLike.star_def]
      fun_prop) (((kσ.prod kσ).image_auto (cuL.symm ∘ fun (p, q) v ↦
      S (p v) * q v)).closure_of_subset
      fun x h ↦ ⟨(z ∘ cuL x, _), closure_prod_eq.le (subset_closure (mul_ne_zero_iff.1
      (left_ne_zero_of_smul h))), by simp [S]⟩) (contDiff_pi' fun _ ↦ contDiff_pi' (by
      simp_intro _ [pairHomInf, blockDiagonal_apply, pairHom, congrFun hk]; split_ifs <;> fun_prop))
      fun N ↦ mul_ne_top (mul_ne_top (isRapidDatum_vacVector N) (r₁ N)) (hv N) ∘ eq_top_mono (by
      (repeat refine (weightedNorm_integral_le _).trans (lintegral_weightedNorm_smul_le fun _ ↦
        (weightedNorm_realHeisOp_le ..).trans ?_); rw
        [mul_comm]; gcongr) <;> simp [realCoordSum, eNorm, pi_nnNorm_le_iff, nnNorm_le_pi_nnNorm])
  refine ⟨_, _, e', stdExchange_of_periods _ D D₁ _ _ hn (fun h ↦ (rσ ⟨z ∘
    (fun y ↦ (h⁻¹ y).val.val * x₀), rfl⟩).1)
    ((Continuous.tendsto (by fun_prop) 1).eventually_ne (by simp_all [comp_def, z, eg.eq_of_nhds]))
    R r (fun 𝔠 h ↦ ?_) (.inl fun x e w ↦ (P (atRealPlace x) (e <|
    (l (atRealPlace x)).trans <| by simp [τ, ·]) w).imp (by simp [↓← gram_map_real, J]))⟩
  lift μ to type_of% M using (𝔠.weight_pos · |>.le)
  generalize hy : z ∘ _ = y
  choose! c ec hc using hy ▸ P _
  choose! u hu using (exists_U_coe_eq <| hc · · |>.trans (g₁ ▸ U.gram_invariant ..))
  choose! q hq using fun o v ↦ (mem_range_sum (signMatrix_sum ..) (g := h v * k (y v) * U.sum
    (signMatrix_sum ..) (u v, 1)).2 isUnit).2 (by simpa [hu o, x₀, U.sum,
             ← fromCols_fromRows_eq_fromBlocks] using congr((h v).val.val * $(ec o v)))
  use ((u, 1), q⁻¹, 1)
  intro B determinant determinantEq β f matrix g y'
  let x v := (h⁻¹ v).val.val * x₀ * (u⁻¹ v).val.val * (B.map (delta% evalInf v)).val
  erw [l (atRealPlace _), l' (cuL.symm (atRealPlace _)), MonoidHom.prod_apply, show atRealPlace _ =
    x by
      funext v
      let realEval := evalInf (E := E) v
      have evalMat (a : G E (t' ⊕ᵥ s)) : a.mat.map realEval = (a.1 v).val.val := by
        ext row col
        exact a.mat_fst row col v
      change Matrix.map ((_ : Matrix (b ⊕ n) (b ⊕ n) (𝔸 E)) *
        fromRows B.val (0 : Matrix n b (𝔸 E))) realEval = x v
      rw [Matrix.map_mul, evalMat, fromRows_map]
      simp [x, x₀, realEval, U.sum, blockGL, fromBlocks_mul_fromRows, Matrix.mul_assoc]
      rfl, show τ _ x = τ y x by
    by_cases! i : ∀ y, σ (w y x) = 0
    · simp [τ, i]
    · congr 1
      simp_rw [← hy, comp_def, z,
        (by simpa only [w, U.gram_invariant] using sσ (subset_closure i.choose_spec) ·
        |>.2.1), x, gram_mul (_ * _), U.gram_invariant (J := J), g₁, eg.eq_of_nhds]
      simp [-val_map_apply]]
  by_cases o : σ y = 0
  · simp [τ, o]
  · simp +zetaDelta [𝔠.hasWeight.baseChange_apply_inf, ideleAbs_eq_prod_of_v_eq_one, ← conj_mul',
      ← hu o, rep_apply_apply, ← norm_prod, thetaIntegral,
      ← map_mul, pow_mul, hj, pow_add, ← thetaLarge_eq_apply_one_of_even_rank D₁ 𝔠 hn r₁ ‹_›,
      congrFun ‹_ = _›, prod_pow, comp_def, -norm_pow, _root_.zpow_mul,
      div_pow, ↓← ec o, mul_pow, pow_right_comm _ 2, Pi.mul_def, mul_assoc, ← map_inv,
      ← mul_inv_eq_of_eq_mul (hq o _), ← Pi.one_def]
    field_simp [prod_eq_zero_iff]
    have splitProduct (l : G E s) :=
      thetaOnRealData_boxProd_eq_mul V' (rankTwist 𝔠.ν⁻¹ n) β f
        (namedVector W₁ W₁ (stdColDatum 𝔠.χ 1) 𝔠.readsAt) matrix g y' v v₁ l
    have splitIntegral := integral_congr_ae (μ := W₁.quotMeasure)
      (Filter.Eventually.of_forall splitProduct)
    erw [splitIntegral, integral_const_mul]
    ring

end GRH
