/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Luke Sernau, Anthropic contributors
-/
module

public import LeanPool.GeneralizedRiemannHypothesis.New.Curve.TightFrameExists

-- Adapted for Lean Pool from lsernau/grh-lean, compact edition (72fead1).

/-! Tight frames and an integral standard theta function. The lattice of the standard theta function
has tight frames (substitutes for an orthonormal basis) of every large length, Fourier inversion
relates the function to products of theta functions of the CM curve, the scaled function has
integral torsion values with bounded conjugates, and jet bounds pass to its translates. Eutactic
stars, the isogeny formula for theta functions and integrality via torsion values are known. Related
work: Conway–Sloane, Low-dimensional lattices V, 1989; Finis, Divisibility of anticyclotomic
L-functions and theta functions with CM (Lemma 3.1), 2006; Mumford, On the equations defining
abelian varieties I, 1966.

Set-up for this proof: dictionaries between two encodings of the same objects.

This file: The jet series of a Weil vector is the Taylor series of its theta function. Curve theta
products along tight frames: translates, jets, integral values, relation to the vacuum. -/

@[expose] public section

namespace GRH

open Finset CMLattice Complex ComplexConjugate Fintype MeasureTheory MvPowerSeries NormedSpace
  NumberField Space WeilData

/-- For V with all signs 1 and f in the finite part, the Taylor series at 0 of u ↦ Θ_f(u·a·v) is
obtained from T_a f by substituting v_i·u for each variable z_i. -/
lemma Space.taylor_line_eq_subst_jetSeries {E n} [Field E] [CMType E] [WeilData E] [Fintype n] {V :
  Space E n 1} {f} (hf : f ∈ V.finitePart) a v : taylorAtZero (entireTheta f <| a • · • v) =
  (V.jetSeries a f).subst (linearSeries fun _ ↦ v ·) := by
  ext k
  let L := a • ∑ p, innerSLFlip ℂ (v p) ∘SL .proj p
  rcases (hasFPowerSeriesAt_iff (p := .ofScalars ℂ _) (z₀ := 0).2
    (.of_forall fun t ↦ by simpa [mul_pow, mul_assoc, div_eq_inv_mul, mul_left_comm] using
    hasSum_integral_of_dominated_convergence (μ := realMeasure _) _ (by fun_prop [realVac]) (fun _ ↦
    .of_forall (by
      simp only [Complex.norm_mul, Complex.norm_div, norm_pow, RCLike.norm_natCast]
      grw [L.le_opNorm ·, norm_apply_le])) (by simp [Summable.mul_right,
    expSeries_div_summable]) (by simpa [tsum_mul_right, exp_eq_tsum_div, Real.exp_eq_exp_ℝ,
    mul_assoc] using (integrable_exp_mul_realVac (_ * _)).mul_const _) (.of_forall fun w ↦
    .mul_right
    (realVac w * f (realVec w)) (expSeries_div_hasSum_exp (t * L w))))).choose_spec.factorial_smul 1
    k, (jet_subst_linearSeries (.replicateCol _ v) (.X () ^ k) (V.jetSeries a f)).symm
  simp_all [entireTheta_eq_integral, L, mul_sum, linSubst, MvPolynomial.X_pow_eq_monomial, ↓map_pow,
    mul_assoc, ↓theta_integrated,
    holCoord_eq, iteratedDeriv, mul_left_comm, exp_eq_exp_ℂ, linearSeries]

variable {P s} {E : Type} {n} [Fintype n] {ε} (V : Space (Parameters.E P s) n ε) [i : V.IsStd]

lemma Space.eq_zero_of_jetSeries_eq_zero [Field E] [CMType E] [WeilData E] {V : Space E n 1} {f}
  (hf : f ∈ V.finitePart) {a} (ha : a ≠ 0) (h : V.jetSeries a f = 0) : f = 0 := eq_zero_of_realVec
  fun y ↦ by simpa [entireTheta, realVac, *] using congr($(eq_of_taylorAtZero_eq (g := 0) (by
  fun_prop (disch := aesop)) (by simp) ((taylor_line_eq_subst_jetSeries hf a y).trans
  (h ▸ (subst_coe 0).trans (by aesop)))) a⁻¹)

/-- Let all signs be +, f ∈ 𝒲_f, G_i entire, and Θ_f(cz) = ∏G_i(μ_{c,i}·z) for all c, z. Then
θ(f) = ∏G_i(0), and for every c the series T_c f is the product of the Taylor series of the
G_i at the linear forms μ_{c,i}·z. -/
lemma Space.jetSeries_eq_prod [Field E] [CMType E] [WeilData E] {V : Space E n 1} {f} (hf :
  f ∈ V.finitePart) {I} [Fintype I] {G : I → _} {μ : ℂ → I → _} (hG : ∀ i, Differentiable ℂ (G i))
  (h : ∀ c z, entireTheta f (c • z) = ∏ i, G i (μ c i ⬝ᵥ z)) : V.θ f = ∏ i, G i 0 ∧ ∀ c,
  V.jetSeries c f = ∏ i, (taylorAtZero (G i)).subst (linearSeries (μ c i)) :=
  ⟨by simpa [entireTheta, realVac] using h 0 0, fun c ↦ by
  ext α
  have H {v S} (f := fun _ ↦ ()) : (truncFinset ℂ _ S).eval v = (rename f (rescale v S)).coeff
    (α.mapDomain f)
  · simp [truncFinset, coeff_rename, MvPolynomial.eval_monomial]
    ac_rfl
  rw [← coeff_truncFinset_of_mem, MvPolynomial.funext fun v ↦ (H.trans ?_).trans H.symm,
    coeff_truncFinset_of_mem] <;> simp
  have := (taylor_line_eq_subst_jetSeries hf c v).symm
  simp_all [← coe_substAlgHom, PowerSeries.subst, substAlgHom_comp_substAlgHom_apply, mul_comm _
    (_ ⬝ᵥ v), linearSeries, -substAlgHom_apply, substAlgHom_X, rename_eq_subst, rescale_eq_subst]
  congr; induction @univ I _ using cons_induction <;> simp (disch := fun_prop) [*, ↓prod_cons,
    smul_smul, ← sum_smul, PowerSeries.rescale_eq_subst]
  tauto⟩

attribute [local simp] Parameters.areaScale WeilData.j dotProduct funext_iff mul_assoc
  thetaShift_prod

lemma Parameters.latticeModule_cmCurve : P.cmCurve.latticeModule =
  QuadField.scaledIdeal _ (P.Ω₀, 1) := by grind [Ω₀, cmCurve]

/-- The period Ω₀ lies in the lattice of the CM datum 𝓔 (`Parameters.cmCurve`). -/
lemma Parameters.omega₀_mem_cmCurve_lattice : ↑P.Ω₀ ∈ P.cmCurve.Λ :=
  (latticeModule_cmCurve ▸ QuadField.mem_scaledIdeal).2 (by simp)

@[simp] lemma Parameters.norm_map_psi₀ {F R} [NormedField R] [FunLike F ℂ R] [MonoidHomClass F ℂ R]
  (ι : F) z : ‖ι (stdLattice.psi₀ (P.E s) z)‖ = 1 :=
  ((ι : _ →* R).isOfFinOrder (isOfFinOrder_ψf _)).norm_eq_one

private lemma normalizedShift_monomialProduct {I : Type*} [Fintype I] {m : I → ℕ}
    (C : CMLattice P.d) {a : I → ℕ × ℕ × ℕ} (degrees : ∀ i, CMLattice.monomialDeg (a i) = m i)
    {W : Type} [FinComplexSpace W] (A : I → W →L[ℂ] ℂ) {u : W}
    (periods : ∀ i, A i u ∈ C.Λ) :
    normalizedShift (∑ i, pullForm (A i) (m i • C.hermitianForm)) (conj (quadGen P.d) • 1) u
      (∏ i, C.monomialSection (a i) ∘ A i) = ∏ i, C.monomialSection (a i) ∘ A i := by
  let B : RealComplexForm W := ∑ i, pullForm (A i) (m i • C.hermitianForm)
  let multiplier := canonicalMultiplier B (conj (quadGen P.d) • 1) u
  have factorization : ∏ i, (C.multiplier (A i u)) ^ m i = multiplier := by
    simp [multiplier, B, periods, multiplier_eq_canonicalMultiplier, canonicalMultiplier,
      riemannForm_pullForm, ← Complex.exp_nsmul, ← Complex.exp_sum, mul_sum, mul_left_comm]
  have translation : B.thetaShift u (∏ i, C.monomialSection (a i) ∘ A i) =
      multiplier • ∏ i, C.monomialSection (a i) ∘ A i := by
    have monomialPeriod i := degrees i ▸ thetaShift_of_mem
      (monomialSection_mem (C := C) (a i)) (periods i)
    refine (thetaShift_prod (A := A) (B := fun i ↦ m i • C.hermitianForm)
      (f := fun i ↦ C.monomialSection (a i)) u).trans ?_
    ext z
    simp [monomialPeriod, ← factorization, prod_mul_distrib]
  change multiplier⁻¹ • B.thetaShift u _ = _
  have nonzero : multiplier ≠ 0 := by simp [multiplier, canonicalMultiplier]
  rw [translation, inv_smul_smul₀ nonzero]

private lemma tightFrame_pullForm {M N : ℕ} {I : Type} [Fintype I]
    {w : I → P.E s} {m : I → ℕ} (hw : IsTightFrame w m M) (δ : 𝓞 P.K)
    (hN : δ * conj (δ : ℂ) = N) (C : CMLattice P.d) (b : ℂ)
    (hA : C.area = ‖b * conj (δ : ℂ)‖ ^ 2 / N * M * √P.d / 2)
    (u v : InfinitePlace (P.E s) × n → ℂ) :
    (∑ i : I × n, (m i.1 • C.hermitianForm).pullForm
      (∑ τ, (b / P.areaScale * conj (Φ τ (w i.1))) • .proj (τ, i.2))) u v =
      star u ⬝ᵥ v := by
  have nonzero := by simpa [hA] using (area_pos C.periodPair).ne'
  convert congr(∑ k, ∑ σ, ∑ τ, conj (u (τ, k)) * v (σ, k) / M * $(hw.2 τ σ)) <;>
    first
    | solve | simp [*, mul_pow, ← mul_conj', mul_sum, sum_prod_type_right, @sum_comm I]
    | simp only [Parameters.areaScale, Real.sqrt_nonneg, Real.sqrt_div', Nat.ofNat_nonneg,
        Real.sqrt_mul, ofReal_div, ofReal_mul, Units.val_mk0, sum_apply, pullForm_apply_apply,
        _root_.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, mul_assoc, map_sum,
        nsmul_eq_mul, mul_apply_eq_comp, hermitianForm_apply, map_mul, map_div₀, conj_ofReal,
        RingHomCompTriple.comp_apply, natCast_apply_eq_smul, mul_pow, mul_sum,
        sum_prod_type_right, @sum_comm I, hA, norm_mul, norm_conj]
  congr! 4
  simp only [ofReal_pow, ofReal_natCast, ofReal_ofNat, field, *]
  have rootD : (↑√√(P.d : ℝ) : ℂ) ^ 2 = ↑√(P.d : ℝ) := by
    rw [← ofReal_pow, Real.sq_sqrt (Real.sqrt_nonneg _)]
  have rootTwo : (↑√(2 : ℝ) : ℂ) ^ 2 = 2 := by
    rw [← ofReal_pow, Real.sq_sqrt (by positivity), ofReal_ofNat]
  have rootPi : (↑√Real.pi : ℂ) ^ 2 = ↑Real.pi := by
    rw [← ofReal_pow, Real.sq_sqrt Real.pi_nonneg]
  have normδ : (‖(δ : ℂ)‖ : ℂ) ^ 2 = N := (mul_conj' (δ : ℂ)).symm.trans hN
  rw [rootD, rootTwo, rootPi, ← mul_conj' b, normδ]
  obtain ⟨⟨⟨hb, _⟩, hN0⟩, hM0, hd⟩ := nonzero
  have rootDnonzero : (↑√(P.d : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_ne_zero'.mpr (Nat.cast_pos.2 (Nat.pos_of_ne_zero hd)))
  field_simp [hb, hN0, hM0, rootDnonzero, Real.pi_ne_zero]

/-- For V standard, (w, m) a tight frame of length M, δδBar = N ≠ 0, a ∈ Λ, area(C) =
|a|²M√d/(2N): a product of degree-m_i monomials at (a/δBar)w_i†z_k comes from some F ∈ 𝒲_f,
compatibly with rational translations (theta values, Taylor series), integral-valued, with data
`Space.VacuumExpansion`.

Tight frames and an integral standard theta function. -/
lemma Parameters.exists_finitePart_of_isTightFrame {M N : ℕ} {I} [Fintype I] {w m} (δ : 𝓞 P.K) (h0 :
  N ≠ 0) (hN : δ * conj (δ : ℂ) = N) (hw : IsTightFrame w m M) (x : I × n → _) (hx : ∀ i,
  CMLattice.monomialDeg (x i) = m i.1) ⦃C : CMLattice P.d⦄ ⦃a⦄
  (ha : a ∈ C.Λ) (hA : C.area = ‖a‖ ^ 2 / N * M * √P.d / 2) : ∃ F ∈ V.finitePart,
  (∀ γ, let G i := C.twistedTranslate (m i.1) (a / conj ↑δ * -∑ τ,
    Φ τ (γ i.2) * conj (Φ τ (w i.1))) (C.monomialSection (x i))
  V.θ (V.ϱ (finVec (finiteImage γ)) F) = ∏ i, G i 0 ∧ ∀ c, V.jetSeries c (V.ϱ (finVec (finiteImage
    γ)) F) = ∏ i, (taylorAtZero (G i)).subst (linearSeries fun y ↦ if y.2 = i.2 then a / conj ↑δ /
    P.areaScale * c * conj (Φ y.1 (w i.1)) else 0)) ∧ (∀ p [Fact p.Prime] [PadicPlace p] x, ‖ιₚ
  (F (finVec x))‖ ≤ 1) ∧ Nonempty (V.VacuumExpansion.{0} (algebraMap P.K _ δ) N F) := by
  generalize e : a / _ = b
  obtain ⟨⟨⟩, ⟨⟩⟩ := (div_eq_iff (by grind [Nat.cast_ne_zero])).1 e, i.signs_eq_one
  have hl (i : I) {y : P.E s} (hy : (finiteImage id) y ∈ Ô (P.E s)) :
      (b * conj (δ : ℂ)) * (∑ τ, Φ τ y * conj (Φ τ (w i))) ∈ C.Λ :=
    mul_comm _ (b * _) ▸ C.mul_mem_of_quadInt (herm_mem_quadInt y hy (hw.1 i)) ha
  let A (i : I × n) : (InfinitePlace (P.E s) × n → ℂ) →L[ℂ] ℂ :=
    ∑ τ, (b / P.areaScale * conj (Φ τ (w i.1))) • .proj (τ, i.2)
  have B u v : (∑ i, (m i.1 • C.hermitianForm).pullForm (A i)) u v = star u ⬝ᵥ v :=
    tightFrame_pullForm hw δ hN C b hA u v
  have R γ i : A i (realImage γ) = b * ∑ τ, Φ τ (γ i.2) * conj (Φ τ (w i.1)) := by
    simp [A, mul_sum, realImage, realCoord, val_scaleIdele_fst, Real.sqrt_div_self]
    have := NeZero.ne P.d; congr; simp [field, *]
  let d : P.E s := algebraMap P.K _ (δ : P.K)
  have Nnorm : d * star d = N := (Φ 1).injective (by
    simpa [d, ← map_star_CM, ← map_star_complex] using hN)
  have hIntegral : (d : 𝔸f (P.E s)) ∈ Ô (P.E s) := coe_mem_Ô (algebraMap _ _ δ)
  have periods (γ : n → P.E s) (hγ : finiteImage γ ∈ stdLattice (P.E s) n) (i : I × n) :
      A i (-realImage (star d • γ)) ∈ C.Λ := by
    rw [map_neg]
    apply neg_mem
    rw [R]
    have scaled (τ : InfinitePlace (P.E s)) :
        Φ τ ((star d • γ) i.2) = conj (δ : ℂ) * Φ τ (γ i.2) := by
      rw [Pi.smul_apply, smul_eq_mul, map_mul]
      congr 1
      simp [d, ← map_star_CM]
    simp only [scaled, mul_assoc, ← mul_sum]
    simpa only [mul_assoc] using hl i.1 (by
      simpa only [finiteImage, LinearMap.compLeft_apply, Function.comp_apply, id_eq] using hγ i.2)
  let S : (InfinitePlace (P.E s) × n → ℂ) → ℂ := ∏ i, C.monomialSection (x i) ∘ A i
  have differentiableS : Differentiable ℂ S := by
    rw [show S = fun z ↦ ∏ i, C.monomialSection (x i) (A i z) from funext (by simp [S])]
    fun_prop
  obtain ⟨F, hF, thetaF, expansion⟩ := V.exists_entireTheta_eq
    (b := conj (quadGen P.d) • 1) (S := S)
    (by simp [traceOne, quadGen, map_ofNat]) B hIntegral h0 Nnorm differentiableS
    (fun γ hγ ↦ normalizedShift_monomialProduct C hx A (periods γ hγ))
  let G (γ : n → P.E s) (i : I × n) := C.twistedTranslate (m i.1)
    (b * -∑ τ, Φ τ (γ i.2) * conj (Φ τ (w i.1))) (C.monomialSection (x i))
  let μ (c : ℂ) (i : I × n) (y : InfinitePlace (P.E s) × n) :=
    if y.2 = i.2 then b / P.areaScale * c * conj (Φ y.1 (w i.1)) else 0
  have product (γ : n → P.E s) (c : ℂ) (z : InfinitePlace (P.E s) × n → ℂ) :
      entireTheta (V.ϱ (finVec (finiteImage γ)) F) (c • z) = ∏ i, G γ i (μ c i ⬝ᵥ z) := by
    rw [entireTheta_translate_finiteImage γ V B, thetaF]
    dsimp only [S]
    rw [thetaShift_prod]
    simp only [Finset.prod_apply, Function.comp_apply]
    apply Finset.prod_congr rfl
    intro i _
    have argument : A i (c • z) = μ c i ⬝ᵥ z := by
      simp [μ, A, sum_prod_type, dotProduct, Finset.mul_sum, mul_assoc, mul_left_comm]
    rw [argument, map_neg, R]
    simp [G, mul_neg]
  have jets γ := jetSeries_eq_prod (rho_finVec_mem_finitePart _ hF) (I := I × n)
    (G := G γ) (μ := μ) (by unfold G; fun_prop) (product γ)
  refine ⟨F, hF, jets, ?_, expansion⟩
  intro p _ _ x
  obtain ⟨γ, _, hγ⟩ := exists_finiteImage_approx hF x
  obtain ⟨M, hM⟩ := exists_forall_mul_mem_Ô (finiteImage γ)
  grw [← θ_ϱ, ← hγ, (jets γ).1, map_prod, norm_prod,
    Finset.prod_le_one₀ (by simp) fun i _ ↦ ?_]
  dsimp only [G]
  grw [← hx, ← mul_zero 0, C.norm_translate_le_naiveHeight_pow (N := 0) _ _ (N * M) _ _
    (C.norm_monomialSection_le _)] <;> simp [*]
  simpa [← hN, mul_left_comm b, ← mul_sum] using! C.latticeModule.smul_mem δ (@hl _ (M * _) (by
    simpa [finiteImage, mul_left_comm] using hM.2 _))

end GRH
