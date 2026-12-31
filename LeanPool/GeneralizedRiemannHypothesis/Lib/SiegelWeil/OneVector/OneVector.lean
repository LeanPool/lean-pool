/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Luke Sernau, Anthropic contributors
-/
module

public import Mathlib.RingTheory.PicardGroup
public import LeanPool.GeneralizedRiemannHypothesis.Lib.Analytic.Landau.PolarLandau
public import LeanPool.GeneralizedRiemannHypothesis.Lib.SiegelWeil.Formula.SiegelWeilFormula

-- Adapted for Lean Pool from lsernau/grh-lean, compact edition (72fead1).

/-! Known result: Siegel's formula for representing a number by a hermitian form, and local density
bounds. The form here is a sum of at least three norms over a CM field with enough roots of unity, a
splitting character and a self-dual lattice, and any level and test function are allowed. The
singular series is left as one adelic Fourier integral, read off the Siegel-Weil formula, and local
densities are only bounded above, by a zeta value. Source: A. Weil, Acta Math. 113 (1965), Thm 5 for
one vector; for the classical case, C. L. Siegel, Ann. of Math. 36 (1935); H. Braun, Zur Theorie der
hermitischen Formen, Abh. Math. Sem. Hamburg 14 (1941).

This file: Siegel's mean value formula for representing one number by a sum of norms. -/

@[expose] public section

namespace GRH

seal Finset.univ Finset.sum Finset.prod

open NumberField Real Matrix MeasureTheory Complex Finset Function WeilData Space Int AddChar
  GaussianFourier FractionalIdeal CompleteSplitting Splitting Prod Fintype Lagrangian Nat
  FourierTransform MatMul
attribute [-simp] map_vadd vadd_fst vadd_snd setIntegral_measure_zero measure_univ
attribute [local simp] Set.indicator Splitting.symm map_add_eq_mul prod_pow conj_mul'
  snd_sum fst_sum
  pi_pos im_pos differentIdeal_ne_bot map_sub_eq_div Space.vecAtPoint Circle.smul_def Units.smul_def
  funext_iff le_of_lt mul_add mul_sum hyperbolicSplitting trace Complex.exp_neg mixedValue add_mul

/-- Laplace's integral for 1/Γ: for an integer k ≥ 1 and real x ≥ 0, the integral over real z of
e^{2πixz} (1 + 2πiz)^{−(k+1)} equals x^k e^{−x} / k!. -/
lemma integral_fourierChar_mul_inv_pow {k} (hk : 1 ≤ k) {x} (hx : 0 ≤ x) : ∫ z,
    𝐞 (x * z) * ((1 + 2 * π * .I * z : ℂ) ^ (k + 1))⁻¹ = x ^ k * cexp (-x) / k ! := by
  -- The function `g` is the Fourier transform of the density `p` (`laplace_pow`); invert.
  let g (z : ℝ) : ℂ := ((1 + 2 * π * .I * z) ^ (k + 1))⁻¹
  let p (t : ℝ) : ℂ := toNNReal t ^ k * cexp (-t) / k.factorial
  have hg : g = 𝓕 p := by
    ext z
    calc g z = (∫ t : ℝ in Set.Ioi 0, (t : ℂ) ^ k * cexp (-(1 + 2 * π * .I * z) * t)) / k ! := by
          rw [laplace_pow (by simp) k, div_div_cancel_left₀ (mod_cast k.factorial_ne_zero)]
      _ = 𝓕 p z := by
          rw [fourier_eq', ← integral_div, ← integral_indicator measurableSet_Ioi]
          congr with t
          rcases lt_or_ge 0 t with ht | ht
          · simp [p, ht, Complex.exp_add, add_mul, Complex.exp_neg]
            ring_nf
          · simp [p, ht, ht.not_gt, Nat.one_le_iff_ne_zero.mp hk]
  -- The density is integrable because its integral `g 0 = 1` is not zero.
  have h_ne : 𝓕 p 0 ≠ 0 := by simp [← hg, g]
  have p_int : Integrable p := .of_integral_ne_zero (by simpa [fourier_eq] using h_ne)
  -- As `k + 1 ≥ 2`, we have `‖g z‖ ≤ (1 + (2 π z) ^ 2)⁻¹`.
  have h_norm (z : ℝ) : ‖g z‖ ≤ (1 + (2 * π * z) ^ 2)⁻¹ := calc
    ‖g z‖ = (√(1 + (2 * π * z) ^ 2) ^ (k + 1))⁻¹ := by simp [g, norm_eq_sqrt_sq_add_sq]
    _ ≤ (√(1 + (2 * π * z) ^ 2) ^ 2)⁻¹ :=
      inv_anti₀ (by positivity) (pow_le_pow_right₀ (by simp [sq_nonneg]) (Nat.succ_le_succ hk))
    _ = (1 + (2 * π * z) ^ 2)⁻¹ := by rw [Real.sq_sqrt (by positivity)]
  have g_int : Integrable g := (integrable_inv_one_add_sq.comp_mul_left' two_pi_pos.ne').mono'
    (by fun_prop) (.of_forall h_norm)
  have h_inv : 𝓕⁻ g x = p x := by
    rw [hg, p_int.fourierInv_fourier_eq (by rwa [← hg]) (by fun_prop)]
  simpa [fourierInv_eq, hx, g, p, Circle.smul_def] using h_inv

private lemma oneVector_integrand_factor {E κ : Type} [Field E] [CMType E] [Fintype κ]
    (α : E) (z : InfinitePlace E → ℝ) (zf : 𝔸f E)
    (Φ₀ : (κ → 𝔸f E) → NNReal) (x : κ → 𝔸 E) :
    ((∏ v, (𝐞 ((Φ v α).re * z v) : ℂ)) *
        ∏ i, ∏ v, cexp (-(2 * π * Complex.I * z v * ‖(x i).1 v‖ ^ 2) - ‖(x i).1 v‖ ^ 2)) *
      (Φ₀ (fun i ↦ (x i).2) •
        (ψf E ((2⁻¹ : E) * (zf * (star (fun i ↦ (x i).2) ⬝ᵥ (fun i ↦ (x i).2) - α))) : ℂ)) =
    cexp (-∑ v, ((star x ⬝ᵥ x).1 v).re) * Φ₀ (fun i ↦ (x i).2) *
      stdAddChar E ((2⁻¹ : E) * (((fun v ↦ (z v : ℂ)), zf) * (star x ⬝ᵥ x - α))) := by
  simp [dotProduct, stdAddChar, map_ofNat, fourierChar, ← Complex.exp_add, ← Complex.exp_sum,
    mul_mul_mul_comm _ (Φ₀ _ : ℂ), @sum_comm _ _ κ, ← ofReal_pow, sum_mul,
    ← sum_neg_distrib, ← sum_add_distrib, NNReal.smul_def]
  simp [← mul_sum]
  ring_nf
  left
  congr 1
  simp only [Finset.sum_sub_distrib, mul_assoc, mul_left_comm, mul_comm]
  ring

private lemma oneVector_normalize_scalar {a : ℝ} (ha : 0 < a) {b : ℂ} (hb : b ≠ 0) (x : ℂ) :
    b * (√a : ℝ) * (a⁻¹ * √a : ℝ) * x / b = x := by
  have factor : √a * (a⁻¹ * √a) = 1 := by
    rw [mul_left_comm, ← pow_two, Real.sq_sqrt ha.le, inv_mul_cancel₀ ha.ne']
  rw [mul_assoc b, ← ofReal_mul, factor, ofReal_one, mul_one, mul_comm b,
    mul_div_cancel_right₀ _ hb]

private noncomputable def oneVector_shearSplitting {E : Type} [Field E] [CMType E] [WeilData E]
    (a : maximalRealSubfield E) : (hypSpace E Unit).Splitting (stdSpace E Empty) Unit := by
  let D := hyperbolicSplitting E Unit
  use D.l + (j⁻¹ * a.val) • D.k, D.k, 0 <;>
    simp [D, ← ext_iff, mem_maximalRealSubfield_iff_star_eq.1]

private lemma oneVector_lagrangian_of_notMem_shear {E : Type} [Field E] [CMType E] [WeilData E]
    {L : Lagrangian (hypSpace E Unit)}
    (hL : L ∉ Set.range (lagrangian ∘ oneVector_shearSplitting)) :
    L = lagrangian (hyperbolicSplitting E Unit) := by
  refine eq_of_le fun y hy ↦ ?_
  suffices zero : y (.inl ()) = 0 by
    refine ⟨y ∘ Sum.inr, funext fun i ↦ ?_⟩
    cases i <;> simp [zero, hyperbolicSplitting]
  by_contra nonzero
  apply hL
  have realSlope : j * y (.inr ()) / y (.inl ()) ∈ maximalRealSubfield E :=
    mem_maximalRealSubfield_iff_star_eq.2 (by
      simpa [mulVec, nonzero, dotProduct, field, add_eq_zero_iff_neg_eq] using (L.property y).1 hy y
          hy)
  refine ⟨⟨_, realSlope⟩, eq_of_le fun _ ↦ forall_exists_index.2 fun t e ↦ ?_⟩
  convert L.val.smul_mem (t () / y (.inl ())) hy
  simp [← e, oneVector_shearSplitting, hyperbolicSplitting, field]

private lemma oneVector_coset_mem {E κ : Type} [Field E] [CMType E] [WeilData E] [Fintype κ]
    (u : (𝔸f E)ˣ) (z : κ → 𝔸f E) :
    let γ (x : κ → 𝔸 E) := cexp (-∑ v, ((star x ⬝ᵥ x).1 v).re)
    let D := hyperbolicSplitting E Unit
    cosetIndicator Set.univ u z ∈
      Submodule.comap
        (LinearMap.pi fun x ↦ γ (xᵀ ()) • LinearMap.proj fun i ↦ (x i ()).2)
        (LinearMap.pi fun x ↦ (mixedValue (stdSpace E κ) D x).toLinearMap).range := by
  intro γ D
  have ⟨t, _⟩ : IsUnit ((fun w ↦ √(2 * π * (Φ w j).im)⁻¹, (WeilData.α * u⁻¹).val) : 𝔸 E) := by
    simp [Prod.isUnit_iff, Pi.isUnit_iff, ne_of_gt]
  let D := D.homSource (stdSpace E κ)
  choose g c h using (D.exists_isAdapted_and_frame_eq (star t • 1)).imp fun _ ↦
    (·.1.mixedTerm_omega_vacElem)
  use c⁻¹ • ϱ _ (D.lAdelic *ᵥ (0, -z ·.1)) (ω _ g (vacElem _)); ext x
  simp [x.one_mul ▸ sourceTerm_eq_mixedTerm _ (stdSpace ..) x, D, *,
    vacElem_apply_eq_prod_lineTheta, γ, vacuumFn, GRH.mem_integralBox, matToVec,
    apply_ite norm, mul_assoc, sub_eq_add_neg, mul_pow, ne_of_gt, ← ofReal_pow, ←
        Real.exp_natCast_mul,
    dotProduct, @sum_comm _ _ κ, sum_prod_type, Unique.forall_iff]
  split <;> simp

/-- Siegel's formula. Let n = |κ| ≥ 3, K ⊂ K₀ open, Φ₀ ≥ 0 K-invariant Schwartz–Bruhat, α = αBar
totally positive. Then ∑_{x∈E^n, x*x=α} Φ₀(h⁻¹x) converges, and its K-class sum is (class sum of
1)·|D_E|^{1/4}·∏_v π^n α_v^{n−1}/(n−1)!·∫∫Φ₀(x)ψ_f(z(x*x−α)/2) dx dz, z = zBar a finite adele,
measures `volÔ`, `volume_codifferent`. -/
lemma classSum_norm_eq {E κ : Type} [Field E] [CMType E] [WeilData E] [Fintype κ]
  (hk : 3 ≤ card κ) (K : Subgroup (Gf E κ)) [ho : IsLevel K] (Φ₀ : LocallyConstant _ NNReal)
  (hi : ∀ k ∈ K, ∀ x, Φ₀ (↑k *ᵥ x) = Φ₀ x) (b : HasCompactSupport Φ₀) {α : E} (hα : star α = α)
  (hα' : ∀ v, 0 < (Φ v α).re) : let F (z : selfAdjoint _) := ∫ x,
    (ψf E ((2⁻¹ : E) * (z.val * (star x ⬝ᵥ x - α))) : ℂ) ∂volume.withDensity (Φ₀ ·)
  let σ (h : Gf E κ) x := if star x ⬝ᵥ x = α then Φ₀ (h⁻¹.val.val *ᵥ (x ·)) else 0
  (∀ h, Summable (σ h)) ∧ ((classSum stdRatPoints K fun h ↦ ↑(tsum (σ h)) : ℝ) : ℂ) =
  (classSum stdRatPoints K 1 * √√|NumberField.discr E| *
  ∏ v, π ^ card κ / (card κ - 1)! * (Φ v α).re ^ (card κ - 1) : ℝ) * ∫ z, F z := by
  intro F σ; let γ (x : κ → 𝔸 E) := cexp (-∑ v, ((star x ⬝ᵥ x).1 v).re); let D :=
    hyperbolicSplitting E Unit
  have schwartz : IsSchwartzBruhat (Set.univ : Set (FinPlace E))
      (fun x : κ → 𝔸f E ↦ (Φ₀ x : ℂ)) :=
    ⟨by simp, Φ₀.isLocallyConstant.comp (fun t : NNReal ↦ (t : ℂ)), closure (Function.support Φ₀),
        b,
      fun x hx ↦ by simpa using (subset_closure (show x ∈ Function.support Φ₀ by simpa using hx))⟩
  have ⟨f, hf⟩ := schwartz.mem_of_cosets
    (.comap (.pi fun x ↦ γ (xᵀ ()) • .proj (x · () |>.2))
      (LinearMap.pi (mixedValue (stdSpace ..) D · |>.toLinearMap)).range)
    fun _ _ ↦ ⟨⊤, by simp, fun u z _ _ ↦ ?_⟩
  swap
  · exact oneVector_coset_mem u z
  let R := maximalRealSubfield E
  let p (x : (_ → ℝ) × selfAdjoint _) : 𝔸 E := ((x.1 ·), x.2.val)
  let r (x : selfAdjoint (𝔸 E)) : _ × selfAdjoint _ := ((x.val.1 · |>.re),
      ⟨_, congr($(x.property).2)⟩)
  have Z x z : p (r x + z) = x + p z := by
      ext <;> simp [p, r, conj_eq_iff_re.1 congr($(x.property).1 _)]
  let ι : R →+ _ := .mk' (r ⟨toAdele ·, (star_toAdele _).trans (by simp [star])⟩) (by simp [r])
  choose Ω hΩ b v u using exists_fundDomain_prod ι (codifferent E 1) (.mk0 (differentIdeal ℤ
    (𝓞 R))⁻¹ (by simp)) (fun a ↦ by
    suffices (∀ d ∈ Ideal.map (algebraMap (𝓞 R) (𝓞 E)) (differentIdeal ℤ (𝓞 R)),
        ((d : E) : 𝔸f E) * (ι a).2.val ∈ Ô E) ↔
        ∀ d ∈ differentIdeal ℤ (𝓞 R),
          ((algebraMap R E (algebraMap (𝓞 R) R d) : E) : 𝔸f E) *
            ((algebraMap R E a : E) : 𝔸f E) ∈ Ô E by
      simpa [mem_inv_iff, ← algebraMap_mem_Ô, forall_ψf_mul_eq_one, mul_comm a,
        ← @IsIntegralClosure.isIntegral_iff _ ℤ, ← isIntegral_algebraMap_iff (A := R) (B := E), R,
        mul_comm (ι a).2.val, codifferent,
        differentIdeal_eq_differentIdeal_mul_differentIdeal ℤ (𝓞 R) (𝓞 E)] using this
    exact Ideal.map_le_iff_le_comap (K := (Subalgebra.toSubmodule ⟨_, @coe_mem_Ô E _ _⟩).comap
      (.toSpanSingleton ..))) (fun z ↦ (exists_sub_mem_Ô (stdLattice.traceOneAdele * z.val)).imp' _
    fun _ h _ ↦ ψf_of_mem ∘ mul_mem (by simpa [← add_mul, ← map_add, sub_add_sub_comm,
    ← trace_maximalReal_eq_add_star] using! add_mem h (star_mem_Ô h))) exists_mixedEquiv_maximalReal
  let s := ι.ofInjective (by simp [Injective, ι, r])
  let D' (a : R) : type_of% D := by use D.l + (j⁻¹ * a.val) • D.k, D.k, 0 <;> simp [D,
    ← ext_iff, mem_maximalRealSubfield_iff_star_eq.1]
  have i : Injective (lagrangian ∘ D') := fun _ _ h ↦ (h.ge ⟨1, rfl⟩).elim (by simp +contextual [D',
    D])
  choose hs _ H using siegel_weil _ D (by simpa); have := s.surjective.countable
  let o z :=
    (stdAddChar E ((2⁻¹ : E) * (p z * α)))⁻¹ • splitWeil _ _ (D.radicalElt 0 (p z • 1), 1) f
  have N z x : mixedValue _ D (replicateCol _ x) (o z) = γ x * Φ₀ (x · |>.2) * stdAddChar E ((2⁻¹ :
    E) * (p z * (star x ⬝ᵥ x - α))) := .trans (by
    simp [o, sourceTerm_radicalElt, mul_sub]; ring) congr($hf (replicateCol _ x) * _)
  let G v t := 𝐞 ((Φ v α).re * t) * (∫ w : ℂ, cexp (-(1 + 2 * π * .I * t) * ‖w‖ ^ 2)) ^ card κ
  let P z := (∏ v, dcomp @G (fst z) v) * F z.2
  have e := IsAddFundamentalDomain.mk' (μ := volume.prod volume) (hΩ.prod
    (isOpen_codifferent ..).measurableSet).nullMeasurableSet (s.existsUnique_congr_right.1 <| u ·)
  have W β z : P (s β +ᵥ z) = (lagrangian (D' β)).zeroTerm _ (o z) := by
    let q := s β +ᵥ z
    suffices (∏ v, (𝐞 ((Φ v α).re * q.1 v) : ℂ)) *
          (∫ x : InfinitePlace E → ℂ, ∏ v, cexp
            (-(2 * π * Complex.I * q.1 v * ‖x v‖ ^ 2) + -‖x v‖ ^ 2)) ^ card κ *
          (∫ x : κ → 𝔸f E, Φ₀ x •
            (ψf E ((2⁻¹ : E) * (q.2.val * (star x ⬝ᵥ x - α))) : ℂ)) =
        (lagrangian (D' β)).zeroTerm _ (o z) by
      simpa [q, P, G, F, ← integral_fintype_prod_volume_eq_prod,
        integral_withDensity_eq_integral_smul Φ₀.continuous.measurable] using this
    erw [zeroTerm_lagrangian_eq_theta, (D' β).symm.symm_homSource_zeroTerm_eq_integral,
      ← (θ _).integral_comp_comm (by fun_prop),
      ← (volume_measurePreserving_piCongrLeft _ (.symm (.prodPUnit _))).integral_comp',
      ← integral_fintype_prod_volume_eq_pow, ← integral_const_mul (∏ _, _), ← integral_prod_mul,
      ← (volume_measurePreserving_arrowProdEquivProdArrow ..).integral_comp']
    congr with x
    convert N (s β +ᵥ z) x using 1
    · rw [N]
      exact oneVector_integrand_factor α (s β +ᵥ z).1 (s β +ᵥ z).2.val Φ₀ x
    erw [← sourceTerm_eq_mixedTerm _ _ (replicateCol _ x), Matrix.one_mul, sourceTerm,
      ← zeroTerm_homSource_congr _ _ D.gram_kk rfl, ← sourceTerm_zero, sourceTerm_varrho,
      Z, show kCoord (D' β).symm = D.kCoord + star (toAdele (j⁻¹ * β.val)) • D.lCoord by
      simp [kCoord, lCoord, lAdelic, kAdelic, D', D.l.map_add, D.k.map_smulₛₗ _ toAdele]]
    simp only [trace, univ_unique, PUnit.default_eq_unit, map_mul, star_mul', star_toAdele,
      star_inv₀, star_j, inv_neg, map_neg, neg_mul, neg_smul, Matrix.mul_add, Matrix.mul_neg,
      Matrix.mul_smul, Matrix.add_mul, Matrix.mul_assoc, coord_mul_frame, Matrix.mul_zero,
      Matrix.neg_mul, smul_mul, Matrix.mul_one, zero_add, conjTranspose_neg, conjTranspose_smul,
      star_star, conjTranspose_replicateCol, neg_neg, stdForm_one, add_zero, smul_zero, neg_zero,
      Matrix.diag_apply, Matrix.smul_apply, replicateRow_mul_replicateCol_apply, smul_eq_mul,
      sum_const, card_singleton, one_smul, matToVec_zero, Heisenberg.Rep.rho_zero_apply, map_smul,
      θ_apply, add_mul, mul_add, map_add_eq_mul, Circle.coe_mul]
    erw [N]
    simp only [div_eq_inv_mul, ← map_mul, ← mul_assoc, ne_eq, j_ne_zero, not_false_eq_true,
      mul_inv_cancel_right₀, mul_sub, map_sub_eq_div, Circle.coe_mul, Circle.coe_inv, psi_toAdele,
      inv_one, one_mul, _root_.mul_eq_mul_right_iff, inv_eq_zero, Circle.coe_ne_zero, or_false]
    ring
  have io := ((by fun_prop : Continuous o).continuousOn.integrableOn_compact (μ := volume.prod
    volume) (b.isCompact_closure.prod (isCompact_codifferent E isUnit_one))).mono_set
    (by grw [← subset_closure])
  have unfolded := e.integral_eq_tsum'' P ⟨(funext (by simpa using W 0 ·) : P = _) ▸
    Continuous.aestronglyMeasurable (by fun_prop), by
    suffices (∑' β : R, ∫⁻ x in Ω ×ˢ codifferent E 1,
        ‖(lagrangian (D' β)).zeroTerm (stdSpace E κ) (o x)‖ₑ ∂volume.prod volume) < ⊤ by
      simpa [HasFiniteIntegral, e.lintegral_eq_tsum'', ← s.tsum_eq, W] using this
    grw [(Lagrangian.zeroTerm ..).le_opENorm]
    simpa [lintegral_const_mul'] using
      ENNReal.mul_lt_top (hs.comp_injective i).tsum_ofReal_lt_top io.2⟩
  have hP : (∫ x, P x ∂volume.prod volume) =
      ∑' β : R, (lagrangian (D' β)).zeroTerm (stdSpace E κ)
        (∫ x in Ω ×ˢ codifferent E 1, o x ∂volume.prod volume) := by
    simpa [← s.tsum_eq, W, (Lagrangian.zeroTerm ..).integral_comp_comm io] using unfolded
  let g := (cexp (∑ v, (Φ v α).re) * √√|discr E|) • ∫ z in Ω ×ˢ codifferent E 1,
    o z ∂volume.prod volume
  have A ξ h : mixedValue _ D (replicateCol _ (1 *ᵥ toAdele ∘ ξ)) (splitWeil _ _ (1, h) g) =
    σ h.2 ξ := by
    simp_rw [one_mulVec, mixedValue_splitWeil, ← replicateCol_mulVec, g, map_smul,
      ← (mixedValue ..).integral_comp_comm io, N, γ, σ, by simpa [↓move_vecAtPoint] using
      ((stdSpace ..).move h).stdForm_vecAtPoint, ← map_sub]
    split_ifs with q
    · simp only [← cast_abs, abs_discr_eq_discr_sq, Int.cast_pow, sqrt_sq_eq_abs, ↓q,
        toAdele_apply_fst, ofReal_sum, Complex.exp_neg, entrywise, Function.comp_apply, snd_sum,
        snd_mul, GRH.G.mat_snd, snd_inv, Gf.coe_inv, coe_units_inv, toAdele_apply_snd, sub_self,
        map_zero, mul_zero, map_zero_eq_one, Circle.coe_one, mul_one, integral_const,
        ↓measureReal_def, MeasurableSet.univ, Measure.restrict_apply, Set.subset_univ,
        inf_of_le_right, Measure.prod_prod, v, Units.val_mk0, map_inv₀, coeIdeal_absNorm,
        absNorm_differentIdeal R, cast_natAbs, Rat.cast_inv, Rat.cast_intCast, Int.cast_pos,
        abs_pos, ne_eq, discr_ne_zero, not_false_eq_true, ENNReal.ofReal_inv_of_pos,
        IsTotallyReal.nrComplexPlaces_eq_zero, pow_zero, one_mul, volume_codifferent,
        ENNReal.toReal_mul, ENNReal.toReal_inv, le_of_lt, ENNReal.toReal_ofReal,
        ENNReal.coe_toReal, coe_sqrt, coe_nnNorm, Int.norm_eq_abs, real_smul, smul_eq_mul,
        fieldEq]
      apply oneVector_normalize_scalar _ (Complex.exp_ne_zero _)
      exact_mod_cast abs_pos.mpr (discr_ne_zero R)
    contrapose q; refine sub_eq_zero.1 (isDualFamily_ratAdeles.eq_zero_of_forall_eq_one _ fun t ↦
        (right_eq_mul₀ q).1 ?_)
    erw [mul_smul_comm, ← integral_const_mul, e.setIntegral_eq (e.vadd_of_comm (r ⟨_, .add_star_self
      t⟩)), (measurePreserving_vadd ..).setIntegral_image_emb (measurableEmbedding_addLeft _),
      ← stdAddChar_half] <;> simp [hα, ι, Z, -map_sub, -map_mul, ← star_dotProduct, mul_comm _ t,
      mul_left_comm _ (_ * Φ₀ _ : ℂ), -Prod.forall, ← toAdele.map_mul, @forall_comm (_ × _)]
  have X h :=
    ((Equiv.mk _ (·ᵀ ())).hasSum_iff.2 (hasSum_theta_sourceTerm ..)).congr_fun (A · h |>.symm)
  have Y h := by exact_mod_cast (X h).tsum_eq
  use (mod_cast X ⟨1, ·⟩ |>.summable)
  have Q (f : _ → ℝ) hΓ hf := (eq_inv_mul_iff_mul_eq₀ (by simp)).1
    ((stdSpace ..).integral_quotMeasure_eq_classSum (f := f) hΓ (by simp) K (hf ·)
    (isLocallyConstant_of_eventually_mul ((ho.isOpen.eventually_mem K.one_mem).mono
    hf)).continuous.snd')
  rw [← Q _ (fun _ ↦ by simpa only [← ofReal_inj, Y] using! (pairThetaKer ..).swap.theta_rat_mul _)
    (by simp +contextual [← mulVec_mulVec, σ, by simpa using (hi ·⁻¹)]), ← Q]
  · simp only [ofReal_mul, ofReal_natCast, ← integral_complex_ofReal, Y, Pi.one_apply,
      integral_const, smul_eq_mul, mul_one, prod_mul_distrib, prod_div_distrib, prod_const,
      Finset.card_univ, prod_pow, ofReal_div, ofReal_pow, ofReal_prod]
    cases le_iff_exists_add'.1 hk
    rw [H, ← i.tsum_eq]
    · simp [g, ← hP, tsum_mul_left, ↓integral_prod_mul (∏ v, dcomp @G · v), G, mul_pow, P, *,
        ↓integral_fintype_prod_volume_eq_prod, ↓integral_cexp_neg_mul_sq_norm, division_def,
        integral_fourierChar_mul_inv_pow, mul_left_comm (𝐞 _).val, ← Complex.exp_sum]
      field_simp (disch := simp)
    · refine support_subset_iff'.2 fun L outside ↦ ?_
      have equal : L = lagrangian D := oneVector_lagrangian_of_notMem_shear (E := E) outside
      rw [equal]
      simpa [zeroTerm_lagrangian_eq_theta, sourceTerm, σ,
        show 0 ≠ α from (by simp [← ·] at hα')] using A 0 1
  · simp only [Subgroup.FixesLeft, Pi.one_apply, implies_true]
  · simp only [Pi.one_apply, implies_true]

end GRH
