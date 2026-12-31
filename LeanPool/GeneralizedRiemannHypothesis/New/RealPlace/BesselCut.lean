/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Luke Sernau, Anthropic contributors
-/
module

public import LeanPool.GeneralizedRiemannHypothesis.New.DiscreteSeries.BesselExistence
public import LeanPool.GeneralizedRiemannHypothesis.New.RealPlace.OpenCellBound

-- Adapted for Lean Pool from lsernau/grh-lean, compact edition (72fead1).

/-! Normalise a real-place Bessel function and cut it off. A Bessel function at a real place, an
average of a discrete series coefficient that is large at one point, inherits the coefficient's
decay, and normalising it and multiplying by a scalar cut-off gives a continuous approximant, close
in L² and compactly supported modulo the unipotent group, with an explicit tail bound. Averages of
integrable discrete series coefficients over a unipotent group and their decay are known, and the
normalisation and scalar cut-off with a tail bound are standard. Related work: Muić, Fourier
coefficients of automorphic forms and integrable discrete series, 2015; Miličić, Asymptotic behavior
of matrix coefficients of the discrete series, 1977; Wallach, Real Reductive Groups II, 1992.

Part of: Real-place Bessel integrals: band limits, energy and open-cell bound (see
New.Filling.FillingData). -/

@[expose] public section

namespace GRH

seal Finset.univ Finset.sum Finset.prod

open ENNReal Fintype Matrix MeasureTheory Set Norms.L2Operator

attribute [local simp] CStarRing.norm_mem_unitary_mul CStarRing.norm_mul_mem_unitary

variable {𝔰} {I : Type} {ε} [Fintype I] [p : Frame 𝔰 ε] {rep} {A : ℕ} {l : HCParam ε} {L : ℕ}

omit p in
private lemma dsModule_norm_sq_eq_integral (hg : l.HasLargeGap A) (x : l.DsModule) :
    ‖x‖ ^ 2 = l.formalDegree * ∫ g : USign ε, ‖x.val.val g‖ ^ 2 := by
  have innerRight := hg.toL2_spec.2.2 x x 1
  change ‖hg.toL2 x‖ ^ 2 = _
  simpa [Complex.mul_conj', ← Complex.ofReal_pow, integral_complex_ofReal] using
    congrArg Complex.re innerRight

/-- Let F be Bessel, integrable on 𝐔\G₁, with F(y) = ∫ deg·ψ_λ(g⁻¹)F(yg) dg (unitary frame p, l
= 2λ with `HCParam.HasLargeGap`, |l_a| ≤ L, rank N). Then F has continuous iterated right
derivatives satisfying `HasSchurBound` with constant deg⁻¹‖F‖₂², for every B ≥
(N+1)⁴(L+N+1+2(ϱ+1)²). -/
lemma IsBesselFunction.hasSchurBound_of_convolve_eq (hg : l.HasLargeGap A) (hL : ∀ a, |l a| ≤ L) {F}
  (hW : IsBesselFunction (I := I) rep F) (h2 : Integrable F besselQuotMeasure) (B : ℝ) : let e :=
    (l.formalDegree * l.psiInFrame ·); convolve F e = F → (𝔰.r + 1) ^ 4 * (L +
    𝔰.r + 1 + (2 * 𝔰.n ^ 2 : ℕ)) ≤ B →
    HasSchurBound F rep B (.ofReal l.formalDegree⁻¹ * ∫⁻ y, ‖F y‖ₑ ^ 2 ∂besselQuotMeasure) := by
  intro e fx H; obtain ⟨⟨β, hβ⟩, ⟨o, u, -⟩, k⟩ := exists_smear_dsCoeffSmooth_eq hg l.dsGenerator,
    hg.isUnitaryCasimirGe_dsAction, isIdempotentKernel_psiInFrame hg
  let π := frameEquiv (ε := ε); let γ w := (bumpDeriv.adTwist p.p⁻¹).word w β
  let S := smear l.dsCoeffSmooth.val (SmoothU.continuous _)
  let X w g := l.formalDegree * S (γ w) (π g)
  have c := (fx ▸ hW.continuous_convolve k.integrable).comp π.continuous_invFun
  have hb : IsBoundedMeasurable e :=
    .of ⟨_, fun _ ↦ by grw [norm_mul, HCParam.psiInFrame, norm_dsCoeff_le_one hg]⟩ k.continuous
  have t w : Integrable (X w) ∧ convolve e (X w) = X w ∧ convolve F (X w) = smear _ c (γ w) ∘ π :=
    have invIntegrable :=
      integrable_bump_inv_smul (fun _ ↦ (1 : ℂ)) (γ w) continuous_const
    have int : Integrable ((γ w).val.val) := by
      simpa [smul_eq_mul] using invIntegrable.comp_inv
    have z := measurePreserving_frameEquiv.integrable_comp_of_integrable int
    by
    rw [← show convolve e (_ ∘ π) = X w by
      ext; simp [X, S, e, π, convolve, ↓← integral_comp_frameEquiv, ← map_mul,
        mul_left_comm _ (l.formalDegree : ℂ)]; tauto, ← hb.convolve_assoc k.integrable z,
        show convolve e e =
      e by ext; simpa [k.apply_one_ne_zero] using! k.integral_inv_mul_translate _ 1,
      ← hW.convolve_assoc k.integrable z, fx]
    use integrable_convolve k.integrable z, rfl, by
        ext; simp [π, convolve, ← integral_comp_frameEquiv]
  have X_nil : X [] = e := by
    funext g
    change l.formalDegree * S β (π g) = l.formalDegree * l.psiInFrame g
    exact congrArg (fun f : USign ε → ℂ ↦ (l.formalDegree : ℂ) * f (π g)) hβ
  have reproduced : F = convolve F (X []) := by rw [X_nil, fx]
  use fun w ↦ ⟨_, hW.continuous_convolve (t w).1⟩, reproduced, fun w ↦ ?_
  let ⟨j, ex, a⟩ := t w; dsimp
  obtain ⟨x, -, b, s⟩ : ∃ x ∈ l.dsAction.filtration ε l.dsGenerator w.length,
      ‖x‖ ≤ ((𝔰.r + 1) ^ 4 * (L + 𝔰.r + 1 + w.length)) ^ w.length ∧ S (γ w) = x.val := by
    refine w.rec ⟨_, GlModule.self_mem_filtration, u.le, hβ⟩ fun q w ⟨x, m, b, s⟩ ↦ ⟨_,
      ((isKHighest_dsGenerator hg).norm_apply_le_of_mem_filtration o (abs_lowestKType_le hg hL) m
      _).imp_right (⟨·.trans ?_, rightDeriv_smear _ _ s _⟩)⟩
    simp only [card_sum, card_fin, card_unique, Nat.cast_add, Nat.cast_one, coe_units_inv,
      inv_eq_left_inv p.mem_unitary.1, inv_inv, LinearMap.mulLeftRight_apply, p.mem_unitary,
      CStarRing.norm_mul_mem_unitary, Unitary.star_mem_iff, CStarRing.norm_mem_unitary_mul,
      l2_opNorm_single, norm_one, mul_one, List.length_cons, pow_succ' _ w.length]
    grw [b]
    gcongr <;> simp
  use ?_, fun g Z r h ↦ a ▸ .congr_deriv (hasDerivAt_smear _ _ c ?_) (by
    erw [(bumpDeriv.adTwist p.p⁻¹).apply_eq_sum Z]; simp [t, -smear_apply]; rfl), fun hw φ i ↦ ?_
  · constructor <;> simp +contextual [hW.convolve_right j, convolve, mul_assoc,
      hW.map_U, hW.map_H, smul_comm (X w _), integral_smul,
      ← ContinuousLinearMap.integral_comp_comm, hW.integrable_smul j.comp_inv]
  · simpa [π, frameEquiv, U.conj, mul_assoc] using (h.const_mul _).mul_const _
  · have norm_sq : ‖x‖ ^ 2 = (∫ g, ‖X w g‖ ^ 2) / l.formalDegree := by
      rw [dsModule_norm_sq_eq_integral hg, ← integral_comp_frameEquiv]
      simp [X, π, s, field, mul_pow, integral_const_mul]
    grw [pow_mul', ← H, ← hw, ← b, norm_sq,
      ← hW.lintegral_sq_convolve_convolve_le rfl ?_ hW.map_U h2 j k ?_ fx hb ex i] <;>
      simp [convolve,
      HCParam.psiInFrame]

private lemma peak_norm_le {Y : 𝔰.G₁ → EuclideanSpace ℂ I} (hY : IsBesselFunction rep Y)
    (continuousY : Continuous Y) {x : 𝔰.G₁}
    (fx : convolve Y (l.formalDegree * l.psiInFrame ·) = Y)
    (h0 : Y x ≠ 0) (φ : 𝔰.G₁ → ENNReal) (φ_measurable : Measurable φ)
    (μ : Measure 𝔰.G₁) (C : ENNReal) {b : ℝ} {n : ℕ}
    (m : μ univ ≤ .ofReal (b ^ n) * ‖Y x‖ₑ * (C * C))
    (majorant : ∀ y : 𝔰.G₁,
      (∫⁻ t, φ (x⁻¹ * (t.val.1 * y)) ∂𝔰.besselGraphMeasure) ≤ μ univ)
    (pointwise : ∀ t : 𝔰.G₁,
      ‖(l.formalDegree * l.psiInFrame t⁻¹ : ℂ) • Y (x * t)‖ₑ ^ 2 ≤
        φ t * (.ofReal l.formalDegree ^ 2 * (‖Y (x * t)‖ₑ ^ 2 * φ t))) :
    ‖Y x‖ₑ ≤ .ofReal (b ^ n) * .ofReal l.formalDegree ^ 2 *
      (∫⁻ t, φ t) * (C * C) * ∫⁻ y, ‖Y y‖ₑ ^ 2 ∂besselQuotMeasure := by
  let normTerm (t : 𝔰.G₁) := ‖(l.formalDegree * l.psiInFrame t⁻¹ : ℂ) • Y (x * t)‖ₑ
  let squareBound (t : 𝔰.G₁) := .ofReal l.formalDegree ^ 2 * (‖Y (x * t)‖ₑ ^ 2 * φ t)
  have measurableSq : Measurable squareBound := by
    have measY : Measurable Y := continuousY.measurable
    dsimp only [squareBound]
    fun_prop
  have estimate := sq_lintegral_le (μ := (volume : Measure 𝔰.G₁))
    (f := φ) (g := squareBound) φ_measurable.aemeasurable measurableSq.aemeasurable pointwise
  let Q := ∫⁻ y, ‖Y y‖ₑ ^ 2 ∂besselQuotMeasure
  have moment : (∫⁻ t, ‖Y (x * t)‖ₑ ^ 2 * φ t) ≤ Q * μ univ := by
    have integrand_measurable :
        Measurable (fun t : 𝔰.G₁ ↦ ‖Y (x * t)‖ₑ ^ 2 * φ t) := by
      have measY : Measurable Y := continuousY.measurable
      fun_prop
    rw [lintegral_unfold_besselGraphMeasure (x := x⁻¹) _ integrand_measurable]
    calc
      _ ≤ ∫⁻ y, ‖Y y‖ₑ ^ 2 * μ univ ∂besselQuotMeasure := by
        refine lintegral_mono fun y ↦ ?_
        simp_rw [mul_inv_cancel_left, hY.enorm_besselS_mul (besselGraph_fst_mem_besselS _) y]
        rw [lintegral_const_mul _ (by fun_prop)]
        exact mul_le_mul' le_rfl (majorant y)
      _ = _ := lintegral_mul_const _ (continuousY.measurable.eNorm.pow_const 2)
  have bound_sq : ‖Y x‖ₑ ^ 2 ≤ (∫⁻ t, φ t) *
      (.ofReal l.formalDegree ^ 2 * (Q * μ univ)) := by
    have peak : ‖Y x‖ₑ ≤ ∫⁻ t, normTerm t := by
      rw [← fx, convolve]
      exact eNorm_integral_le_lintegral_eNorm _
    calc
      _ ≤ (∫⁻ t, normTerm t) ^ 2 := pow_le_pow_left peak _
      _ ≤ _ := estimate.trans (by
        dsimp only [squareBound]
        rw [lintegral_const_mul' _ _ (by finiteness)]
        gcongr)
  have peak_ne : ‖Y x‖ₑ ≠ 0 := eNorm_ne_zero.2 h0
  apply (ENNReal.mul_le_mul_iff_left peak_ne eNorm_lt_top.ne).1
  calc
    ‖Y x‖ₑ * ‖Y x‖ₑ ≤ (∫⁻ t, φ t) * (.ofReal l.formalDegree ^ 2 * (Q * μ univ)) := by
      rw [← sq]
      exact bound_sq
    _ ≤ (∫⁻ t, φ t) * (.ofReal l.formalDegree ^ 2 *
        (Q * (.ofReal (b ^ n) * ‖Y x‖ₑ * (C * C)))) := by gcongr
    _ = _ := by dsimp only [Q]; ac_rfl

/-- Given a peaked Bessel function (`HasPeakAt`) at x with `besselSize` x ≤ b^{5(ϱ+1)}, and
numerical bounds
on b, n, l, there are F, reproduced by convolution with deg·ψ_l, and V such that (F, V) satisfies
`IsCutPair`.

Normalise a real-place Bessel function and cut it off. -/
lemma HasPeakAt.exists_cut_isCutPair (hg : l.HasLargeGap A) {L : ℕ} (hL : ∀ a, |l a| ≤
  L) f [NeZero f] {n Y b x}
  (H : HasPeakAt (I := I) l rep Y x (b ^ n)) (hR : besselSize x ≤ b ^ (5 * 𝔰.n)) (b2 : 2000 ≤ b)
  (hM : n + 99 * 𝔰.r ^ 2 ≤ 𝔰.r ^ 3) (hb : 𝔰.r + L + 1 ≤ b ^ 4) (hf : 3 * 𝔰.r ^ 3 * f ≤ A) : ∃ F V :
  C(_, _), convolve F (l.formalDegree * l.psiInFrame ·) = F ∧ IsCutPair b f rep (·.rec F V) := by
  let M := 8 * 𝔰.r ^ 2 + 1; let B := {g : 𝔰.G₁ | ‖g.val.val - 1‖ ≤ 1}
  have b3 : 2 ≤ b := by linarith only [b2]
  have b8 : 8 ≤ b := by linarith only [b2]
  have b9 : 16 ≤ b := by linarith only [b2]
  have b1 : 1 ≤ b := by linarith only [b2]
  obtain ⟨hY, fx, h0, hS, z⟩ := H
  have d := formalDegree_pos hg
  obtain ⟨i, j⟩ := integral_tail_le hL (M * 2) (by lia)
  have a (g : 𝔰.G₁) : ‖(frameEquiv g).val.val‖ = ‖g.val.val‖ := by simp [frameEquiv, U.conj,
    inv_eq_left_inv p.mem_unitary.1, p.mem_unitary]
  have hr : 0 < 𝔰.r := Fintype.card_pos
  have hr_sq : 0 < 𝔰.r ^ 2 := pow_pos hr _
  have hr_cube : 𝔰.r ^ 2 ≤ 𝔰.r ^ 3 := by
    rw [pow_succ]
    exact Nat.le_mul_of_pos_right _ hr
  have k {n : ℕ} (o : n ≤ A) (g : 𝔰.G₁) :
      ‖l.psiInFrame g‖ ≤ (2 / ‖g.val.val‖) ^ (M * 2 + n) := by
    rw [← a g]
    refine norm_dsCoeff_le_pow (c := M * 2 + n) hg ?_ (frameEquiv g)
    change ((M * 2 + n : ℕ) : ℝ) ≤ 500 * (𝔰.r : ℝ) ^ 3 + A
    exact_mod_cast (show M * 2 + n ≤ 500 * 𝔰.r ^ 3 + A by dsimp [M]; omega)
  let C : ℝ≥0∞ := .ofReal (16 ^ M)
  let ω c (g : 𝔰.G₁) : ℝ≥0∞ := .ofReal ((2 / ‖g.val.val‖) ^ c); let R := b ^ (6 * 𝔰.n + 2)
  let φ := ω (M * 2); let Φ y := ∫⁻ s, φ (x⁻¹ * (s.val.1 * y)) ∂𝔰.besselGraphMeasure
  have j : .ofReal l.formalDegree * (∫⁻ g, φ g) * (C * C) ≤ .ofReal b ^ (99 * 𝔰.r ^ 2) := (by
    simp_rw [φ, ω, C, ← a]; grw [lintegral_const_mul_le, (ofReal_mul d.le).ge,
    (measurePreserving_frameEquiv.lintegral_comp (by fun_prop)).trans
      (ofReal_integral_eq_lintegral_ofReal i (.of_forall
    fun _ ↦ by positivity)).symm, j, hb, b2, b8, b3, b9]
    simp (disch := positivity) only [← pow_mul, ← pow_add, ← pow_succ', ← ofReal_mul, ← ofReal_pow]
    gcongr; lia)
  have continuousY := fx ▸ hY.continuous_convolve (isIdempotentKernel_psiInFrame hg).integrable
  have r {y} (s : 𝔰.besselGraph) (h : ‖(x⁻¹ * (s.val.1 * y)).val.val‖ ≤ b * 2) : besselSize y + 1 ≤
    R := by
    grw [← besselSize_besselS_mul (besselGraph_fst_mem_besselS s), besselSize_le_norm_mul x, hR, h,
      add_one_le_two_mul, b3, b3]
    · ring_nf!
      bound
    · bound
  have hB {g} (h : g ∈ B) : ‖g.val.val‖ ≤ 16 := by grw [norm_le_insert' _ 1, h.out]; bound
  have proper : IsProperMap (MonoidHom.id 𝔰.G₁) := GRH.IsProperMap.monoidHom_id
  have finiteBall : (volume : Measure 𝔰.G₁) B ≠ ⊤ :=
    measure_ball_ne_top_of_isProperMap volume proper 1
  have w : C / volume B * volume B = C :=
    ENNReal.div_mul_cancel (measure_sublevel_ne_zero _) finiteBall
  let μ := (C / volume B * (.ofReal (b ^ n) * ‖Y x‖ₑ)) • volume.withDensity (ω M)
  have decay : ∫⁻ g : 𝔰.G₁, ω M g ≤ C * volume B := by
    simpa [ω, C] using lintegral_decay_le (volume : Measure 𝔰.G₁) proper
      (show 8 * card 𝔰.BesselIndex ^ 2 < M from by simp [M]) (1 : 𝔰.G₁)
  have m : μ univ ≤ .ofReal (b ^ n) * ‖Y x‖ₑ * (C * C) := by
    simp only [μ, _root_.smul_apply, withDensity_apply _ MeasurableSet.univ,
      Measure.restrict_univ, smul_eq_mul]
    calc
      _ ≤ C / volume B * (.ofReal (b ^ n) * ‖Y x‖ₑ) * (C * volume B) :=
        mul_le_mul' le_rfl decay
      _ = .ofReal (b ^ n) * ‖Y x‖ₑ * (C * (C / volume B * volume B)) := by ac_rfl
      _ = _ := by rw [w]
  have S (y : 𝔰.G₁) (O : Set 𝔰.G₁) (o : {g | besselSize (y * g) ≤ R} ⊆ O) : Φ y ≤ μ O := by
    have scalar : μ O = C / volume B * (.ofReal (b ^ n) * ‖Y x‖ₑ) *
        (volume.withDensity (ω M)) O := by rfl
    rw [scalar]
    grw [← z y, mul_right_comm, ← lintegral_const_mul _ (by fun_prop)]
    simp_rw [Φ, φ, ω, a]
    gcongr with s
    set t := x⁻¹ * _
    grw [← withDensity_apply_le, ← lintegral_mono_set (s := (t * ·) ⁻¹' B) fun g h ↦ o ((r s (by
      grw [← mul_assoc _ y, ← mul_assoc, hB h.out]; bound)).trans' (by simp)),
      ← setLIntegral_mono (by fun_prop) fun g h ↦ ?_, setLIntegral_const, measure_preimage_mul,
      mul_left_comm, w, ← ofReal_mul, ← mul_pow, div_mul_cancel₀, pow_mul, sq, ofReal_mul] <;>
      (try positivity); grw [div_div, ← hB h.out, ← U.norm_inv t, ← norm_mul_le] <;> simp
  let normTerm (t : 𝔰.G₁) := ‖(l.formalDegree * l.psiInFrame t⁻¹ : ℂ) • Y (x * t)‖ₑ
  let squareBound (t : 𝔰.G₁) := .ofReal l.formalDegree ^ 2 * (‖Y (x * t)‖ₑ ^ 2 * φ t)
  have pointwise (t : 𝔰.G₁) : normTerm t ^ 2 ≤ φ t * squareBound t := by
    dsimp only [normTerm, squareBound]
    grw [eNorm_smul, ← ofReal_norm, norm_mul, k zero_le, U.norm_inv]
    simp [abs_of_nonneg, φ, ω, d.le]
    ring_nf
    rfl
  let Q := ∫⁻ y, ‖Y y‖ₑ ^ 2 ∂besselQuotMeasure
  have h5 : ‖Y x‖ₑ ≤ .ofReal (b ^ n) * .ofReal l.formalDegree ^ 2 *
      (∫⁻ t, φ t) * (C * C) * Q :=
    peak_norm_le hY continuousY fx h0 φ (by fun_prop) μ C m (fun y ↦ S y univ le_top) pointwise
  have peak_ne : ‖Y x‖ₑ ≠ 0 := eNorm_ne_zero.2 h0
  have iY : Integrable Y besselQuotMeasure := ⟨by fun_prop, (lintegral_mono hS).trans_lt
    (lintegral_unfold_besselGraphMeasure (‖l.psiInFrame ·‖ₑ) (by fun_prop) ▸
    ((integrable_const_mul_iff (by
    simp [d.ne']) _).1 (isIdempotentKernel_psiInFrame hg).integrable).2)⟩
  have Q_finite : Q ≠ ∞ := (lintegral_enorm_sq iY hY.memLp_top).trans_ne ofReal_ne_top
  have Q_nonzero : Q ≠ 0 := fun h ↦
    peak_ne (le_antisymm (by simpa only [h, mul_zero] using h5) bot_le)
  have Q_pos : 0 < Q.toReal := toReal_pos Q_nonzero Q_finite
  obtain ⟨c, hc⟩ : ∃ c : ℝ, ‖c‖ₑ ^ 2 * Q = card I := ⟨√(card I / Q.toReal), by
    rw [← ofReal_norm, ← ofReal_pow (norm_nonneg _), Real.norm_eq_abs, sq_abs,
      Real.sq_sqrt (by positivity), ofReal_div_of_pos Q_pos, ofReal_natCast,
      ofReal_toReal Q_finite, ENNReal.div_mul_cancel Q_nonzero Q_finite]⟩
  let χ t := 0 ⊔ 1 ⊓ (R - t); let F : C(_, _) := .mk (c • Y ·)
  let V : C(_, _) := .mk fun y ↦ χ (besselSize y) • F y
  have v {y} : ‖V y‖ₑ ≤ ‖F y‖ₑ ∧ ‖(χ (besselSize y) - 1) • F y‖ₑ ≤ ‖F y‖ₑ := by
    simp [V, χ, norm_smul, eNorm_le_iff_norm_le, mul_le_of_le_one_left, abs_le]
  have nF : (∫⁻ y, ‖F y‖ₑ ^ 2 ∂besselQuotMeasure) = card I := by
    simp only [F, ContinuousMap.coe_mk, eNorm_smul, mul_pow]
    rw [lintegral_const_mul' _ _ (pow_ne_top eNorm_lt_top.ne)]
    exact hc
  have G (y : 𝔰.G₁) :
      (if F y = V y then 1 else .ofReal (b ^ (3 * 𝔰.r ^ 3 * f))) * ‖F y‖ₑ ≤ ‖c‖ₑ * Φ y := by
    dsimp [F, Φ, φ, ω]; grw [eNorm_smul, mul_left_comm, hS, lintegral_const_mul_le]; gcongr with s
    grw [← ofReal_norm]
    split
    · grw [k zero_le]
      simp
    · grw [← ofReal_mul (by bound), k hf, pow_add, mul_left_comm, ← mul_pow, ← mul_div_assoc,
        div_le_one_of_le₀ (le_of_not_ge
          (mt (r s) (‹¬_› <| by simp [inf_of_le_left, F, V, χ, le_sub_iff_add_le', ·])))] <;> simp
  have Z : (‖c‖ₑ • μ) univ * (∫⁻ y, ‖c‖ₑ * Φ y ∂besselQuotMeasure) ≤
      .ofReal (b ^ (2 * 𝔰.r ^ 3)) * card I := by
    have unfolded : (∫⁻ y, Φ y ∂besselQuotMeasure) = ∫⁻ t, φ t :=
      (lintegral_unfold_besselGraphMeasure (x := x⁻¹) φ (by fun_prop)).symm
    simp only [_root_.smul_apply, smul_eq_mul]
    rw [lintegral_const_mul' _ _ eNorm_lt_top.ne, unfolded]
    grw [m, h5]
    calc
      _ = (‖c‖ₑ ^ 2 * Q) *
          (.ofReal (b ^ n) * (.ofReal l.formalDegree * (∫⁻ t, φ t) * (C * C))) ^ 2 := by ring
      _ ≤ (card I : ENNReal) * (.ofReal b ^ (n + 99 * 𝔰.r ^ 2)) ^ 2 := by
        rw [hc, pow_add, ← ofReal_pow (by positivity)]
        gcongr
      _ ≤ _ := by
        rw [mul_comm, ← pow_mul, mul_comm _ 2, ← ofReal_pow (by positivity)]
        gcongr
  have phi_invariant (s : 𝔰.G₁) (hs : s ∈ besselU) (y : 𝔰.G₁) : Φ (s * y) = Φ y := by
    let shift : 𝔰.besselGraph := 𝔰.besselGraphChart (⟨s, hs⟩, 1)
    let integrand (t : 𝔰.besselGraph) := φ (x⁻¹ * (t.val.1 * y))
    have shifted := (𝔰.measurePreserving_besselGraph_mul_right shift).lintegral_comp
      (f := integrand) (by fun_prop)
    have fixed (t : 𝔰.besselGraph) : φ (x⁻¹ * (t.val.1 * (s * y))) = integrand (t * shift) := by
      simp [integrand, shift, mul_assoc]
    exact (lintegral_congr fixed).trans shifted
  refine ⟨F, V, by simpa [F, funext_iff, convolve, smul_comm _ c, integral_smul]
    using congr(c • $fx), ?_, iY.smul c, nF, by grw [v.1, nF], by simp +contextual [V, χ, R,
    le_of_lt], ?_, (‖c‖ₑ * Φ ·), ‖c‖ₑ • μ, by fun_prop,
    fun s h y ↦ congrArg (‖c‖ₑ * ·) (phi_invariant s h y),
    (·.rec G (by grw [v.1, G ·])),
    (by simp only [ge_iff_le, _root_.smul_apply, smul_eq_mul]; grw [← S · _ .rfl]),
    ⟨by simp only [_root_.smul_apply, smul_eq_mul]; grw [m]; finiteness⟩, Z⟩
  · rintro ⟨⟩ <;> use ⟨by fun_prop, hY.bounded.imp' _ fun _ k y ↦ .trans (b := ‖F y‖)
      (by simp [← eNorm_le_iff_norm_le, v]) (by erw [norm_smul]; grw [k])⟩ <;> simp +contextual [F,
      V, besselSize_besselS_mul ∘ mem_unitriGroup_of_mem_besselU, besselSize_besselS_mul
      (mem_unitriGroup_of_mem_floorGroup (toBesselH_mem _)), hY.map_U, hY.map_H, smul_comm (wave _)]
  · grw [← ENNReal.mul_le_mul_iff_right (a := .ofReal (b ^ (3 * 𝔰.r ^ 3 * f)) ^ 2), ← mul_assoc,
      ← mul_pow, ← ofReal_mul, ← @ofReal_pow (_ * _), ← Z.trans (mul_le_mul' ?_ le_rfl),
      lintegral_const_mul_le, ← lintegral_const_mul _ (by fun_prop), lintegral_mono fun y ↦ ?_] <;>
      try finiteness
    · simp only [_root_.smul_apply, smul_eq_mul]
      grw [← S y univ le_top, ← sq, ← G]
      split
      · simp [*]
      · grw [← mul_pow, ← v.2, sub_smul, one_smul]
        rfl
    · gcongr
      simp only [inv_pow, fieldLe, ← pow_mul, ← pow_add]
      gcongr
      nlinarith [NeZero.pos f]

end GRH
