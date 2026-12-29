/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Luke Sernau, Anthropic contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import LeanPool.GeneralizedRiemannHypothesis.Lib.SiegelWeil.StrongApproximation.EqualRankConstant
public import LeanPool.GeneralizedRiemannHypothesis.Lib.Weil.DualPair.ThetaIntegralLaws

-- Adapted for Lean Pool from lsernau/grh-lean, compact edition (72fead1).

/-! Part of: Schrödinger and mixed models of the Weil representation; action of parabolic subgroups
(known result; see Lib.Weil.MixedModel.ZeroTermLaw).

Part of: Tower property: constant term of a theta lift along an isotropic line (known result; see
Lib.SiegelWeil.Tower.LargeSideConstantTerm).

Part of: Singular forms are governed by their coefficients at unimodular indices (known result; see
Lib.SiegelWeil.SingularForms.SingularForms).

This file: Archimedean Tate integral of slices of a rapid datum converges and is rapid. Mixed-model
slice of a Schwartz-Bruhat datum as partial Fourier transform at places S. Finite slices of standard
framed data along an isotropic subspace. Unit law of a tame character;
idele of inverse uniformisers and its modulus. Fourier coefficient as functional of local datum,
laws under shears and centre. -/

@[expose] public section

namespace GRH

open ENNReal Fintype IntegralFrame G stdLattice MatMul Matrix MeasureTheory SemilocalField Space
  Splitting

variable {E} [Field E] [CMType E] [WeilData E] {n n' r r'} [Fintype n] [Fintype n'] [Fintype r]
  [Fintype r'] {s s' t t'} {W : Space E n s} {W' : Space E n' s'} {V : Space E r t}
  {V' : Space E r' t'} (A : W'.Splitting W Unit) (X :
  V'.Splitting V Unit) [IsBaseAdapted A] [IsBaseAdapted X] (μ : NumberField.InfinitePlace E → ℤ)

/-- The integrand of the cone integral at (k, t): ∏(t_x/|t_x|)^(2μ(x)) · (∏|t_x|²)^σ times the
real slice `lineTermReal` at t of v moved by the real part of k. -/
noncomputable def coneIntegrand β (σ : ℝ) v (p : maxCompact E t' × (_ → ℂ)ˣ) :=
    ((∏ x, (p.2.val x / ‖p.2.val x‖) ^ (2 * μ x)) * (ideleAbs (p.2.map (.inl ..)) ^ σ :)) •
        lineTermReal
  A X β p.2 (realPairWeil ((card n' / 2 :) + (-μ) ·) 0 (1, p.1.val.1) v)

private lemma continuous_coneIntegrand β {σ : ℝ} (nonnegative : 0 ≤ σ) v :
    Continuous (coneIntegrand A X μ β σ v) := by
  have coordinates := continuous_pi_iff.1
    ((@Units.continuous_val (NumberField.InfinitePlace E → ℂ)).snd' (X := maxCompact E t'))
  unfold coneIntegrand lineTermReal IsAdapted.mixedModel ideleAbs
  dsimp
  fun_prop (disch := first | exact nonnegative | simp)

private lemma continuous_pairHom_at {E : Type} [Field E] [CMType E] {n n' : Type}
    [Fintype n] [Fintype n'] (s : n → ℤˣ) (s' : n' → ℤˣ) (w : NumberField.InfinitePlace E) :
    Continuous fun k : maxCompact E s' ↦ pairHom s' s (1, k.val.1 w) := by
  rw [continuous_U_iff_matrix]
  simp only [pairHom, U.val_kron_apply_coe]
  fun_prop [kroneckerMap]

open Real in
private lemma cone_coordinate_bound {σ : ℝ} (positive : 0 < σ) :
    ∃ (C : ℝ) (m : ℕ), 0 ≤ C ∧ ∀ y : ℝ, 0 < y →
      (y ^ 2) ^ σ * (1 + Real.log y ^ 2) ≤ C * (1 + y) ^ m := by
  let k := 2 * ⌈σ⌉₊
  refine ⟨1 + σ⁻¹ ^ 2, k + 2, by positivity, fun y hy ↦ ?_⟩
  have unit : (1 : ℝ) ≤ 1 + y := by linarith
  have power : (y ^ 2) ^ σ ≤ (1 + y) ^ k := by
    grw [show y ≤ 1 + y by linarith, pow_mul, ← Real.rpow_natCast _ ⌈σ⌉₊]
    exact rpow_le_rpow_of_exponent_le (one_le_pow₀ unit) (Nat.le_ceil σ)
  have logarithm : (y ^ 2) ^ σ * Real.log y ^ 2 ≤ σ⁻¹ ^ 2 + (1 + y) ^ k * y ^ 2 := by
    obtain low | high := le_total y 1
    · have small : |Real.log y * y ^ σ| ≤ σ⁻¹ := by
        simpa using (abs_log_mul_self_rpow_lt y σ hy low positive).le
      calc
        _ = |Real.log y * y ^ σ| ^ 2 := by
          rw [sq_abs, mul_pow, mul_comm, ← rpow_pow_comm hy.le]
        _ ≤ _ := le_add_of_le_of_nonneg (by gcongr) (by positivity)
    · refine le_add_of_nonneg_of_le (by positivity) ?_
      gcongr
      exacts [log_nonneg high, log_le_self hy.le]
  calc
    _ ≤ σ⁻¹ ^ 2 * 1 + (1 + y) ^ k * (1 + y ^ 2) := by linarith [power, logarithm]
    _ ≤ σ⁻¹ ^ 2 * (1 + y) ^ (k + 2) + (1 + y) ^ k * (1 + y) ^ 2 := by
      gcongr
      exacts [one_le_pow₀ unit, by nlinarith]
    _ = (1 + σ⁻¹ ^ 2) * (1 + y) ^ (k + 2) := by ring

open Real in
private lemma cone_idele_bound {I : Type} [Fintype I] {σ : ℝ} (positive : 0 < σ) :
    ∃ (C : ℝ) (m : ℕ), 0 ≤ C ∧ ∀ a : (I → ℂ)ˣ,
      (∏ w, ‖a.val w‖ ^ 2) ^ σ ≤
        (1 + ‖a.val‖) ^ m * (C * ∏ w, (1 + Real.log ‖a.val w‖ ^ 2)⁻¹) := by
  obtain ⟨C, m, nonnegative, logarithm⟩ := cone_coordinate_bound positive
  refine ⟨C ^ Fintype.card I, m * Fintype.card I, by positivity, fun a ↦ ?_⟩
  have coordinate (w : I) :
      (‖a.val w‖ ^ 2) ^ σ ≤ (1 + ‖a.val‖) ^ m * C * (1 + log ‖a.val w‖ ^ 2)⁻¹ := by
    rw [le_mul_inv_iff₀ (by positivity)]
    grw [logarithm _ (norm_pos_iff.2 (piUnits_val_apply_ne_zero a w)), norm_le_pi_norm, mul_comm]
  rw [← finsetProd_rpow _ _ (by simp) σ]
  calc
    _ ≤ ∏ w, (1 + ‖a.val‖) ^ m * C * (1 + log ‖a.val w‖ ^ 2)⁻¹ := by
      gcongr with w
      exact coordinate w
    _ = _ := by rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, mul_pow,
        ← pow_mul, mul_assoc]

open Real Norms.Operator in
/-- For adapted splittings A, X along isotropic lines, σ ≥ 1 and a rapid real datum v, the
integrand F of the cone integral is integrable, its integral is rapid, and for each N the
N-th moments of F are dominated by an integrable function. -/
lemma integrable_coneIntegrand β {σ} (h : 1 ≤ σ) {v} (hv : IsRapidDatum v) :
    let F := coneIntegrand A X μ β σ v; let ν := Measure.haar.prod .haar; Integrable F ν ∧
                IsRapidDatum (integral ν F) ∧ ∀ N, ∃ φ : _ → ℝ, Integrable φ ν ∧ ∀ p,
        weightedNorm N (F p) ≤ ‖φ p‖ₑ := by
  refine and_rotate.1 ⟨?domination, isRapidDatum_integral
    (continuous_coneIntegrand A X μ β (zero_le_one.trans h) v).aestronglyMeasurable
    (?domination · |>.elim fun _ ⟨i, bound⟩ ↦ (i.2.trans_le' (lintegral_mono bound)).ne)⟩
  intro N
  obtain ⟨C, m, nonnegative, scalarBound⟩ :=
    cone_idele_bound (I := NumberField.InfinitePlace E) (zero_lt_one.trans_le h)
  let mixed := (tsum_lineTerm A X β).2.choose_spec.choose_spec.2.1.mixedModel
  obtain ⟨B, finite, sliceBound⟩ := mixed.exists_weightedNorm_slice_le N m
  let L (a : (NumberField.InfinitePlace E → ℂ)ˣ) := C * ∏ w, (1 + log ‖a.val w‖ ^ 2)⁻¹
  let u (k : maxCompact E t') : USign (realSigns E (homSigns s' t')) :=
    pairHomInf ((1 : GInf E s'), k.val.1)
  let χ (k : maxCompact E t') : ℂ :=
    ∏ w, (k.val.1 w).val.val.det ^ ((card n' / 2 : ℤ) + -μ w)
  let K (k : maxCompact E t') := B * (‖χ k‖ₑ * (‖realMultiplier (u k)‖ₑ *
    ((1 + ‖(u k).val.val‖ₑ) ^ (N + m) * weightedNorm (N + m) (vacVector : PairFock E s' t') *
      weightedNorm (N + m) v)))
  have finiteK (k) : K k ≠ ⊤ := by
    have vacuumFinite := (isRapidDatum_vacVector (ε := realSigns E (homSigns s' t'))) (N + m)
    simp [K, finite, hv (N + m), vacuumFinite, mul_eq_top]
  have compactBound : Continuous (fun k ↦ (K k).toReal) := by
    have pair_continuous w := continuous_pairHom_at (E := E) s' t' w
    simp only [realMultiplier, pairHomInf, MonoidHom.coe_comp, Function.comp_apply,
      val_blockU_apply_coe, MonoidHom.pi_apply, MonoidHom.coe_prodMap, Pi.coe_evalMonoidHom,
      Prod.map_apply, Function.eval, Pi.one_apply, principalMinor_blockDiagonal, map_prod,
      toReal_mul, toReal_eNorm, norm_prod, norm_zpow, U.norm_det, _root_.one_zpow,
      Finset.prod_const_one, RCLike.norm_conj, toReal_pow, ne_eq, one_ne_top, not_false_eq_true,
      eNorm_ne_top, toReal_add, toReal_one, one_mul, K, χ, u]
    fun_prop [kroneckerMap]
  refine ⟨fun p ↦ (K p.1).toReal * L p.2, (integrable_of_compactSpace compactBound).mul_prod
    (integrable_prod_inv_one_add_log_sq.const_mul C), fun ⟨k, a⟩ ↦ ?_⟩
  have scalar : ‖(ideleAbs (a.map (.inl ..)) ^ σ : ℝ)‖ₑ ≤
      (1 + ‖a.val‖ₑ) ^ m * ‖L a‖ₑ := by
    have idele : ideleAbs (a.map (.inl ..)) = ∏ w, ‖a.val w‖ ^ 2 := by simp [ideleAbs]
    have scalarNonnegative : 0 ≤ (ideleAbs (a.map (.inl ..)) ^ σ : ℝ) :=
      rpow_nonneg ideleAbs_nonneg_and_ne_zero.1 _
    have logarithmNonnegative : 0 ≤ L a := by dsimp [L]; positivity
    rw [← ofReal_norm, Real.norm_of_nonneg scalarNonnegative, ← ofReal_norm (L a),
      Real.norm_of_nonneg logarithmNonnegative, ← ofReal_norm a.val, ← ENNReal.ofReal_one,
      ← ENNReal.ofReal_add zero_le_one (norm_nonneg _), ← ENNReal.ofReal_pow (by positivity),
      ← ENNReal.ofReal_mul (by positivity), idele]
    exact ENNReal.ofReal_le_ofReal (scalarBound a)
  have bound (a : (NumberField.InfinitePlace E → ℂ)ˣ) v :
      (1 + ‖a.val‖ₑ) ^ m * weightedNorm N (lineTermReal A X β a v) ≤
        B * weightedNorm (N + m) v := by
    unfold lineTermReal
    have normBound : ‖a.val‖ₑ ≤ ‖(fun p : NumberField.InfinitePlace E ×
        ((Unit × (n ⊕ Unit) ⊕ r × Unit) ⊕ Unit × Unit) ↦
        a.val p.1 * p.2.isRight.toNat)‖ₑ :=
      eNorm_le_iff_norm_le.mpr ((pi_norm_le_iff_of_nonneg (by positivity)).2
        fun w ↦ by
          let j : (Unit × (n ⊕ Unit) ⊕ r × Unit) ⊕ Unit × Unit := .inr ((), ())
          simpa [j] using (norm_le_pi_norm (fun p : NumberField.InfinitePlace E ×
            ((Unit × (n ⊕ Unit) ⊕ r × Unit) ⊕ Unit × Unit) ↦
            a.val p.1 * p.2.isRight.toNat) (w, j)))
    grw [normBound]
    exact sliceBound _ _
  have phase : ‖(∏ w, (a.val w / ‖a.val w‖) ^ (2 * μ w) : ℂ)‖ₑ = 1 := by
    have quotients (w : NumberField.InfinitePlace E) : ‖a.val w / (‖a.val w‖ : ℂ)‖ = 1 := by
      rw [norm_div, Complex.norm_of_nonneg (norm_nonneg (a.val w)),
        div_self (norm_ne_zero_iff.2 (piUnits_val_apply_ne_zero a w))]
    rw [← ofReal_norm, norm_prod]
    simp only [norm_zpow, quotients, _root_.one_zpow, Finset.prod_const_one, ENNReal.ofReal_one]
  have realNorm (x : ℝ) : ‖(x : ℂ)‖ₑ = ‖x‖ₑ := by
    simpa only [ofReal_norm] using congrArg ENNReal.ofReal (Complex.norm_real x)
  simp only [coneIntegrand, weightedNorm_smul, eNorm_mul, phase, one_mul, realNorm]
  grw [scalar, mul_right_comm, bound, realPairWeil_apply_apply, weightedNorm_smul,
    weightedNorm_realWeil_le]
  rw [Real.eNorm_toReal (finiteK k)]
  simp [K, χ, u, mul_assoc]


variable {F : Type} [V : SemilocalField F] {S : Set (FinPlace E)} {π : 𝔸f E →+* F} {p : Type} {T :
  Space E r t}

section

attribute [-simp] Prod.smul_snd

/-- The additive character y ↦ ψ_f(jααBarσ(y)) of F, σ a chosen section of π onto the adeles
supported on S. -/
noncomputable def ReadsAt.ψ (h : ReadsAt S π) := (psi₀ E).compAddMonoidHom h.exists_section.2.choose

lemma ReadsAt.psi_apply (h : ReadsAt S π) z : h.ψ (π z) =
  psi₀ E (idem S * z) := congr(psi₀ E $(by grind))

lemma ReadsAt.hasIntegralConductor_psi (h : ReadsAt S π) :
  HasIntegralConductor h.ψ := have ⟨c, e, _⟩ := h.exists_section.2.choose_spec;
      ⟨continuous_psi₀.comp c, by
    simp only [Function.Surjective.forall (⟨_, e ·⟩), h.mem_iff, ← map_mul, psi_apply]
    use fun x ↦ .trans ⟨by simp_all [mul_assoc, mul_mem], by grind [idem_mul_self]⟩
      (forall_psi₀_mul_eq_one_iff _)⟩

omit [WeilData E] in
private lemma ReadsAt.measurePreserving_compLeft [Fintype p] (h : ReadsAt S π) :
    MeasurePreserving (fun (x : p → 𝔸f E) i ↦ π (x i))
      ((latticeMeasure E p).restrict (integralBox p Sᶜ)) volume := by
  obtain ⟨_, sectionMap, _, projection, integral⟩ := h.exists_section
  have measurable : Measurable (fun (x : p → 𝔸f E) i ↦ π (x i)) := by fun_prop
  refine ⟨measurable, ?_⟩
  simpa [volume_O, volume_pi] using! (map_restrict_addHaar_eq (latticeMeasure E p) volume
    (.compLeft π p) measurable isOpen_integralBox.measurableSet
    (⟨sectionMap ∘ ·, by simp [mem_integralBox, idem_compl, sub_mul, ← integral,
      projection, funext_iff]⟩)
    (.univ_pi fun _ ↦ isCompact_O.measurableSet) (.trans (by simp [Set.ext_iff, h.mem_iff]; tauto)
      integralBox_compl_inter)).1

open scoped Classical in
/-- Suppose that at the points with coordinates `(π x, z, y)` in the frame `D.frameAt 1 u` a
continuous function `Φ` is the product of the `f i (z i)`, cut off to `O`, times `Ψ y`. Then the
partial Fourier integral `sliceDatum` of `Φ` at the finite part of `x` is the product of the Fourier
integrals of the `f i` over `O` times `Ψ`. -/
private lemma ReadsAt.sliceDatum_eq_prod_setIntegral_smul [Fintype p] (h : ReadsAt S π)
    {D : (W'.hom V').Splitting (W.hom T) p} {u : GL p (𝔸 E)} {Φ : Matrix r' n' F → ℂ}
    (hΦ_cont : Continuous Φ) (x : p → 𝔸 E) {Ψ : Matrix r n F → ℂ} (f : p → F → ℂ)
    (h_prod : ∀ (y : Matrix r n F) (z : p → F),
      Φ (vecToMat ((D.frameAt 1 u).map (fun a : 𝔸 E ↦ π a.2) *ᵥ
          ((fun a : 𝔸 E ↦ π a.2) ∘ x ⊕ᵥ z ⊕ᵥ matToVec y))) =
        (∏ i : p, if z i ∈ O then f i (z i) else 0) * Ψ y) :
    D.sliceDatum S 1 u (fun y : r' × n' → 𝔸f E ↦ Φ ((vecToMat y).map π))
        (fun i : p ↦ (x i).2) =
      (∏ i : p, ∫ t : F in V.O, h.ψ (π (Star.star (x i).2) * t) * f i t) •
        fun y : r × n → 𝔸f E ↦ Ψ ((vecToMat y).map π) := by
  funext y
  let c : p → F := fun i ↦ π (Star.star (x i).2)
  let g : (p → F) → ℂ := fun z ↦ (∏ i, h.ψ (c i * z i)) *
    Φ (vecToMat ((D.frameAt 1 u).map (fun a : 𝔸 E ↦ π a.2) *ᵥ
      ((fun a : 𝔸 E ↦ π a.2) ∘ x ⊕ᵥ z ⊕ᵥ matToVec ((vecToMat y).map π))))
  have hg : Continuous g := by
    have hψ_cont : Continuous h.ψ := h.hasIntegralConductor_psi.1
    simp only [g, vecToMat, mulVec, dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
    fun_prop
  have hψ_sum (z : p → F) : h.ψ (∑ i, z i) = ∏ i, h.ψ (z i) :=
    map_prod h.ψ.toMonoidHom (fun i ↦ Multiplicative.ofAdd (z i)) Finset.univ
  have h_factor (z : p → F) : g z = (∏ i, Set.indicator (V.O : Set F)
      (fun t ↦ h.ψ (c i * t) * f i t) (z i)) * Ψ ((vecToMat y).map π) := by
    simp [g, h_prod, Set.indicator_apply, ← mul_assoc, ← Finset.prod_mul_distrib]
  -- the integrand of `sliceDatum` is `g ∘ π`; by `h_prod`, `g` factors over the coordinates
  calc D.sliceDatum S 1 u (fun y ↦ Φ ((vecToMat y).map π)) (fun i ↦ (x i).2) y
      = ∫ b : p → 𝔸f E in (integralBox p Sᶜ : Set (p → 𝔸f E)),
          g (π ∘ b) ∂latticeMeasure E p := by
        simp [g, c, sliceDatum, finFrameVector, ← h.psi_apply, ↓dotProduct_smul, vecToMat,
          Matrix.map, dotProduct, mulVec, hψ_sum, matToVec]
    _ = ∫ z, g z := h.measurePreserving_compLeft.hasLaw.integral_comp hg.aestronglyMeasurable
    _ = (∏ i, ∫ t : F in V.O, h.ψ (c i * t) * f i t) * Ψ ((vecToMat y).map π) := by
      simp only [h_factor, integral_mul_const, integral_fintype_prod_volume_eq_prod,
        integral_indicator isCompact_O.measurableSet]

/-- Let 1 be adapted to u, Φ Schwartz–Bruhat with Φ(lu*⁻¹x + kuz + ιy) = ∏1_O f_i(z_i)·Ψ(y). The
slice of v ⊗ Φ at u*⁻¹κx is 0 unless x is integral off S ∪ SBar; then it is
c∏∫_O ψ(xBar_i t)f_i(t)dt·(real slice) ⊗ Ψ, with c = `vacuumFactor`. -/
lemma mixedTerm_localDatum [Fintype p] (h : ReadsAt S π) {D : (W'.hom V').Splitting _ p} {u} (hu :
  D.IsAdapted 1 u) {Φ U} (k : Φ ∈ schwartzBruhat U) x v {Ψ} (f : _ → _ → _) (H : ∀ y z, Φ (vecToMat
  ((D.frameAt 1 u).map (π ·.2) *ᵥ ((π ·.2) ∘ x ⊕ᵥ z ⊕ᵥ matToVec y))) = (∏ i, ite (z i ∈ O) (f i
  (z i)) 0) * Ψ y) : D.mixedTerm (u⁻¹.valᴴ *ᵥ WeilData.scaleIdele E • x) (localDatum _ _ v Φ h) =
  (ite
  (∀ i, idem S.conjClosureᶜ * (x i).2 ∈ Ô E) (vacuumFactor hu).val 0 * ∏ i, ∫ t in V.O, h.ψ (π (star
  (x i).2) * t) * f i t) • localDatum W T (hu.mixedModel.slice (fun p ↦ (x p.2).1 p.1) v) Ψ h := by
  have evaluated := h.sliceDatum_eq_prod_setIntegral_smul k.1.continuous x f H
  rw [mixedTerm_integrated hu, projReal_of_mem_finitePart (name_mem_finitePart ..), ← map_smul,
    mul_smul, smul_name]
  congr!
  · simp [realCoord, Units.smul_def]
  refine .trans (by aesop)
    ((hu.omega_name_of_isMixedLaw isMixedLaw_mixedTerm _ _ h.disjoint_star
        (h.isSchwartzBruhat k)).trans ?_)
  rw [projOn_vacElem, hu.mixedTerm_omega_vacElem.choose_spec.2, map_smul, evaluated]; rcongr
  split <;> simp_all [vacuumFn, finVec, ← conjTranspose_mul, vacuumFactor]



/-- For an adapted splitting A, the images under π of the finite parts of the adelic frame (k,
ι, l) and its dual frame, as mutually inverse integral matrices over F. -/
noncomputable def adaptedFrame (h : ReadsAt S π) (A : W'.Splitting W r') [k : IsBaseAdapted A] :
    IntegralFrame F n' n r' where
  K := A.kAdelic.map (π.comp (.snd ..))
  L := A.lAdelic.map (π.comp (.snd ..))
  I := A.iAdelic.map (π.comp (.snd ..))
  K' := A.kCoord.map (π.comp (.snd ..))
  L' := A.lCoord.map (π.comp (.snd ..))
  I' := A.iCoord.map (π.comp (.snd ..))
  spec := by
    simp +arith only [RingHom.coe_comp, RingHom.coe_snd, fromCols_mul_fromRows, ← add_assoc,
      card_sum, A.card_eq, ↓mul_eq_one_comm_of_card_eq _ n', and_self]
    obtain ⟨-, integral⟩ := k.isOrthoIntegral
    refine ⟨?_, ?_, ?_⟩
    · simp_all [IsIntMatrix, h.mem_iff, mul_mem]
    · simp_all [IsIntMatrix, h.mem_iff, mul_mem, kCoord, iCoord, lCoord, star_mem_Ô, stdForm]
    · let hom := π.comp (RingHom.snd (NumberField.InfinitePlace E → ℂ) (𝔸f E))
      have identity := congrArg hom.mapMatrix A.sum_frame_mul_coord_eq_one
      rw [map_add, map_add, RingHom.mapMatrix_apply, RingHom.mapMatrix_apply,
        RingHom.mapMatrix_apply, RingHom.mapMatrix_apply] at identity
      rw [Matrix.map_one hom (map_zero hom) (map_one hom)] at identity
      simp only [Matrix.map_mul] at identity
      simpa only [hom, RingHom.coe_comp, RingHom.coe_snd] using identity


end

/-- Let D be adapted, y = x_f, Φ Schwartz–Bruhat, Φ(w) = 1_O(w)G(wk | wι) whenever wk = πy. The
slice of v ⊗ Φ at κx vanishes unless y is integral; then, with c = `vacuumFactor`,
it is c·(real slice of v) ⊗ (z ↦
1_O(z)G(πy | z)). -/
lemma ReadsAt.sourceTerm_localDatum {E} [Field E] [CMType E] [WeilData E] {n a b m} [Fintype n]
  [Fintype a] [Fintype b] [Fintype m] {s t r} {X : Space E m r} {W₁ : Space E n s} (D :
  X.Splitting W₁ b) (V : Space E a t) {F} [SemilocalField F] {S} {π : 𝔸f E →+* F} (h : ReadsAt S π)
  [IsBaseAdapted D] {G Φ U} (k : Φ ∈ schwartzBruhat U) x v : let y := x.map (RingHom.snd ..)
  (∀ w : Matrix .., w * (adaptedFrame h D).K = y.map π → Φ w = (adaptedFrame h D).stdDatum G w) →
    D.sourceTerm V (WeilData.scaleIdele E • x) (localDatum X V v Φ h) = ite (IsIntMatrix (Ô E) y)
    (vacuumFactor (isAdapted_homSource D V)).val 0 • localDatum _ V (realSlice D V x
    v) (fun z ↦ ite (IsIntMatrix O z) (G (fromCols (y.map π) z)) 0) h := by
  intro y e
  set A := adaptedFrame h D
  erw [sourceTerm_eq_adapted_mixedTerm,
    mixedTerm_localDatum h (isAdapted_homSource ..) k _ v (fun i _ ↦ ite (π (matToVec y i) ∈ O) 1 0)
    fun w z ↦ .trans (b := Φ (y.map π * A.K' + vecToMat z * A.L' + w * A.I')) ?_ ?_] <;> congr
  · simp [↓integral_mul_const, volume_O, Measure.real, mul_add, h.ψ.map_add_eq_mul,
      h.hasIntegralConductor_psi.2, mem_Ô, by simpa using (@setIntegral_char F _ _ volume _
      O.toAddSubgroup _ _ _ isOpen_O ·), IsIntMatrix, h.mem_iff, prod_ite_zero, matToVec,
      y, ↓idem_mul_mem_Ô, ↓show ∀ x, π (Star.star x) ∈ O ↔ _ from h.star.mem_iff]; grind
  · ext; simp [frameAt_homSource, stdForm, entrywise, vecToMat, sum_prod_type, diagonal, A,
      adaptedFrame, y, matToVec,
      apply_ite, mul_comm, add_comm]
  · simp [e, stdDatum, blocks_spec, ↓mul_fromCols, forall_and, prod_ite_zero, fun z ↦
    (⟨(·.mul A.spec.1), (by simpa [-mul_fromCols, A.spec] using IsIntMatrix.mul · A.spec.2.1)⟩ :
    IsIntMatrix O z ↔ ∀ i : a, _)]
    split_ifs <;> tauto

variable {E : Type} [Field E] [CMType E] {μ : NumberField.InfinitePlace E → ℤ} (𝔠 :
  SplitTameChar E μ)

lemma SplitTameChar.invOnUnits_mul_div_star {u} (hu : u ∈ idelesUnitOff ∅) : invOnUnits 𝔠.χ
  (evalPlaces _ u) * 𝔠.ν.baseChange.finPart u / invOnUnits 𝔠.χ (evalPlaces _ (star u)) = 1 :=
  congr(_ * $(𝔠.nu_apply_of_integral _ ((coe_idelesUnitOff_empty.le hu).elim (mul_mem · <|
  star_mem_Ô ·))) / _).trans (by simp [coe_divStar, invOnUnits, isIntegralUnit_iff_v_eq_one,
  mem_idelesUnitOff.1 hu, mul_assoc, ← map_mul, ← star_mul, 𝔠.χ.apply_eq_zero_iff, IsUnit.map])

lemma exists_idele_star_eq_unif : ∃ c, (∀ v, star v ∉ 𝔠.S → c.val v = 1) ∧
    evalPlaces 𝔠.S (star c.val) =
  ϖ.val ∧ finIdeleAbs c⁻¹ = ∏ i : 𝔠.S, ↑i.val.q := by
  use star (∏ i : 𝔠.S, locIdele _ (uniformizer i)), ?_,
    funext (by simp_all [evalPlaces, Finset.prod_eq_single ·,
    eq_comm, ϖ]) <;> simp [← GRH.evalAt_apply, star_locIdele, norm_locField_eq_q_zpow]
  simp +contextual (disch := aesop)

variable {E n₀ a b m p : Type} [Field E] [CMType E] [WeilData E] [Fintype a] [Fintype m] {μ :
  NumberField.InfinitePlace E → ℤ} {𝔠 : SplitTameChar E μ} {r : m → ℤˣ} {X : Space E m r} {ρ M 𝒟}
  (h : IsEquivariantLift (b := b) 𝔠 X ρ M 𝒟) [Fintype p] [Fintype n₀] {s₀} {X₀ : Space E n₀ s₀}
  (H : X.Splitting X₀ p) (T : Matrix p p E)

include h

lemma IsEquivariantLift.centreCoeff_shear {Ψ} (hΨ : Ψ ∈ M) {ν} {c : Matrix m a (𝔸 E)} {k :
  Matrix a m (𝔸 E)} {B}
  (hν : let e : 𝔸 E := idemAdele 𝔠.S; mat ν = 1 + (e • (c * k) - star e • B)) (hc : k * c = 0) x :
  let Ψ' y := Ψ (y + (mat x⁻¹ * c).map (componentsAt 𝔠) * ((k * mat x).map (componentsAt 𝔠) * y))
  Ψ' ∈ M ∧ H.centreCoeff T (𝒟 Ψ') x = H.centreCoeff T (𝒟 Ψ) (ν⁻¹ * x) := by
  have e := by simpa [← mat_mul] using congr(x⁻¹.mat * $hν * x.mat)
  have ⟨_, i, o⟩ := (by
    simp +contextual only [_root_.GRH.Gf.atPlace, Prod.ext_iff, funext_iff, atPlaces, 𝔠.star_notMem,
        ← ext_iff, Units.ext_iff, Subtype.ext_iff, Matrix.add_apply, Matrix.one_apply,
        Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Prod.fst_add, Prod.fst_sub, Prod.fst_mul,
        zero_mul, Prod.fst_star, star_zero, sub_self, add_zero, mat_fst,
        mat_snd, Prod.snd_add, Prod.snd_sub, Prod.snd_mul, Prod.snd_star, Pi.one_apply,
        OneMemClass.coe_one, Units.val_one, one_classical, eq_self, and_true, Gf.mem_supportedOn,
        SetLike.mem_coe, MonoidHom.coe_comp, Function.comp_apply, Gf.subtype_apply,
        GeneralLinearGroup.val_map_apply, map_apply, evalAt_apply, not_false_eq_true,
        idem_of_notMem, finAdele_star_apply,
        map_zero, Matrix.mul_assoc, map_add, map_sub, map_mul,
        MonoidWithZeroHom.map_ite_one_zero, Pi.add_apply, evalPlaces_apply, Pi.sub_apply,
        Pi.mul_apply, Subtype.coe_prop, idem_of_mem, one_mul, SetLike.coe_mem, sub_zero,
        Subtype.forall, Prod.forall]
    bound : ∀ g, mat g = _ → g.2 = g ∧
    g.2 ∈ _root_.GRH.Gf.supportedOn m 𝔠.S ∧ (atPlaces _ g.2).val =
    Matrix.map (1 + x⁻¹.mat * c * (k * x.mat)) (componentsAt 𝔠)) _ e
  have := (h.law_on hΨ _ i).imp_right (· <| · * ν⁻¹ * x)
  erw [o, ← RingHom.map_det, det_one_add_mul_comm] at this
  simp_all [Matrix.map_add, centreCoeff, ← Matrix.mul_assoc, k.mul_assoc, ← mat_mul, ← mul_assoc]

/-- At each point x, Ψ ↦ (T-th Fourier coefficient of 𝒟Ψ) is a linear functional L on M. The shear
of Ψ by z along the frame k at x stays in M and multiplies LΨ by ψ(tr(T_S z)), T_S = T divided by
the idele `invDifferentIdele`, read at the ramified places S of 𝔠. -/
lemma IsEquivariantLift.exists_linear_centreCoeff x : ∃ L : _ →ₗ[ℂ] ℂ, ∀ Ψ ∈ M, L Ψ =
  H.centreCoeff T (𝒟 Ψ) x ∧ ∀ z, let Ψ' y := Ψ (y + (x⁻¹.mat * H.kAdelic).map (componentsAt 𝔠) * z *
    ((H.lCoord * x.mat).map (componentsAt 𝔠) * y))
  Ψ' ∈ M ∧ L Ψ' = 𝔠.readsAt.ψ (((invDifferentIdele E)⁻¹.val • T.map toAdele).map (componentsAt 𝔠) *
    z).trace • L Ψ := (LinearMap.exists_extend ⟨⟨fun Ψ : M ↦ H.centreCoeff T (𝒟 Ψ) x,
  fun a c ↦ by
  simpa using ((centreCoeff_sub (h.isAutFunction a.property) (h.isAutFunction c.property)
  (-1) 1).2 ..)⟩, by simp [centreCoeff, ← quotMean_const_mul, mul_left_comm]⟩).imp (by
  simp_all only [DFunLike.ext_iff, LinearMap.coe_comp, Submodule.coe_subtype, Function.comp_apply,
    LinearMap.coe_mk, AddHom.coe_mk, Subtype.forall,
    eq_self, Matrix.map_mul, Matrix.mul_assoc, smul_eq_mul, true_and]
  intro L hL Ψ hΨ z
  obtain ⟨N, rfl⟩ : ∃ N, Matrix.map N (componentsAt 𝔠) = z :=
    ⟨z.map (0, adeleOfLocal _ ·), Matrix.ext (by simp [componentsAt])⟩
  have := h.centreCoeff_shear H T hΨ
    ((H.mat_radicalCentre (@idemAdele E _ _ _ • N)).trans (by aesop)) (by simp) x
  erw [← Matrix.map_mul, ← AddMonoidHom.map_trace, ReadsAt.psi_apply, psi₀_apply,
    mul_left_comm (invDifferentIdele E).val.2, ← Prod.snd_mul]; simp_all [stdAddChar, -map_smul,
    ← H.centreCoeff_radicalCentre_mul (h.isAutFunction hΨ) (@idemAdele E _ _ 𝔠.S • N) (_ * _)])

omit [WeilData E] in
lemma IsEquivariantLift.comp_mul_mem_ker (g : GL m _) Ψ (a : Ψ ∈ M ⊓ 𝒟.ker) :
    (Ψ <| g.val * ·) ∈ M ⊓ 𝒟.ker := (𝔠.exists_atPlaces_eq g).elim fun k ⟨i, e⟩ ↦
  e ▸ (h.law_on a.1 _ i).imp_right (funext fun x ↦ by convert · (x / k) <;> aesop)

end GRH
