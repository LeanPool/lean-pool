/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Luke Sernau, Anthropic contributors
-/
module

public import Mathlib.Analysis.Distribution.TemperateGrowth
public import LeanPool.GeneralizedRiemannHypothesis.Lib.Weil.Fock.FockTensor

-- Adapted for Lean Pool from lsernau/grh-lean, compact edition (72fead1).

/-! Part of: Bargmann–Fock model of the harmonic (oscillator) representation of U(p,q) (known
result; see Lib.Weil.Fock.OscillatorPair).

Part of: Schrödinger and mixed models of the Weil representation; action of parabolic subgroups
(known result; see Lib.Weil.MixedModel.ZeroTermLaw).

This file: Weighted moments on Fock data; polynomial vectors dense in all moment norms. Mixed
Schrödinger–Fock model; rapid decay of mixed functions in weighted moment norms. -/

@[expose] public section

namespace GRH

open Calc ENNReal Filter Matrix MeasureTheory Real Heisenberg.IsVacuum

variable {ι} [Fintype ι] {ε : ι → ℤˣ} (N : ℕ) (v : fockSpace ε) (c : ℂ) (v' : fockSpace ε)

section

attribute [local simp ←] Complex.ofReal_sub ContinuousLinearMap.integral_comp_comm Finset.mul_sum
  lintegral_const_mul' Real.exp_add Real.exp_nsmul mul_assoc mul_pow ofReal_norm

/-- The weighted norm mom_N(v) = ∫ (1 + ‖y‖)^N |v(y)| dy in [0, ∞], with ‖y‖ the sup norm and dy
Lebesgue measure divided by π^|ι|. -/
noncomputable def weightedNorm := ∫⁻ y, (1 + ‖y‖ₑ) ^ N * ‖v y‖ₑ ∂realMeasure ι

lemma weightedNorm_zero : weightedNorm 0 v = ‖v‖ₑ := by simpa [weightedNorm] using!
  v.property.1.eNorm_toL1.symm

lemma weightedNorm_smul :
  weightedNorm N (c • v') = ‖c‖ₑ * weightedNorm N v' := by simp [weightedNorm, mul_comm]

lemma weightedNorm_eq : weightedNorm N v = ∫⁻ y, .ofReal ((1 + ‖y‖) ^ N * ‖v y‖) ∂realMeasure
  ι := by simp (disch := bound) [weightedNorm, ofReal_add]

lemma weightedNorm_realHeisOp_le y : weightedNorm N (realHeisOp y v) ≤
  (1 + ‖y‖ₑ) ^ N * weightedNorm N v := by
  grw [weightedNorm, weightedNorm, ← lintegral_add_right_eq_self _ y, eNorm_add_le]
  simp only [← ofReal_norm, heisOp_apply, add_sub_cancel_right, Complex.norm_mul,
    Heisenberg.norm_eq_one, one_mul, ne_eq, pow_eq_top_iff, add_eq_top, one_ne_top, ofReal_ne_top,
    or_self, false_and, not_false_eq_true, ← lintegral_const_mul', ← mul_assoc, ← mul_pow]
  gcongr; ring_nf; simp

/-- The Fock vector v has all weighted norms mom_N(v) finite. -/
def IsRapidDatum := ∀ N, weightedNorm N v ≠ ⊤

variable {v : fockSpace ε} {Y} [MeasurableSpace Y] {ν : Measure Y} [SFinite ν] {F : Y → fockSpace ε}

lemma norm_le_weightedNorm {S} {ℓ : _ →L[ℂ] ℂ} (h : ∀ z, ‖ℓ (realHeisOp z vacVector)‖ / (1 + ‖z‖) ^
  N ≤ S) : ‖ℓ v‖ₑ ≤ .ofReal S * weightedNorm N v := by
  grw [map_eq_integral, eNorm_integral_le_lintegral_eNorm]
  simp_all only [fieldLe, smul_eq_mul, ← ofReal_norm, Complex.norm_mul, norm_nonneg,
    ofReal_mul, weightedNorm_eq, ne_eq, ofReal_ne_top, not_false_eq_true, ← lintegral_const_mul']
  grw [h]
  simp (disch := bound) [ofReal_mul', mul_comm]

lemma weightedNorm_polyVector_ne_top P : weightedNorm N (polyVector ε P) ≠ ⊤ :=
  (exists_norm_eval_le_exp P).elim fun k ⟨C, h⟩ ↦
  (((integrable_exp_mul_realVac (N + k)).const_mul |C|).lintegral_lt_top.trans_le' (by
    simp only [weightedNorm_eq, polyVector_apply, Complex.norm_mul, ← mul_assoc]
    gcongr 2
    grw [h, add_comm, add_one_le_exp,
      mul_left_comm]; simp [add_mul])).ne

lemma isRapidDatum_vacVector : IsRapidDatum (vacVector : fockSpace ε) :=
  polyVector_one.subst (weightedNorm_polyVector_ne_top · 1)

/-- For an s-finite measure ν and any map F to the Fock space, the weighted norm `weightedNorm`
of the Bochner integral satisfies mom_N(∫ F dν) ≤ ∫ mom_N(F(t)) dν(t) in [0, ∞]. -/
lemma weightedNorm_integral_le : weightedNorm N (integral ν F) ≤ ∫⁻ t, weightedNorm N (F t) ∂ν := by
  by_cases hF : Integrable F ν
  · simp_all only [weightedNorm, ← modelInner_heisOp_vacElem,
      ← ContinuousLinearMap.integral_comp_comm]
    grw [eNorm_integral_le_lintegral_eNorm, lintegral_lintegral_swap]
    · simp
    · refine .mul ?_ (Continuous.comp_aestronglyMeasurable₂
        (g := (modelInner <| heisOp · vacElem)) ?_ ?_ hF.1.comp_fst).eNorm <;> fun_prop
  · simp_all only [weightedNorm, not_false_eq_true, integral_undef, ← modelInner_heisOp_vacElem,
      map_zero, eNorm_zero, mul_zero, lintegral_const, zero_mul, zero_le]

lemma isRapidDatum_integral (hF : AEStronglyMeasurable F ν) (h : ∀ N, ∫⁻ y, weightedNorm N
  (F y) ∂ν ≠ ⊤) : Integrable F ν ∧ IsRapidDatum (integral ν F) := ⟨⟨hF, (h 0).lt_top.trans_eq'
  (by simp [weightedNorm_zero])⟩, (h · ∘ eq_top_mono (weightedNorm_integral_le _))⟩

/-- If F maps ℂ^ι to a Fock space with mom_{N'}(F(y)) ≤ C(1 + ‖y‖)^N for all y (sup norm), then
∫ mom_{N'}(v(y)F(y)) dy ≤ C·mom_N(v) for v in the Fock space on ℂ^ι; dy is Lebesgue measure
divided by π^|ι|. -/
lemma lintegral_weightedNorm_smul_le {κ} [Fintype κ] {η} {F : _ → @fockSpace κ _ η} {N N' C} (h :
  ∀ y, weightedNorm N' (F y) ≤ C *
  (1 + ‖y‖ₑ) ^ N) : ∫⁻ y, weightedNorm N' (v y • F y) ∂realMeasure ι ≤ C * weightedNorm N v := by
  grw [(weightedNorm_smul ..).le, h, weightedNorm, ← lintegral_const_mul]
  · ac_nf
  · fun_prop

/-- If s, t ≥ 0 and s ≤ (‖u‖ + 1)t, with ‖u‖ the sup norm of u in ℂ^ι, then s^N · exp(−|u|²/2) ≤
exp(N²) · t^N. -/
lemma pow_mul_realVac_le {s t} {u : ι → ℂ} (h : s ≤ (‖u‖ + 1) * t) (hs : 0 ≤ s := by positivity)
    (ht : 0 ≤ t := by positivity) : s ^ N * ‖realVac u‖ ≤ .exp (N ^ 2) * t ^ N := by
  grw [h, add_one_le_exp, mul_comm, mul_pow]
  simp only [realVac, Complex.norm_exp, Complex.div_ofNat_re, Complex.neg_re, ← exp_nsmul,
    nsmul_eq_mul, ← mul_assoc, ← exp_add]
  gcongr
  nlinarith [norm_sq_le_re_star_dot u]

/-- If all weighted norms of v in 𝓕 are finite, there is one sequence of polynomials P_n such
that mom_N(v − v_{P_n}) tends to 0 for every N. -/
lemma exists_tendsto_weightedNorm (hv : IsRapidDatum v) : ∃ P :
    ℕ → _, ∀ N, Tendsto (fun n ↦ weightedNorm N (v - polyVector ε (P n))) atTop (nhds 0) := by
  obtain ⟨⟩ := isVacuum_realVac
  refine ⟨_, fun N ↦ tendsto_nhds_bot_mono' (tendsto_lintegral_norm_of_dominated_convergence ?_
    (((integrable_toReal_of_lintegral_ne_top ?_ (hv ((realMeasure ι).integrablePower +
    N))).const_mul _).mul_prod (realMeasure ι).integrable_pow_neg_integrablePower).2 (fun _ ↦
    .of_forall fun (y, w) ↦ by
    grw [norm_smul_of_nonneg, norm_mul, norm_sum_le]
    · simp only [neg_mul, norm_neg, Complex.norm_mul, Complex.norm_div, norm_pow,
        RCLike.norm_natCast, ← mul_assoc, ← ofReal_norm, toReal_mul, toReal_pow, ne_eq, one_ne_top,
        not_false_eq_true, ofReal_ne_top, toReal_add, toReal_one, norm_nonneg, toReal_ofReal,
        rpow_neg_natCast, _root_.zpow_neg, zpow_natCast]
      grw [sum_le_exp_of_nonneg, dotProduct, norm_sum_le, ← pow_mul_realVac_le (s := 1 + ‖w‖)
        (u := fun i ↦ ‖y i‖ - ‖w i‖) _ (by
        have := norm_le_insert (‖y ·‖) (‖w ·‖); simp_all [Pi.norm_def]; nlinarith)]
      · simp only [realVac, star_dot_self_eq_sum, Complex.norm_exp, Complex.div_ofNat_re,
          Complex.neg_re, Complex.ofReal_re, mul_assoc, ← exp_add, Pi.star_apply, RCLike.star_def,
          Complex.norm_mul, RCLike.norm_conj, norm_holCoord, pow_add, ← Complex.ofReal_sub,
          Complex.norm_real, norm_eq_abs, sq_abs, sub_sq, Finset.sum_add_distrib,
          Finset.sum_sub_distrib, ← Finset.mul_sum, Complex.ofReal_add, neg_add_rev, Complex.add_re,
          neg_sub, fieldLe]
        bound
      · exact norm_nonneg _
    · positivity) (.of_forall fun p ↦ ((NormedSpace.expSeries_div_hasSum_exp
    (star (holCoord ε p.1) ⬝ᵥ holCoord ε p.2)).tendsto_sum_nat.const_mul
    (-v p.1 * realVac p.2 * realVac p.1)).const_smul ((1 + ‖p.2‖) ^ N))) fun n ↦ by
    trans weightedNorm N ((1 - ∑ k ∈ Finset.range n, ∑ p : Fin k →
      ι, let q := polyVector ε (∏ j, .X (p j))
      (k.factorial⁻¹ : ℂ) • (realInner q).smulRight q) v)
    · simp only [sub_apply, one_apply_eq_self, sum_apply, _root_.smul_apply,
        ContinuousLinearMap.smulRight_apply]
      simp_rw [← map_smul, ← map_sum]
      rfl
    simp_rw [← smul_sub, norm_smul]
    grw [map_eq_integral, weightedNorm_integral_le, lintegral_prod, (weightedNorm_eq ..).le,
      ← le_norm_self]
    · congr!
      simp [← conj_modelInner (heisOp _ _), ← valueAt_apply]
      simp_all [dotProduct, Fintype.sum_pow, mul_sub, Finset.mul_sum, div_eq_inv_mul,
        beta_mul_realVac, Complex.exp_eq_exp_ℂ]
      ring_nf
    · fun_prop⟩ <;> fun_prop

open Norms.Operator

lemma one_add_enorm_mulVec_le {p} [Fintype p] (A : Matrix ι p ℂ) y : 1 + ‖A *ᵥ y‖ₑ ≤ (1 + ‖A‖ₑ) *
    (1 + ‖y‖ₑ) := by grw [eNorm_eq_nnNorm, linfty_opNNNorm_mulVec, mul_one_add, coe_mul]; bound

lemma weightedNorm_realWeil_le u : weightedNorm N (realWeil u v) ≤ ‖realMultiplier u‖ₑ *
  ((1 + ‖u.val.val‖ₑ) ^ N * weightedNorm N (vacVector : fockSpace ε) *
  weightedNorm N v) := by grw [← lintegral_weightedNorm_smul_le fun _ ↦ by grw [mul_right_comm,
  ← mul_pow, ← one_add_enorm_mulVec_le, ← weightedNorm_realHeisOp_le], ← weightedNorm_integral_le,
  ← weightedNorm_smul, realWeil, weilRep]; rfl

end

variable {ι ι' : Type} [Fintype ι] [Fintype ι'] {ε' : ι' → _} {ε : ι → _} {p} [Fintype p]

/-- A mixed Schrödinger–Fock model along ℂ^ι′ = Lℂ^p + Iℂ^ι + Kℂ^p: maps v ↦ v[a] between Fock
spaces, with (ρ(La′+Iw+Kb)v)[a] = exp(i Im b*(2a+a′)) ρ(w)v[a+a′] and vac[a] = exp(−|a|²)
vac. -/
structure MixedModel (ε' : ι' → _) (ε : ι → _) (p) [Fintype p] where
  /-- The first isotropic block in the mixed model decomposition. -/
  L : Matrix ι' p ℂ
  /-- The isotropic block paired with `L`. -/
  K : Matrix ι' p ℂ
  /-- The Fock block complementary to the two isotropic blocks. -/
  I : Matrix ι' ι ℂ
  /-- Evaluation at a Schrödinger coordinate as a bounded map to the Fock model. -/
  slice : _ → fockSpace ε' →L[ℂ] fockSpace ε
  exists_decomp : ∃ A W B, ∀ y, L *ᵥ A *ᵥ y + I *ᵥ W *ᵥ y + K *ᵥ B *ᵥ y = y
  slice_realHeisOp a a' w b v : slice a (realHeisOp (L *ᵥ a' + I *ᵥ w + K *ᵥ b) v) =
    (realHeis 1).β (a + (a + a')) b • realHeisOp w (slice (a + a') v)
  slice_vac a : slice a vacVector = (-(Star.star a ⬝ᵥ a)).exp • vacVector

/-- Rapid decay in a mixed model: for all N, M there is a finite C with (1 + ‖a‖)^M mom_N(v[a])
≤ C mom_{N+M}(v) for all a and v. -/
lemma MixedModel.exists_weightedNorm_slice_le (h : MixedModel ε' ε p) N M : ∃ C ≠ ⊤, ∀ a v,
  (1 + ‖a‖ₑ) ^ M * weightedNorm N (h.slice a v) ≤ C * weightedNorm (N + M) v :=
  h.exists_decomp.rec fun _ ⟨_, _, e⟩ ↦ ⟨_, .symm ⟨fun a v ↦ by
    have g b := ofReal_le_ofReal (pow_mul_realVac_le M (by
      grw [norm_le_add_norm_add a b]; ring_nf; bound : 1 + ‖a‖ ≤ _ * (1 + ‖b‖)))
    grw [mul_le_iff_le_inv, ← mul_assoc, isVacuum_realVac.map_eq_integral, weightedNorm_integral_le,
      lintegral_weightedNorm_smul_le]
    · intro y
      rw [mul_assoc, ← mul_le_iff_le_inv, ← e y, slice_realHeisOp, e]
      · simp (disch := bound) only [realVac, ↓star_dot_self_eq_norm_sq, WithLp.toLp_add, sq,
          neg_div, Complex.norm_exp, Complex.neg_re, Complex.div_ofNat_re, Complex.mul_re,
          Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, ofReal_mul, ofReal_pow,
          ofReal_add, ofReal_one, ofReal_norm, slice_vac, map_smul, weightedNorm_smul, ←
          @ofReal_norm ℂ, Heisenberg.norm_eq_one, ← mul_assoc, one_mul] at *
        grw [← half_le_self (mul_self_nonneg _), g, one_add_enorm_mulVec_le, mul_pow, ← mul_assoc,
          weightedNorm_realHeisOp_le, mul_left_comm, mul_right_comm, one_add_enorm_mulVec_le,
          mul_pow, mul_mul_mul_comm, pow_add]
      all_goals simp (disch := bound) [ofReal_add, realVac, neg_div,
        ↓star_dot_self_eq_norm_sq, sq] at *
    all_goals simp (disch := bound) [ofReal_add, realVac, neg_div,
      ↓star_dot_self_eq_norm_sq, sq] at *,
    by simp [isRapidDatum_vacVector N, mul_eq_top]⟩⟩

/-- In a mixed model, if all weighted norms mom_N(v) are finite, then so are those of v[a] for
every point a. -/
lemma MixedModel.isRapidDatum_slice (h : MixedModel ε' ε p) a {v} (_ : IsRapidDatum v) :
    IsRapidDatum (h.slice a v) :=
  (by grind [h.exists_weightedNorm_slice_le · 0, IsRapidDatum, mul_ne_top])

end GRH
