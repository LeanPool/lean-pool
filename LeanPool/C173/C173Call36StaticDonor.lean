/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module

public import LeanPool.C173.C173InitialTilt
public import LeanPool.C173.C173NativeHarmonicSpatialMoments
public import LeanPool.C173.C173ObservedActionContraction
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Literal static Gibbs donor and one-sided fourth-order remainder

This module assumes only the actual harmonic equilibrium probability and its
native spatial moments. It does not assume selected graph coefficient rows.
-/

@[expose] public section
noncomputable section

open Filter Matrix MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace C173.Call36

/-- Degree-four polynomial for exp(-z), with the derivative factorials
already incorporated. A Taylor coefficient is not a raw derivative. -/
def fourthExpPolynomial (z : ℝ) : ℝ := 1-z+z^2/2-z^3/6+z^4/24

/-- One-sided exponential remainder: no positive exponential moment of the
quartic Gibbs polynomial is needed. -/
theorem fourth_exp_neg_error {z : ℝ} (hz : 0 ≤ z) :
    |Real.exp (-z) - fourthExpPolynomial z| ≤ z^5/120 := by
  rcases hz.eq_or_lt with rfl | hz
  · norm_num [fourthExpPolynomial]
  let f : ℝ → ℝ := fun x => Real.exp ((-1 : ℝ)*x)
  have hf : ContDiff ℝ (5 : ℕ) f := by
    unfold f
    fun_prop
  have hd (k : ℕ) (x : ℝ) :
      iteratedDeriv k f x = (-1 : ℝ)^k * Real.exp ((-1 : ℝ)*x) := by
    unfold f
    exact congrFun (iteratedDeriv_exp_const_mul k (-1)) x
  have h0D (k : ℕ) (hk : k ≤ 5) : iteratedDerivWithin k f (uIcc 0 z) 0 = (-1 : ℝ)^k := by
    have hc : ContDiffAt ℝ (k : WithTop ℕ∞) f 0 := hf.contDiffAt.of_le (by exact_mod_cast hk)
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc hz.ne) hc (left_mem_uIcc),
      hd]
    simp
  have hp0 : taylorWithinEval f 0 (uIcc 0 z) 0 z = 1 := by
    simp [taylorWithinEval, taylorWithin, taylorCoeffWithin, h0D]
  have hp : taylorWithinEval f 4 (uIcc 0 z) 0 z = fourthExpPolynomial z := by
    norm_num [taylorWithinEval_succ, fourthExpPolynomial, hp0, h0D]
    ring
  obtain ⟨x, hx, he⟩ := taylor_mean_remainder_lagrange_iteratedDeriv
    (f := f) (n := 4) (x₀ := 0) (x := z) hz.ne hf.contDiffOn
  have hx0 : 0 < x := by
    rw [uIoo_of_le hz.le] at hx
    exact hx.1
  have h_exp : Real.exp ((-1 : ℝ)*x) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith only [hx0])
  rw [hp, hd] at he
  have heq : f z - fourthExpPolynomial z = -(Real.exp ((-1 : ℝ)*x) * z^5 / 120) := by
    norm_num at he ⊢
    simpa only [neg_div] using he
  have hfz : f z = Real.exp (-z) := by simp [f]
  rw [← hfz, heq, abs_neg, abs_of_nonneg (by positivity)]
  exact div_le_div_of_nonneg_right
    (by simpa using mul_le_mul_of_nonneg_right h_exp (pow_nonneg hz.le 5)) (by norm_num)

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The physical initial quartic action, with exact factor 1/(4T). -/
def staticQuartic (T : ℝ) (x : ι → ℝ) : ℝ := (∑ i, (x i)^4)/(4*T)

/-- The literal fourth exponential Taylor polynomial for the time-zero action. -/
def staticDonorJet (T u : ℝ) (x : ι → ℝ) : ℝ := fourthExpPolynomial (u * staticQuartic T x)

omit [DecidableEq ι] in
/-- Every positive integer moment of the physical quartic initial action. -/
theorem staticQuartic_memLp (K : Matrix ι ι ℝ) (hK : K.PosDef) {T : ℝ} (hT : 0 < T)
    [IsProbabilityMeasure (gibbsMeasure 0 0 K T)] (n : ℕ) (hn : n ≠ 0) :
    MemLp (staticQuartic (ι := ι) T) n (gibbsMeasure 0 0 K T) := by
  classical
  have hm := memLp_finsetSum Finset.univ (fun i _ =>
    harmonic_gibbs_coordinate_pow_memLp K hK hT i 4 n hn)
  change MemLp (fun x : ι → ℝ ↦ (∑ i, (x i)^4)/(4*T)) n (gibbsMeasure 0 0 K T)
  simpa only [div_eq_mul_inv] using hm.mul_const (4*T)⁻¹

omit [DecidableEq ι] in
/-- Uniform one-sided fourth-order donor remainder in integer Lp under the
literal harmonic initial Gibbs base. The finite bound depends only on its
quartic polynomial moment; no path or time limit appears. -/
theorem static_unnormalized_donor_error
    (K : Matrix ι ι ℝ) (hK : K.PosDef) {T : ℝ} (hT : 0 < T)
    [IsProbabilityMeasure (gibbsMeasure 0 0 K T)] (p : ℕ) (hp : p ≠ 0) :
    let μ := gibbsMeasure 0 0 K T
    ∃ E : ℝ≥0∞, E < ∞ ∧ ∀ u : ℝ, 0 ≤ u →
      MemLp (fun x ↦ Real.exp (-u * staticQuartic T x)) p μ ∧
      MemLp (staticDonorJet (ι := ι) T u) p μ ∧
      eLpNorm (fun x ↦ Real.exp (-u * staticQuartic T x) - staticDonorJet T u x) p μ
        ≤ ENNReal.ofReal (u^5) * E := by
  classical
  dsimp only
  let μ := gibbsMeasure 0 0 K T
  let β := staticQuartic (ι := ι) T
  have hβ : Measurable β := by unfold β staticQuartic; fun_prop
  have hnon (x : ι → ℝ) : 0 ≤ β x := by
    unfold β staticQuartic; positivity
  have hpow : MemLp (fun x ↦ (β x)^5) p μ := by
    have hb := staticQuartic_memLp K hK hT (p*5) (Nat.mul_ne_zero hp (by norm_num))
    have hm := hb.norm_rpow_div (q := (5 : ℝ≥0∞)) (Or.inr (by norm_num)) ENNReal.ofNat_ne_top
    have hcast : ((p*5 : ℕ) : ℝ≥0∞) / 5 = (p : ℝ≥0∞) := by
      push_cast
      rw [ENNReal.mul_div_cancel_right (by norm_num) (by simp)]
    have hFun : (fun x : ι → ℝ ↦ ‖staticQuartic T x‖^(5:ℝ)) = (fun x ↦ (β x)^5) := by
      funext x
      change ‖β x‖^(5:ℝ) = (β x)^5
      rw [← Nat.cast_ofNat (R := ℝ) (n := 5), Real.rpow_natCast,
        Real.norm_eq_abs, abs_of_nonneg (hnon x)]
    simpa only [hcast, ENNReal.toReal_ofNat, hFun] using hm
  let E := eLpNorm (fun x ↦ (β x)^5) p μ
  refine ⟨E, hpow.eLpNorm_lt_top, ?_⟩
  intro u hu
  let F := fun x ↦ Real.exp (-u*β x)
  let J := staticDonorJet (ι := ι) T u
  have hf : Measurable F := Real.continuous_exp.measurable.comp (measurable_const.mul hβ)
  have hj : Measurable J := by
    change Measurable (fun x ↦ fourthExpPolynomial (u*β x))
    unfold fourthExpPolynomial
    fun_prop
  have hF : MemLp F p μ := by
    apply MemLp.of_bound hf.aestronglyMeasurable 1
    filter_upwards [] with x
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.mpr (by nlinarith only [mul_nonneg hu (hnon x)])
  have he (x : ι → ℝ) : ‖F x-J x‖ ≤ u^5 * (β x)^5 := by
    rw [Real.norm_eq_abs]
    have h := fourth_exp_neg_error (mul_nonneg hu (hnon x))
    change |Real.exp (-u*β x)-fourthExpPolynomial (u*β x)| ≤ _
    rw [neg_mul]
    refine h.trans ?_
    rw [mul_pow]
    exact div_le_self (mul_nonneg (pow_nonneg hu _) (pow_nonneg (hnon x) _)) (by norm_num)
  have hb (x : ι → ℝ) : ‖u^5 • (fun x ↦ (β x)^5) x‖ = u^5 * (β x)^5 := by
    rw [smul_eq_mul, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (pow_nonneg hu _) (pow_nonneg (hnon x) _))]
  have heLp : eLpNorm (F-J) p μ ≤ ENNReal.ofReal (u^5) * E := by
    calc
      _ ≤ eLpNorm (u^5 • (fun x ↦ (β x)^5)) p μ :=
        eLpNorm_mono_ae (hf.sub hj).aestronglyMeasurable
          (Eventually.of_forall fun x ↦ by
            simpa only [Pi.smul_apply, Pi.sub_apply, hb x] using he x)
      _ = _ := by
        rw [eLpNorm_const_smul, ← ofReal_norm, Real.norm_eq_abs,
          abs_of_nonneg (pow_nonneg hu 5)]
  have hE : MemLp (F-J) p μ := by
    rw [memLp_iff_eLpNorm_of_ne_zero (by exact_mod_cast hp)]
    exact heLp.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hpow.eLpNorm_lt_top)
  have hJ : MemLp J p μ := by
    have hx : F-(F-J) = J := sub_sub_cancel _ _
    simpa only [hx] using hF.sub hE
  exact ⟨hF, hJ, heLp⟩

omit [DecidableEq ι] in
/-- Projection of the unnormalized static Taylor donor through the literal
unweighted Gibbs observation. The exact normalizer is intentionally separate. -/
theorem static_observed_donor_error
    (K : Matrix ι ι ℝ) (hK : K.PosDef) {T : ℝ} (hT : 0 < T)
    [IsProbabilityMeasure (gibbsMeasure 0 0 K T)] (p : ℕ) (hp : p ≠ 0) :
    let μ := gibbsMeasure 0 0 K T
    let obs := fun x : ι → ℝ ↦ ∑ i, x i
    ∃ E : ℝ≥0∞, E < ∞ ∧ ∀ u : ℝ, 0 ≤ u →
      eLpNorm (fun y ↦
        (∫ x, Real.exp (-u*staticQuartic T x) ∂condDistrib id obs μ y) -
        ∫ x, staticDonorJet T u x ∂condDistrib id obs μ y) p (μ.map obs)
      ≤ ENNReal.ofReal (u^5) * E := by
  classical
  dsimp only
  obtain ⟨E, hE, hDonor⟩ := static_unnormalized_donor_error K hK hT p hp
  refine ⟨E, hE, ?_⟩
  intro u hu
  obtain ⟨hF, hJ, hErr⟩ := hDonor u hu
  have hObs : Measurable (fun x : ι → ℝ ↦ ∑ i, x i) := by fun_prop
  have hp₁ : (1 : ℝ≥0∞) ≤ p := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hp
  exact (condDistrib_integral_sub_eLpNorm_le hObs
    (hF.integrable hp₁) (hJ.integrable hp₁) hp₁).trans hErr

end C173.Call36
