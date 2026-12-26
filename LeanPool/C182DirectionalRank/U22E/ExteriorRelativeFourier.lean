/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.C182DirectionalRank.U22E.RadialFourierPolynomial
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! Fourier approximation of the actual radial restriction of the inverse Fourier integral.
The degree constant is chosen once for the spatial dimension, the frequency radius parameter
and the exponent in the assumed strip estimate. -/

@[expose] public section


noncomputable section

namespace U22E.ExteriorCollar

open MeasureTheory Set Complex
open scoped RealInnerProductSpace

/-- The real Euclidean space of angular frequencies. -/
abbrev FrequencySpace (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- Fourier synthesis over a ball of angular frequencies. A Fourier normalization constant
may be absorbed into the frequency amplitude. -/
def bandSynthesis {d : ℕ} (b : ℝ) (g : FrequencySpace d → ℂ) (x : FrequencySpace d) : ℂ :=
  ∫ ξ in Metric.closedBall 0 b, Complex.exp ((inner ℝ x ξ : ℂ) * I) * g ξ

/-- Exterior L² norm for the ball of physical radius `a`. -/
def exteriorNorm {d : ℕ} (a : ℝ) (f : FrequencySpace d → ℂ) : ℝ :=
  Real.sqrt (∫ x in {x : FrequencySpace d | a < ‖x‖}, ‖f x‖^2)

private theorem finite_band_L1 {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {g : α → ℂ} (hg : MemLp g 2 μ) :
    (∫ ξ, ‖g ξ‖ ∂μ) ≤ Real.sqrt (μ.real univ) * Real.sqrt (∫ ξ, ‖g ξ‖^2 ∂μ) := by
  have h := integral_mul_norm_le_Lp_mul_Lq (μ := μ) (f := fun _ : α => (1:ℂ))
    (g := g) Real.HolderConjugate.two_two (memLp_const 1) (by simpa using hg)
  simpa [Real.sqrt_eq_rpow, Real.rpow_two] using h

/-- A single exponentially tilted positive exponential-series term suffices to absorb the
factorial, so no asymptotic version of Stirling's formula is needed. -/
private theorem factorial_relative {P R C L E : ℝ} (hP : 0 ≤ P) (hR : 0 ≤ R)
    (hE : 0 ≤ E) (hL : L ≤ Real.exp (C * R) * E) (k : ℕ)
    (hk : (Real.exp 1 * P + C + 2) * R ≤ (k : ℝ)) :
    (P*R)^k / (k.factorial:ℝ) * L ≤ Real.exp (-2*R) * E := by
  have hp : 0 ≤ P*R := mul_nonneg hP hR
  have hfac : (P*R)^k / (k.factorial:ℝ) ≤ Real.exp (Real.exp 1*(P*R) - (k:ℝ)) := by
    rw [Real.exp_sub, le_div_iff₀ (Real.exp_pos _)]
    have e : Real.exp (k:ℝ) = Real.exp 1 ^ k := by simp
    rw [e]
    calc
      _ = (Real.exp 1 * (P*R))^k / (k.factorial:ℝ) := by rw [mul_pow]; ring
      _ ≤ _ := Real.pow_div_factorial_le_exp _ (by positivity) k
  calc
    _ ≤ ((P*R)^k / (k.factorial:ℝ)) * (Real.exp (C*R) * E) :=
      mul_le_mul_of_nonneg_left hL (by positivity)
    _ ≤ Real.exp (Real.exp 1*(P*R) - (k:ℝ)) * (Real.exp (C*R) * E) :=
      mul_le_mul_of_nonneg_right hfac (by positivity)
    _ = Real.exp (Real.exp 1*(P*R) - (k:ℝ) + C*R) * E := by rw [Real.exp_add]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith)) hE

/-- On every unit radial segment the inverse Fourier integral is approximated with
exterior-relative error `exp (-2R)` by a polynomial of degree at most `floor (K R)`.
The sole quantitative analytic input is the strip bound on the frequency L² norm
relative to the actual exterior norm of this synthesis. The theorem proves the Fourier
L¹ cost on the full ball and the exponential accuracy uniformly in direction. -/
theorem exists_uniform_radial_polynomial (d : ℕ) {P C₀ : ℝ} (hP : 0 ≤ P) (hC : 0 ≤ C₀) :
    ∃ K : ℝ, 0 < K ∧ ∀ {R : ℝ}, 1 ≤ R → ∀ (a : ℝ) (g : FrequencySpace d → ℂ),
      MemLp g 2 (volume.restrict (Metric.closedBall 0 (P*R))) →
      Real.sqrt (∫ ξ in Metric.closedBall 0 (P*R), ‖g ξ‖^2) ≤
        Real.exp (C₀*R) * exteriorNorm a (bandSynthesis (P*R) g) →
      ∀ ω : FrequencySpace d, ‖ω‖ = 1 →
        ∃ p : Polynomial ℂ, p.natDegree ≤ ⌊K*R⌋₊ ∧ ∀ t ∈ Icc (0:ℝ) 1,
          ‖bandSynthesis (P*R) g ((a+t) • ω) - p.eval (t:ℂ)‖ ≤
            Real.exp (-2*R) * exteriorNorm a (bandSynthesis (P*R) g) := by
  let V := P^d * volume.real (Metric.closedBall (0 : FrequencySpace d) 1)
  have hV : 0 ≤ V := by apply mul_nonneg (pow_nonneg hP _) measureReal_nonneg
  let C := V + (d:ℝ) + C₀
  let K := Real.exp 1 * P + C + 2
  have hK : 0 < K := by dsimp [K,C]; positivity
  refine ⟨K, hK, ?_⟩
  intro R hR a g hL2 hstrip ω hω
  have hR0 : 0 ≤ R := zero_le_one.trans hR
  have hPR : 0 ≤ P*R := mul_nonneg hP hR0
  let μ : Measure (FrequencySpace d) := volume.restrict (Metric.closedBall 0 (P*R))
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr (isCompact_closedBall _
      _).measure_lt_top.ne
  have hg : MemLp g 2 μ := hL2
  let E := exteriorNorm a (bandSynthesis (P*R) g)
  have hE : 0 ≤ E := Real.sqrt_nonneg _
  have hvol : μ.real univ = V*R^d := by
    rw [show μ.real univ = _ from measureReal_restrict_apply_univ _,
      Measure.addHaar_real_closedBall' volume _ hPR, finrank_euclideanSpace_fin, mul_pow]
    dsimp [V]
    ring
  have hrpow : R^d ≤ Real.exp ((d:ℝ)*R) := by
    rw [Real.exp_natCast_mul]
    exact pow_le_pow_left₀ hR0 (by linarith [Real.add_one_le_exp R]) _
  have hvexp : V ≤ Real.exp (V*R) := calc
    V = V*1 := (mul_one _).symm
    _ ≤ V*R := mul_le_mul_of_nonneg_left hR hV
    _ ≤ _ := by linarith [Real.add_one_le_exp (V*R)]
  have hvc : μ.real univ ≤ Real.exp ((V+d)*R) := by
    rw [hvol, add_mul, Real.exp_add]
    exact mul_le_mul hvexp hrpow (pow_nonneg hR0 d) (Real.exp_pos _).le
  have hvc1 : 1 ≤ Real.exp ((V+d)*R) := Real.one_le_exp (by positivity)
  have hroot : Real.sqrt (μ.real univ) ≤ Real.exp ((V+d)*R) :=
    Real.sqrt_le_iff.mpr ⟨(Real.exp_pos _).le,
      hvc.trans (by nlinarith [sq_nonneg (Real.exp ((V+d)*R)-1)])⟩
  have hL1 : (∫ ξ, ‖g ξ‖ ∂μ) ≤ Real.exp (C*R) * E := calc
    _ ≤ _ := finite_band_L1 hg
    _ ≤ Real.exp ((V+d)*R) * (Real.exp (C₀*R) * E) :=
      mul_le_mul hroot hstrip (Real.sqrt_nonneg _) (Real.exp_pos _).le
    _ = _ := by dsimp [C]; rw [add_mul (V + ↑d) C₀ R, Real.exp_add]; ring
  let q (ξ : FrequencySpace d) : ℝ := inner ℝ ω ξ
  have hq : Measurable q := (continuous_const.inner continuous_id).measurable
  have hband : ∀ᵐ ξ ∂μ, |q ξ| ≤ P*R := by
    filter_upwards [ae_restrict_mem (μ := volume) (s := Metric.closedBall (0 : FrequencySpace d)
        (P*R))
      Metric.isClosed_closedBall.measurableSet] with ξ hξ
    have hn : ‖ξ‖ ≤ P*R := by simpa [Metric.mem_closedBall, dist_zero_right] using hξ
    simpa [q, hω] using (abs_real_inner_le_norm ω ξ).trans (mul_le_mul_of_nonneg_left hn
        (norm_nonneg _))
  let amp (ξ : FrequencySpace d) : ℂ := Complex.exp (((a*q ξ : ℝ) : ℂ) * I) * g ξ
  have hamp : Integrable amp μ := by
    apply (hg.integrable (by norm_num)).bdd_mul (c := 1)
    · exact (Complex.continuous_exp.measurable.comp
        ((Complex.measurable_ofReal.comp (measurable_const.mul hq)).mul
            measurable_const)).aestronglyMeasurable
    · exact Filter.Eventually.of_forall fun ξ => (Complex.norm_exp_ofReal_mul_I _).le
  have hmass : (∫ ξ, ‖amp ξ‖ ∂μ) = ∫ ξ, ‖g ξ‖ ∂μ := by
    simp only [amp, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  obtain ⟨p, hp, he⟩ := exists_fourier_taylor_polynomial amp q hamp hq hPR hband ⌊K*R⌋₊
  refine ⟨p, hp, ?_⟩
  intro t ht
  have hrepr : bandSynthesis (P*R) g ((a+t) • ω) =
      ∫ ξ, Complex.exp (((t*q ξ:ℝ):ℂ)*I) * amp ξ ∂μ := by
    apply integral_congr_ae
    filter_upwards with ξ
    simp [q, amp, real_inner_smul_left, add_mul, Complex.exp_add, mul_left_comm, mul_assoc]
  rw [hrepr]
  apply (he t ht).trans
  rw [hmass]
  apply factorial_relative hP hR0 hE hL1
  simpa [K] using (Nat.lt_floor_add_one (K*R)).le


end U22E.ExteriorCollar
