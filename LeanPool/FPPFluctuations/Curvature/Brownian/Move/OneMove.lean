/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Brownian.Move.Condition
public import LeanPool.FPPFluctuations.Curvature.Found.Useful.Defs
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.TimeConstant.IsTimeConstant
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
import LeanPool.FPPFluctuations.Curvature.Brownian.Layer.Finw08
import LeanPool.FPPFluctuations.Curvature.Profile.Defs.BasicAPI
import LeanPool.FPPFluctuations.Curvature.Stability.Gauss.Density.Pdf
import LeanPool.FPPFluctuations.Curvature.Stability.Gauss.Density.Smoothing
import LeanPool.FPPFluctuations.Curvature.Stability.Gauss.Density.Taylor
import LeanPool.FPPFluctuations.Lattice.Scale
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Group.IntegralConvolution
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Ring

/-! Cancellation of spatial and Gaussian changes in one move (pl:3115–3126). -/

public section

namespace FPPCurvature

open MeasureTheory ProbabilityTheory Filter Set CurvatureVariance FPPLattice
open scoped NNReal ENNReal Topology BigOperators

private theorem move_variance_rpow_le {s v : ℝ} (hs : 0 < s) (hv : s ^ 2 ≤ v)
    {r : ℝ} (hr : r ≤ 0) : v ^ (r / 2) ≤ s ^ r := by
  calc
    v ^ (r / 2) ≤ (s ^ (2 : ℝ)) ^ (r / 2) :=
      Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hs _) (by simpa using hv) (by linarith)
    _ = s ^ r := by rw [← Real.rpow_mul hs.le, show 2 * (r / 2) = r by ring]

private theorem move_gaussian_test :
    ∃ B : ℝ, 0 < B ∧ ∀ {ε Q : ℝ}, 0 < ε → ε ≤ 1 → 0 < Q → ∀ {v : ℝ≥0},
      (ε * Q) ^ 2 ≤ (v : ℝ) →
      (∀ s, |(ε ^ 2 * Q / B) * gaussianPDFReal 0 v (Q * s)| ≤ 1) ∧
      LipschitzWith 1 (fun s => (ε ^ 2 * Q / B) * gaussianPDFReal 0 v (Q * s)) := by
  obtain ⟨B₀, hB₀, h₀⟩ := exists_abs_iteratedDeriv_gaussianPDFReal_le 0
  obtain ⟨B₁, _, h₁⟩ := exists_abs_iteratedDeriv_gaussianPDFReal_le 1
  let B := max B₀ B₁
  have hB : 0 < B := hB₀.trans_le (le_max_left _ _)
  refine ⟨B, hB, ?_⟩
  intro ε Q he he' hQ v hv
  have hs : 0 < ε * Q := mul_pos he hQ
  have hv' : v ≠ 0 := by
    intro h
    rw [h, NNReal.coe_zero] at hv
    exact (not_le_of_gt (sq_pos_of_pos hs)) hv
  let A := ε ^ 2 * Q / B
  have hA : 0 < A := by dsimp [A]; positivity
  have hp := (contDiff_gaussianPDFReal v).differentiable (by simp)
  have hsup (x) : |gaussianPDFReal 0 v x| ≤ B * (ε * Q)⁻¹ := by
    have h := h₀ v hv' x
    simp only [iteratedDeriv_zero, Nat.cast_zero, zero_add] at h
    have hh := move_variance_rpow_le hs hv (r := -1) (by norm_num)
    rw [Real.rpow_neg_one] at hh
    exact h.trans (mul_le_mul (le_max_left _ _) hh (by positivity) hB.le)
  have hder (x) : |deriv (gaussianPDFReal 0 v) x| ≤ B * (ε * Q)⁻¹ ^ 2 := by
    have h := h₁ v hv' x
    simp only [iteratedDeriv_one, Nat.cast_one, show -((1 : ℝ) + 1) / 2 = -2 / 2 by ring] at h
    have hh := move_variance_rpow_le hs hv (r := -2) (by norm_num)
    rw [show (-2 : ℝ) = -(2 : ℝ) by rfl, Real.rpow_neg hs.le, Real.rpow_two, ← inv_pow] at hh
    exact h.trans (mul_le_mul (le_max_right _ _) hh (by positivity) hB.le)
  refine ⟨fun s => ?_, lipschitzWith_of_nnNorm_deriv_le
    ((hp.comp (differentiable_id.const_mul Q)).const_mul A) fun s => ?_⟩
  · change |A * gaussianPDFReal 0 v (Q * s)| ≤ 1
    rw [abs_mul, abs_of_pos hA]
    calc
      A * |gaussianPDFReal 0 v (Q * s)| ≤ A * (B * (ε * Q)⁻¹) :=
        mul_le_mul_of_nonneg_left (hsup _) hA.le
      _ = ε := by dsimp [A]; field_simp
      _ ≤ 1 := he'
  · have hd : deriv (fun s => A * gaussianPDFReal 0 v (Q * s)) s =
        A * (deriv (gaussianPDFReal 0 v) (Q * s) * (Q * 1)) := (((hp (Q * s)).hasDerivAt.comp s
        ((hasDerivAt_id s).const_mul Q)).const_mul A).deriv
    rw [← NNReal.coe_le_coe, coe_nnNorm, NNReal.coe_one, Real.norm_eq_abs]
    change |deriv (fun s => A * gaussianPDFReal 0 v (Q * s)) s| ≤ 1
    rw [hd]
    simp only [abs_mul, abs_of_pos hA, abs_of_pos hQ, mul_one]
    calc
      A * (|deriv (gaussianPDFReal 0 v) (Q * s)| * Q) ≤ A * (B * (ε * Q)⁻¹ ^ 2 * Q) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hder _) hQ.le) hA.le
      _ = 1 := by dsimp [A]; field_simp

private theorem move_noise_estimate (S : ℝ)
    (hS : ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (UA UB : Ω → ℝ), Integrable UA P → Integrable UB P → ∀ v : ℝ≥0, v ≠ 0 →
      ContDiff ℝ 4 (fun c => ∫ y, minLagMean P UA UB (c + y) ∂gaussianReal 0 v) ∧
      (∀ c, iteratedDeriv 2 (fun c => ∫ y, minLagMean P UA UB (c + y) ∂gaussianReal 0 v) c =
        -∫ ω, gaussianPDFReal 0 v (c - (UA ω - UB ω)) ∂P) ∧
      (∀ c, |iteratedDeriv 4 (fun c => ∫ y, minLagMean P UA UB (c + y) ∂gaussianReal 0 v) c| ≤
        S * (v : ℝ) ^ (-(3 : ℝ) / 2)))
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {UA UB : Ω → ℝ} (hA : Integrable UA P) (hB : Integrable UB P)
    (v τ : ℝ≥0) (hv : v ≠ 0) :
    |(∫ c, minLagMean P UA UB c ∂gaussianReal 0 (v + τ)) -
      (∫ c, minLagMean P UA UB c ∂gaussianReal 0 v) +
      (τ : ℝ) / 2 * ∫ ω, gaussianPDFReal 0 v (UA ω - UB ω) ∂P| ≤
      S * (v : ℝ) ^ (-(3 : ℝ) / 2) * (τ : ℝ) ^ 2 / 8 := by
  obtain ⟨hc, h₂, h₄⟩ := hS P UA UB hA hB v hv
  let g := fun c => ∫ y, minLagMean P UA UB (c + y) ∂gaussianReal 0 v
  have h := (abs_integral_gaussianReal_add_sub_le g hc _ h₄ τ 0).2
  have hconv : (∫ c, minLagMean P UA UB c ∂gaussianReal 0 (v + τ)) =
      ∫ c, g c ∂gaussianReal 0 τ := by
    have he : (gaussianReal 0 τ) ∗ (gaussianReal 0 v) = gaussianReal 0 (v + τ) := by
      simpa only [zero_add, add_comm τ v] using
        (gaussianReal_conv_gaussianReal (m₁ := 0) (m₂ := 0) (v₁ := τ) (v₂ := v))
    rw [← he]
    exact integral_conv (he ▸ move_minLag_integrable hA hB (v + τ))
  have hder : iteratedDeriv 2 g 0 = -∫ ω, gaussianPDFReal 0 v (UA ω - UB ω) ∂P := by
    rw [h₂]
    simp only [zero_sub, gaussianPDFReal_def, sub_zero, neg_sq]
  simpa only [hder, zero_add, mul_neg, sub_neg_eq_add, ← hconv,
    show g 0 = ∫ y, minLagMean P UA UB y ∂gaussianReal 0 v by simp [g]] using h

private theorem move_spatial_estimate (P : Measure (Config 1)) [IsProbabilityMeasure P]
    {L m d : ℕ} (hd : 0 < (d : ℝ)) {q Q A : ℝ} (hQ : 0 < Q) (hA : 0 < A)
    (IA IB : Finset ℤ) (fA fB : ℤ → ℝ) (v : ℝ≥0) (hv : v ≠ 0) (κ E : ℝ)
    (h₀ : Integrable (groupValue L m q IA fA 0) P)
    (hd' : Integrable (groupValue L m q IA fA d) P)
    (hB : Integrable (groupValue L m q IB fB 0) P)
    (hR : let φ := fun s => A * gaussianPDFReal 0 v (Q * s)
      |responseFunctional P L m d q Q IA IB fA fB φ -
        κ * ∫ ω, φ ((groupValue L m q IA fA 0 ω - groupValue L m q IB fB 0 ω) / Q) ∂P| ≤ E) :
    let U₀ := groupValue L m q IA fA 0
    let Ud := groupValue L m q IA fA d
    let V := groupValue L m q IB fB 0
    |(∫ c, minLagMean P U₀ V c ∂gaussianReal 0 v) -
      (∫ c, minLagMean P Ud V c ∂gaussianReal 0 v) -
      (d : ℝ) * κ * ∫ ω, gaussianPDFReal 0 v (U₀ ω - V ω) ∂P| ≤ d / A * E := by
  dsimp only at hR ⊢
  let U₀ := groupValue L m q IA fA 0
  let Ud := groupValue L m q IA fA d
  let V := groupValue L m q IB fB 0
  let φ := fun s => A * gaussianPDFReal 0 v (Q * s)
  let R := responseFunctional P L m d q Q IA IB fA fB φ
  let H := ∫ ω, gaussianPDFReal 0 v (U₀ ω - V ω) ∂P
  let M := fun U => ∫ c, minLagMean P U V c ∂gaussianReal 0 v
  have hcancel (x : ℝ) : Q * (x / Q) = x := mul_div_cancel₀ _ hQ.ne'
  have he : |R - κ * (A * H)| ≤ E := by
    simpa only [R, φ, H, U₀, V, hcancel, integral_const_mul] using hR
  have hspace : M U₀ - M Ud = (d : ℝ) / A * R := by
    dsimp only [M, R, responseFunctional, φ]
    rw [← integral_sub (move_minLag_integrable h₀ hB v) (move_minLag_integrable hd' hB v)]
    rw [integral_gaussianReal_eq_integral_smul hv]
    simp only [smul_eq_mul, hcancel, mul_assoc, integral_const_mul]
    change _ = _ * (_ * (A * _))
    field_simp
    rfl
  change |M U₀ - M Ud - (d : ℝ) * κ * H| ≤ _
  rw [hspace, show (d : ℝ) / A * R - d * κ * H =
    (d : ℝ) / A * (R - κ * (A * H)) by field_simp, abs_mul,
    abs_of_pos (div_pos hd hA)]
  exact mul_le_mul_of_nonneg_left he (div_pos hd hA).le

/-- The statement assumed as `h_response_coeff_bounds_of_useful` in
`noisyMin_one_move_of_useful_of_inputs`. -/
private abbrev ResponseCoeffBoundsOfUsefulInput : Prop :=
    ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
      (_hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
      (_hP : IsIIDWeights P F) (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
      ∃ ζ a θ C : ℝ, 0 < ζ ∧ ζ < 1 / 100 ∧ 0 < a ∧ 0 < θ ∧ 0 < C ∧ ∃ k₀ : ℕ,
        ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 1 → 1 ≤ respShift μ k t ∧ ∃ κ : ℝ,
        -(C * ((k : ℝ) ^ 20) ^ (-(min (min a θ) (1 / 200)))) ≤ κ ∧ κ ≤ C ∧
        ∀ m : ℕ, respLayers ζ k ≤ m → m < 2 * respLayers ζ k → ∀ x : ℝ, |x| ≤ 1 →
        ∀ IA IB : Finset ℤ, IA.Nonempty → IB.Nonempty →
        (∀ y ∈ IA ∪ IB, |(y : ℝ)| ≤ ((k : ℝ) ^ 20) ^ a * scaleW μ ((k : ℝ) ^ 20) t) →
        (∀ y ∈ IA, ∀ y' ∈ IB,
          ((k : ℝ) ^ 20) ^ (-a) * scaleW μ ((k : ℝ) ^ 20) t ≤ (y' : ℝ) - y) →
        ∀ fA fB : ℤ → ℝ, ∀ φ : ℝ → ℝ, (∀ c, |φ c| ≤ 1) → LipschitzWith 1 φ →
        |responseFunctional P (k ^ 19) m (respShift μ k t) (respTilt μ k t x)
            (scaleR μ ((k : ℝ) ^ 20) t) IA IB fA fB φ -
          κ * ∫ ω, φ ((groupValue (k ^ 19) m (respTilt μ k t x) IA fA 0 ω -
              groupValue (k ^ 19) m (respTilt μ k t x) IB fB 0 ω) /
                scaleR μ ((k : ℝ) ^ 20) t) ∂P| ≤
          C * ((k : ℝ) ^ 20) ^ (-θ)

/-- The conclusion of `noisyMin_one_move_of_useful_of_inputs`. -/
private abbrev NoisyMinOneMoveOfUsefulOfInputsConclusion (P : Measure (Config 1))
    (μ : PtNorm 1) : Prop :=
    ∃ ζ a₀ C : ℝ, 0 < ζ ∧ ζ < 1 / 100 ∧ 0 < a₀ ∧ a₀ ≤ 1 / 200 ∧ 0 < C ∧ ∃ k₀ : ℕ,
      ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 1 → ∃ κ : ℝ, 0 ≤ κ ∧ κ ≤ C ∧
      ∀ m : ℕ, respLayers ζ k ≤ m → m < 2 * respLayers ζ k → ∀ x : ℝ, |x| ≤ 1 →
      ∀ ε : ℝ, ((k : ℝ) ^ 20) ^ (-(3 * (a₀ / 20))) ≤ ε → ε ≤ 1 →
      ∀ (j : ℕ) [NeZero j], (j : ℝ) ≤ ((k : ℝ) ^ 20) ^ (a₀ / 20) →
      ∀ y : Fin j → ℤ, StrictMono y →
      (∀ l, |(y l : ℝ)| ≤ ((k : ℝ) ^ 20) ^ (a₀ / 20) * scaleW μ ((k : ℝ) ^ 20) t) →
      ∀ (u : Fin j → ℝ) (v : Fin j → ℝ≥0),
      (∀ l, (ε * scaleR μ ((k : ℝ) ^ 20) t) ^ 2 ≤ (v l : ℝ)) →
      ∀ l₀ : Fin j, ∀ hl₀ : (l₀ : ℕ) + 1 < j,
      (((k : ℝ) ^ 20) ^ (-a₀) * scaleW μ ((k : ℝ) ^ 20) t + respShift μ k t ≤
        (y ⟨l₀ + 1, hl₀⟩ : ℝ) - y l₀) →
      let G := fun (ω : Config 1) (y' : ℤ) =>
        (layeredProfile (k ^ 19) m (respTilt μ k t x) ω y').toReal
      |noisyMin P G (fun l => if l ≤ l₀ then y l + respShift μ k t else y l) u
          (fun l => if l = l₀ then v l + Real.toNNReal (2 * κ * respShift μ k t) else v l) -
        noisyMin P G y u v| ≤
      C * ((respShift μ k t : ℝ) / scaleR μ ((k : ℝ) ^ 20) t * ε ^ (-(2 : ℝ)) *
          ((k : ℝ) ^ 20) ^ (-a₀) +
        (respShift μ k t : ℝ) ^ 2 * (ε * scaleR μ ((k : ℝ) ^ 20) t) ^ (-(3 : ℝ)))

private theorem noisyMin_one_move_of_useful_of_inputs_core_hspacing (μ : PtNorm 1) (a θ : ℝ)
    (kr km : ℕ) :
    let a₀ : ℝ := min (min a θ) (1 / 200)
    ∀ (_ha₀a : a₀ ≤ a) (kb : ℕ) (k : ℕ) (_hk : max 1 (max kb (max kr km)) ≤ k) (t : ℝ)
      (_hk1 : 1 ≤ k) (j : ℕ) (y : Fin (j + 1) → ℤ) (_hy : StrictMono y) (i : Fin (j + 1))
      (hi : (↑i : ℕ) + 1 < j + 1)
      (_hgap : ((↑k : ℝ) ^ 20) ^ (-a₀) * scaleW μ ((↑k : ℝ) ^ 20) t + (↑(respShift μ k t) : ℝ) ≤
          (↑(y ⟨(↑i : ℕ) + 1, hi⟩) : ℝ) - (↑(y i) : ℝ)),
    let n : ℝ := (↑k : ℝ) ^ 20
    let W : ℝ := scaleW μ n t
    let d : ℕ := respShift μ k t
    let z : Fin (j + 1) → ℤ := fun (l : Fin (j + 1)) ↦ y l + (↑d : ℤ)
    let IA : Finset ℤ := Finset.image z {l : Fin (j + 1) | l ≤ i}
    let IB : Finset ℤ := Finset.image y {l : Fin (j + 1) | i < l}
    let _next : Fin (j + 1) := ⟨(↑i : ℕ) + 1, hi⟩
    ∀ (_hkR : 1 ≤ (↑k : ℝ)) (_hn : 1 ≤ n) (_hn0 : 0 < n) (_hW : 0 < W),
    ∀ w ∈ IA, ∀ w' ∈ IB, n ^ (-a) * W ≤ (↑w' : ℝ) - (↑w : ℝ) := by
  intro a₀ ha₀a kb k hk t hk1 j y hy i hi hgap n W d z IA IB next hkR hn hn0 hW w hw w' hw'
  obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hw
  obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hw'
  have hl' : l ≤ i := (Finset.mem_filter.mp hl).2
  have hr' : i < r := (Finset.mem_filter.mp hr).2
  have hnr : next ≤ r := by
    change i.val + 1 ≤ r.val
    exact Nat.succ_le_of_lt hr'
  have hyl : (y l : ℝ) ≤ y i := by exact_mod_cast hy.monotone hl'
  have hyr : (y next : ℝ) ≤ y r := by exact_mod_cast hy.monotone hnr
  change n ^ (-a) * W ≤ (y r : ℝ) - ((y l + (d : ℤ) : ℤ) : ℝ)
  rw [Int.cast_add, Int.cast_natCast]
  have hpow : n ^ (-a) ≤ n ^ (-a₀) := Real.rpow_le_rpow_of_exponent_le hn (by linarith)
  linarith [mul_le_mul_of_nonneg_right hpow hW.le]

/-- The proof of `noisyMin_one_move_of_useful_of_inputs`, stated with names for its long
hypotheses and its conclusion. -/
private theorem noisyMin_one_move_of_useful_of_inputs_core
    (h_response_coeff_bounds_of_useful : ResponseCoeffBoundsOfUsefulInput) (F : Measure ℝ≥0)
    [IsProbabilityMeasure F] (hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    NoisyMinOneMoveOfUsefulOfInputsConclusion P μ := by
  unfold NoisyMinOneMoveOfUsefulOfInputsConclusion
  obtain ⟨ζ, a, θ, Cr, hζ, hζ', ha, hθ, hCr, kr, hresp⟩ :=
    h_response_coeff_bounds_of_useful F hU P hP μ hμ
  obtain ⟨km, hmoment⟩ := layeredProfile_attain_moments_of_useful F hU P hP μ hμ
  obtain ⟨B, hB, htest⟩ := move_gaussian_test
  obtain ⟨S, hS, hsmooth⟩ := exists_minLagMean_gaussian_smoothing
  let a₀ := min (min a θ) (1 / 200)
  let β := a₀ / 20
  let C := Cr + 2 * Cr * B + S * Cr ^ 2
  have ha₀ : 0 < a₀ := lt_min (lt_min ha hθ) (by norm_num)
  have ha₀a : a₀ ≤ a := (min_le_left _ _).trans (min_le_left _ _)
  have ha₀θ : a₀ ≤ θ := (min_le_left _ _).trans (min_le_right _ _)
  have hβ : 0 < a - β := by dsimp [β]; linarith
  have hlim : Tendsto (fun k : ℕ => ((k : ℝ) ^ 20) ^ (a - β)) atTop atTop :=
    (tendsto_rpow_atTop hβ).comp ((tendsto_pow_atTop (by norm_num : (20 : ℕ) ≠ 0)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ)))
  obtain ⟨kb, hkb⟩ := eventually_atTop.mp (hlim.eventually_ge_atTop (3 : ℝ))
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨ζ, a₀, C, hζ, hζ', ha₀, min_le_right _ _, hC,
    max 1 (max kb (max kr km)), ?_⟩
  intro k hk t ht
  have hk1 : 1 ≤ k := (le_max_left _ _).trans hk
  have hkb' : kb ≤ k := (le_max_left _ _).trans ((le_max_right _ _).trans hk)
  have hkBoth : max kr km ≤ k := (le_max_right _ _).trans ((le_max_right _ _).trans hk)
  obtain ⟨hd', κR, hκRlo, hκRhi, hR⟩ := hresp k ((le_max_left _ _).trans hkBoth) t ht
  let κ := max 0 κR
  have hκ : 0 ≤ κ := le_max_left _ _
  have hκhi : κ ≤ Cr := max_le hCr.le hκRhi
  have hCrC : Cr ≤ C := by
    change Cr ≤ Cr + 2 * Cr * B + S * Cr ^ 2
    have h₁ : 0 ≤ 2 * Cr * B := by positivity
    have h₂ : 0 ≤ S * Cr ^ 2 := by positivity
    linarith
  refine ⟨κ, hκ, hκhi.trans hCrC, ?_⟩
  intro m hm hm' x hx ε he he' j _ _hj y hy hwin u v hv i hi hgap
  dsimp only
  cases j with
  | zero => exact Fin.elim0 i
  | succ j =>
    let n := (k : ℝ) ^ 20
    let W := scaleW μ n t
    let Q := scaleR μ n t
    let d := respShift μ k t
    let q := respTilt μ k t x
    let L := k ^ 19
    let z := fun l => y l + (d : ℤ)
    let IA := ((Finset.univ : Finset (Fin (j + 1))).filter fun l => l ≤ i).image z
    let IB := ((Finset.univ : Finset (Fin (j + 1))).filter fun l => i < l).image y
    let next : Fin (j + 1) := ⟨i.val + 1, hi⟩
    have hi' : i < next := by change i.val < i.val + 1; omega
    have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk1
    have hn : 1 ≤ n := one_le_pow₀ hkR
    have hn0 : 0 < n := zero_lt_one.trans_le hn
    have hW : 0 < W := scaleW_pos μ hn0 t
    have hQ : 0 < Q := (FPPLattice.Provider.scaleR_spec μ hn0 t).1
    have hd : 0 < (d : ℝ) := by
      exact_mod_cast (show 0 < d from zero_lt_one.trans_le hd')
    have he0 : 0 < ε := (Real.rpow_pos_of_pos hn0 _).trans_le he
    have hεQ : 0 < ε * Q := mul_pos he0 hQ
    have hvi : v i ≠ 0 := by
      intro hz
      have hh := hv i
      rw [hz, NNReal.coe_zero] at hh
      exact (not_le_of_gt (sq_pos_of_pos hεQ)) hh
    have hm1 : 1 ≤ m := (Nat.one_le_ceil_iff.mpr (by
      change 0 < n ^ (1 + ζ) / (k : ℝ) ^ 19
      positivity)).trans hm
    let G := fun ω w => (layeredProfile L m q ω w).toReal
    obtain ⟨_, _, _, hmom⟩ := hmoment k ((le_max_right _ _).trans hkBoth) t ht x hx m hm1
    obtain ⟨_, _, hG'⟩ := hmom 1 le_rfl
    have hG (w : ℤ) : Integrable (G · w) P := by
      apply (integrable_norm_iff
        (measurable_layeredProfile L m q w).ereal_toReal.aestronglyMeasurable).mp
      simpa only [Real.norm_eq_abs, Real.rpow_one] using (hG' w).1
    have hIA : IA.Nonempty := ⟨z i, Finset.mem_image.mpr ⟨i, by simp, rfl⟩⟩
    have hIB : IB.Nonempty := ⟨y next, Finset.mem_image.mpr ⟨next, by simp [hi'], rfl⟩⟩
    have hratio : 3 * n ^ β ≤ n ^ a := calc
      _ ≤ n ^ (a - β) * n ^ β :=
        mul_le_mul_of_nonneg_right (hkb k hkb') (Real.rpow_nonneg hn0.le _)
      _ = _ := by rw [← Real.rpow_add hn0]; ring_nf
    have hgap' : n ^ (-a₀) * W + (d : ℝ) ≤ (y next : ℝ) - y i := hgap
    have hdsmall : (d : ℝ) ≤ 2 * (n ^ β * W) := by
      have hnext : (y next : ℝ) ≤ n ^ β * W := (abs_le.mp (hwin next)).2
      have hleft : -(n ^ β * W) ≤ (y i : ℝ) := (abs_le.mp (hwin i)).1
      linarith [show 0 ≤ n ^ (-a₀) * W by positivity]
    have hwindow : ∀ w ∈ IA ∪ IB, |(w : ℝ)| ≤ n ^ a * W := by
      intro w hw
      rcases Finset.mem_union.mp hw with hw | hw
      · obtain ⟨l, _, rfl⟩ := Finset.mem_image.mp hw
        change |((y l + (d : ℤ) : ℤ) : ℝ)| ≤ _
        rw [Int.cast_add, Int.cast_natCast]
        calc
          _ ≤ |(y l : ℝ)| + |(d : ℝ)| := abs_add_le _ _
          _ ≤ 3 * n ^ β * W := by rw [abs_of_pos hd]; linarith [hwin l]
          _ ≤ _ := mul_le_mul_of_nonneg_right hratio hW.le
      · obtain ⟨l, _, rfl⟩ := Finset.mem_image.mp hw
        exact (hwin l).trans (mul_le_mul_of_nonneg_right (by
          linarith [show 0 ≤ n ^ β by positivity]) hW.le)
    have hspacing : ∀ w ∈ IA, ∀ w' ∈ IB, n ^ (-a) * W ≤ (w' : ℝ) - w := by
      exact noisyMin_one_move_of_useful_of_inputs_core_hspacing μ a θ kr km ha₀a kb k hk t hk1 j y
        hy i hi hgap hkR hn hn0 hW
    let A := ε ^ 2 * Q / B
    have hA : 0 < A := by dsimp [A]; positivity
    let φ := fun s => A * gaussianPDFReal 0 (v i) (Q * s)
    obtain ⟨hφ, hφlip⟩ := htest he0 he' hQ (hv i)
    let τ := Real.toNNReal (2 * κ * d)
    have hτ : (τ : ℝ) = 2 * κ * d := Real.coe_toNNReal _ (by positivity)
    apply noisyMin_move_of_conditioned_bound P G hG y hy i ⟨next, hi'⟩ d u v τ rfl
    dsimp only
    intro fA fB
    let U₀ := groupValue L m q IA fA 0
    let Ud := groupValue L m q IA fA d
    let V := groupValue L m q IB fB 0
    have h₀ := move_groupValue_integrable P hG hIA fA 0
    have hdI := move_groupValue_integrable P hG hIA fA (d : ℤ)
    have hVI := move_groupValue_integrable P hG hIB fB 0
    let J := ∫ ω, φ ((U₀ ω - V ω) / Q) ∂P
    have hJ : |J| ≤ 1 := by
      rw [← Real.norm_eq_abs]
      calc
        ‖J‖ ≤ ∫ _ω, (1 : ℝ) ∂P := norm_integral_le_of_norm_le (integrable_const _)
          (ae_of_all _ fun ω => by simpa only [Real.norm_eq_abs] using hφ ((U₀ ω - V ω) / Q))
        _ = 1 := by simp
    have hc : |κR - κ| ≤ Cr * n ^ (-a₀) := by
      rcases le_total κR 0 with h | h
      · rw [show κ = 0 from max_eq_left h, sub_zero, abs_of_nonpos h]
        linarith only [hκRlo]
      · rw [show κ = κR from max_eq_right h, sub_self, abs_zero]
        positivity
    let R := responseFunctional P L m d q Q IA IB fA fB φ
    have hclip : |R - κ * J| ≤ 2 * Cr * n ^ (-a₀) := by
      have h := hR m hm hm' x hx IA IB hIA hIB hwindow hspacing fA fB φ hφ hφlip
      have hp := Real.rpow_le_rpow_of_exponent_le hn (show -θ ≤ -a₀ by linarith)
      rw [show R - κ * J = (R - κR * J) + (κR - κ) * J by ring]
      calc
        _ ≤ |R - κR * J| + |(κR - κ) * J| := abs_add_le _ _
        _ ≤ Cr * n ^ (-θ) + Cr * n ^ (-a₀) * 1 := by
          rw [abs_mul]
          exact add_le_add h (mul_le_mul hc hJ (abs_nonneg _) (by positivity))
        _ ≤ _ := by linarith [mul_le_mul_of_nonneg_left hp hCr.le]
    have hspace := move_spatial_estimate P hd hQ hA IA IB fA fB (v i) hvi κ _
      h₀ hdI hVI hclip
    have hnoise := move_noise_estimate S hsmooth P h₀ hVI (v i) τ hvi
    let M₀ := ∫ c, minLagMean P U₀ V c ∂gaussianReal 0 (v i)
    let Md := ∫ c, minLagMean P Ud V c ∂gaussianReal 0 (v i)
    let Mτ := ∫ c, minLagMean P U₀ V c ∂gaussianReal 0 (v i + τ)
    let H := ∫ ω, gaussianPDFReal 0 (v i) (U₀ ω - V ω) ∂P
    change |M₀ - Md - (d : ℝ) * κ * H| ≤ d / A * (2 * Cr * n ^ (-a₀)) at hspace
    change |Mτ - M₀ + (τ : ℝ) / 2 * H| ≤ S * (v i : ℝ) ^ (-(3 : ℝ) / 2) * (τ : ℝ) ^ 2 / 8 at hnoise
    rw [show (τ : ℝ) / 2 = (d : ℝ) * κ by rw [hτ]; ring] at hnoise
    change |Mτ - Md| ≤ C * ((d : ℝ) / Q * ε ^ (-(2 : ℝ)) * n ^ (-a₀) +
      (d : ℝ) ^ 2 * (ε * Q) ^ (-(3 : ℝ)))
    have hscale : d / A * (2 * Cr * n ^ (-a₀)) =
        (2 * Cr * B) * ((d : ℝ) / Q * ε ^ (-(2 : ℝ)) * n ^ (-a₀)) := by
      rw [Real.rpow_neg he0.le, Real.rpow_two]
      dsimp [A]
      field_simp
    have hvar := move_variance_rpow_le hεQ (hv i) (r := -3) (by norm_num)
    have hτbound : (τ : ℝ) ^ 2 ≤ (2 * Cr * d) ^ 2 := by
      rw [hτ]
      exact pow_le_pow_left₀ (by positivity)
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hκhi (by norm_num)) hd.le) _
    have hnoiseBound : S * (v i : ℝ) ^ (-(3 : ℝ) / 2) * (τ : ℝ) ^ 2 / 8 ≤
        (S * Cr ^ 2) * ((d : ℝ) ^ 2 * (ε * Q) ^ (-(3 : ℝ))) := calc
      _ ≤ S * (ε * Q) ^ (-(3 : ℝ)) * (2 * Cr * d) ^ 2 / 8 := by
        exact div_le_div_of_nonneg_right
          (mul_le_mul (mul_le_mul_of_nonneg_left hvar hS.le) hτbound (by positivity) (by
          positivity))
          (by norm_num)
      _ = (S * Cr ^ 2) * ((d : ℝ) ^ 2 * (ε * Q) ^ (-(3 : ℝ))) / 2 := by ring
      _ ≤ _ := by exact div_le_self (by positivity) (by norm_num)
    rw [show Mτ - Md = (Mτ - M₀ + (d : ℝ) * κ * H) + (M₀ - Md - (d : ℝ) * κ * H) by ring]
    rw [hscale] at hspace
    refine (abs_add_le _ _).trans ((add_le_add (hnoise.trans hnoiseBound) hspace).trans ?_)
    rw [mul_add, add_comm (C * ((d : ℝ) / Q * ε ^ (-(2 : ℝ)) * n ^ (-a₀)))]
    have hSC : S * Cr ^ 2 ≤ C := by
      change S * Cr ^ 2 ≤ Cr + 2 * Cr * B + S * Cr ^ 2
      exact le_add_of_nonneg_left (by positivity)
    have hBC : 2 * Cr * B ≤ C := by
      change 2 * Cr * B ≤ Cr + 2 * Cr * B + S * Cr ^ 2
      exact (le_add_of_nonneg_left hCr.le).trans (le_add_of_nonneg_right (by positivity))
    exact add_le_add
      (mul_le_mul_of_nonneg_right hSC (by positivity))
      (mul_le_mul_of_nonneg_right hBC (by positivity))

/-- One spatial move (pl:3115–3119) and the corresponding increase of Gaussian variance
(pl:3123–3126), conditional on the coefficient bounds for the response. -/
theorem noisyMin_one_move_of_useful_of_inputs
    (h_response_coeff_bounds_of_useful : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
      (_hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
      (_hP : IsIIDWeights P F) (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
      ∃ ζ a θ C : ℝ, 0 < ζ ∧ ζ < 1 / 100 ∧ 0 < a ∧ 0 < θ ∧ 0 < C ∧ ∃ k₀ : ℕ,
        ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 1 → 1 ≤ respShift μ k t ∧ ∃ κ : ℝ,
        -(C * ((k : ℝ) ^ 20) ^ (-(min (min a θ) (1 / 200)))) ≤ κ ∧ κ ≤ C ∧
        ∀ m : ℕ, respLayers ζ k ≤ m → m < 2 * respLayers ζ k → ∀ x : ℝ, |x| ≤ 1 →
        ∀ IA IB : Finset ℤ, IA.Nonempty → IB.Nonempty →
        (∀ y ∈ IA ∪ IB, |(y : ℝ)| ≤ ((k : ℝ) ^ 20) ^ a * scaleW μ ((k : ℝ) ^ 20) t) →
        (∀ y ∈ IA, ∀ y' ∈ IB,
          ((k : ℝ) ^ 20) ^ (-a) * scaleW μ ((k : ℝ) ^ 20) t ≤ (y' : ℝ) - y) →
        ∀ fA fB : ℤ → ℝ, ∀ φ : ℝ → ℝ, (∀ c, |φ c| ≤ 1) → LipschitzWith 1 φ →
        |responseFunctional P (k ^ 19) m (respShift μ k t) (respTilt μ k t x)
            (scaleR μ ((k : ℝ) ^ 20) t) IA IB fA fB φ -
          κ * ∫ ω, φ ((groupValue (k ^ 19) m (respTilt μ k t x) IA fA 0 ω -
              groupValue (k ^ 19) m (respTilt μ k t x) IB fB 0 ω) /
                scaleR μ ((k : ℝ) ^ 20) t) ∂P| ≤
          C * ((k : ℝ) ^ 20) ^ (-θ))
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    ∃ ζ a₀ C : ℝ, 0 < ζ ∧ ζ < 1 / 100 ∧ 0 < a₀ ∧ a₀ ≤ 1 / 200 ∧ 0 < C ∧ ∃ k₀ : ℕ,
      ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 1 → ∃ κ : ℝ, 0 ≤ κ ∧ κ ≤ C ∧
      ∀ m : ℕ, respLayers ζ k ≤ m → m < 2 * respLayers ζ k → ∀ x : ℝ, |x| ≤ 1 →
      ∀ ε : ℝ, ((k : ℝ) ^ 20) ^ (-(3 * (a₀ / 20))) ≤ ε → ε ≤ 1 →
      ∀ (j : ℕ) [NeZero j], (j : ℝ) ≤ ((k : ℝ) ^ 20) ^ (a₀ / 20) →
      ∀ y : Fin j → ℤ, StrictMono y →
      (∀ l, |(y l : ℝ)| ≤ ((k : ℝ) ^ 20) ^ (a₀ / 20) * scaleW μ ((k : ℝ) ^ 20) t) →
      ∀ (u : Fin j → ℝ) (v : Fin j → ℝ≥0),
      (∀ l, (ε * scaleR μ ((k : ℝ) ^ 20) t) ^ 2 ≤ (v l : ℝ)) →
      ∀ l₀ : Fin j, ∀ hl₀ : (l₀ : ℕ) + 1 < j,
      (((k : ℝ) ^ 20) ^ (-a₀) * scaleW μ ((k : ℝ) ^ 20) t + respShift μ k t ≤
        (y ⟨l₀ + 1, hl₀⟩ : ℝ) - y l₀) →
      let G := fun (ω : Config 1) (y' : ℤ) =>
        (layeredProfile (k ^ 19) m (respTilt μ k t x) ω y').toReal
      |noisyMin P G (fun l => if l ≤ l₀ then y l + respShift μ k t else y l) u
          (fun l => if l = l₀ then v l + Real.toNNReal (2 * κ * respShift μ k t) else v l) -
        noisyMin P G y u v| ≤
      C * ((respShift μ k t : ℝ) / scaleR μ ((k : ℝ) ^ 20) t * ε ^ (-(2 : ℝ)) *
          ((k : ℝ) ^ 20) ^ (-a₀) +
        (respShift μ k t : ℝ) ^ 2 * (ε * scaleR μ ((k : ℝ) ^ 20) t) ^ (-(3 : ℝ))) :=
  noisyMin_one_move_of_useful_of_inputs_core h_response_coeff_bounds_of_useful F hU P hP μ hμ

end FPPCurvature
