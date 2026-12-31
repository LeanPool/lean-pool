/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianHermiteFredholmApproximation
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.HermiteMultitimeMultipliers
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.HermiteExtendedFiniteKernel
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-! # Brownian hermite fredholm law -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators
open scoped NNReal

namespace PathLaws

/-- Bounded signed cell weights and their defects have exact normalized masses,
including on zero-volume cells, by `integral_sub` and `Measure.restrict_eq_zero`. -/
theorem cell_average_signed_defect_masses {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] (S : Set X) (q : X → ℝ)
    (hq : Measurable q) (L : ℝ) (hqL : ∀ x, |q x| ≤ L) :
    let v := (μ S).toReal
    let d := (∫ x in S, 1 - q x ∂μ) / v
    IntegrableOn q S μ ∧ IntegrableOn (fun x => 1 - q x) S μ ∧
      v * d = (∫ x in S, 1 - q x ∂μ) ∧
      v * (1 - d) = (∫ x in S, q x ∂μ) ∧
      |v * d| ≤ (1 + L) * v := by
  intro v d
  -- Bounded measurability gives both cell integrability certificates.
  have hqInt : Integrable q (μ.restrict S) := Integrable.of_bound hq.aestronglyMeasurable L
    (ae_of_all _ fun x => by simpa only [Real.norm_eq_abs] using hqL x)
  have h1 : Integrable (fun _ : X => (1 : ℝ)) (μ.restrict S) := integrable_const _
  have hdInt := h1.sub hqInt
  have hconst : (∫ _ : X in S, (1 : ℝ) ∂μ) = v := by simp [v, measureReal_def]
  -- At zero volume the restricted measure and hence the defect mass vanish.
  have hd : v * d = ∫ x in S, 1 - q x ∂μ := by
    by_cases hz : v = 0
    · have hS : μ S = 0 := by
        have hh : (μ S).toReal = 0 := hz
        rw [ENNReal.toReal_eq_zero_iff] at hh
        exact hh.resolve_right (measure_ne_top μ S)
      simp [hz, Measure.restrict_eq_zero.mpr hS]
    · exact mul_div_cancel₀ _ hz
  refine ⟨hqInt, hdInt, hd, ?_, ?_⟩
  -- Subtracting the defect recovers the multiplier mass.
  · rw [mul_sub, mul_one, hd, integral_sub h1 hqInt, hconst]
    ring
  -- Integrating the pointwise absolute bound controls the signed defect mass.
  · rw [hd]
    simpa [Real.norm_eq_abs, v, measureReal_def, Measure.restrict_apply_univ] using
      (norm_integral_le_of_norm_le_const (μ := μ.restrict S)
        (f := fun x => 1 - q x) (C := 1 + L) (ae_of_all _ fun x => by
          rw [Real.norm_eq_abs]
          exact (abs_sub _ _).trans (by rw [abs_one]; exact add_le_add_right (hqL x) 1)))

/-- The positive-clock free propagation has a separable Gaussian envelope on
the whole real line, by the factorization in `symmetricGaussianTransition_apply`. -/
theorem symmetricGaussianTransition_full_line_envelope (r : ℝ) (h₀ : 0 < r) (h₁ : r < 1) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      Integrable (fun x : ℝ => (Real.exp (-c * x ^ 2)) ^ 2) ∧
      ∀ x y : ℝ,
        0 ≤ symmetricGaussianTransition r x y (by nlinarith) ∧
        symmetricGaussianTransition r x y (by nlinarith) ≤
          C * Real.exp (-c * x ^ 2) * Real.exp (-c * y ^ 2) := by
  -- Compare the two quadratic coefficients in the factored exponent.
  let C := (Real.sqrt (2 * Real.pi * (1 - r ^ 2)))⁻¹
  let a := (1 + r) / (8 * (1 - r))
  let b := (1 - r) / (8 * (1 + r))
  have hvar : 0 < 1 - r ^ 2 := by nlinarith
  have hC : 0 < C := by
    dsimp [C]
    positivity
  have hb : 0 < b := by
    dsimp [b]
    positivity
  have hab : b ≤ a := by
    dsimp [a, b]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).2
    nlinarith
  refine ⟨C, 2*b, hC, by positivity, ?_, ?_⟩
  · have h := integrable_exp_neg_mul_sq (show 0 < 4*b by positivity)
    convert h using 1
    funext x
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  -- Replace both quadratic coefficients by the smaller one and separate the variables.
  intro x y
  rw [symmetricGaussianTransition_apply r x y h₀ h₁, neg_div]
  change 0 ≤ C * Real.exp (-a * (x-y)^2 - b * (x+y)^2) ∧
    C * Real.exp (-a * (x-y)^2 - b * (x+y)^2) ≤ _
  refine ⟨by positivity, ?_⟩
  rw [mul_assoc, ← Real.exp_add]
  apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hC.le
  have h := mul_le_mul_of_nonneg_right hab (sq_nonneg (x-y))
  linarith [show b*(x-y)^2 + b*(x+y)^2 = 2*b*x^2 + 2*b*y^2 by ring]


/-- Propagating the initial and terminal mode factors gives the occupied term,
with the clock coefficients from `integral_symmetricGaussianTransition_hermiteMode_clock`. -/
theorem hermiteOccupied_endpoint_factors (N : ℕ) (s₀ sᵢ sⱼ sₖ x y : ℝ) :
    (∑ m ∈ Finset.range N,
      (Real.exp (-(m : ℝ) * (sₖ - sᵢ)) * hermiteMode m x) *
      (Real.exp ((m : ℝ) * (sₖ - s₀)) *
        (Real.exp (-(m : ℝ) * (sⱼ - s₀)) * hermiteMode m y))) =
      hermiteOccupied N (sⱼ - sᵢ) x y := by
  -- Combine the two propagation exponents with the clock normalization.
  unfold hermiteOccupied
  apply Finset.sum_congr rfl
  intro m _
  rw [show Real.exp (-(m : ℝ) * (sⱼ - sᵢ)) =
      Real.exp (-(m : ℝ) * (sₖ - sᵢ)) *
        (Real.exp ((m : ℝ) * (sₖ - s₀)) * Real.exp (-(m : ℝ) * (sⱼ - s₀))) by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring]
  ring

/-- Multiplication by the stationary Gaussian square root conjugates a weighted
overlap to the symmetric kernel, by `symmetricGaussianTransition` and
`integral_gaussianReal_eq_integral_smul` and `stationary_sqrt_conjugation`. -/
theorem integral_symmetricGaussianTransition_weighted_overlap
    (r x : ℝ) (hr : r ^ 2 < 1) (F : ℝ → ℝ)
    (hF : Integrable F (gaussianReal (r * x) ⟨1 - r ^ 2, (sub_pos.mpr hr).le⟩)) :
    Integrable (fun y => symmetricGaussianTransition r x y hr *
      (Real.sqrt (gaussianPDFReal 0 1 y) * F y)) ∧
    (∫ y, symmetricGaussianTransition r x y hr *
      (Real.sqrt (gaussianPDFReal 0 1 y) * F y)) =
      Real.sqrt (gaussianPDFReal 0 1 x) *
        ∫ y, F y ∂gaussianReal (r * x) ⟨1 - r ^ 2, (sub_pos.mpr hr).le⟩ := by
  let v : ℝ≥0 := ⟨1 - r ^ 2, (sub_pos.mpr hr).le⟩
  have hv : v ≠ 0 := by
    intro h
    have he := congrArg NNReal.toReal h
    change 1 - r ^ 2 = 0 at he
    linarith
  -- Move the weighted Gaussian integrand onto Lebesgue measure.
  have hi : Integrable (fun y => gaussianPDFReal (r * x) v y * F y) := by
    have hh := hF
    change Integrable F (gaussianReal (r * x) v) at hh
    rw [gaussianReal_of_var_ne_zero _ hv,
      integrable_withDensity_iff_integrable_smul' (measurable_gaussianPDF _ _)
        (ae_of_all _ fun _ => gaussianPDF_lt_top)] at hh
    simpa only [toReal_gaussianPDF, smul_eq_mul] using hh
  -- Cancel the conjugating exponential against the stationary square root.
  have hpoint (y : ℝ) : symmetricGaussianTransition r x y hr *
      (Real.sqrt (gaussianPDFReal 0 1 y) * F y) =
      Real.sqrt (gaussianPDFReal 0 1 x) * (gaussianPDFReal (r * x) v y * F y) := by
    unfold symmetricGaussianTransition
    change Real.exp ((y ^ 2 - x ^ 2) / 4) * gaussianPDFReal (r * x) v y *
      (Real.sqrt (gaussianPDFReal 0 1 y) * F y) = _
    rw [show Real.sqrt (gaussianPDFReal 0 1 x) =
      Real.exp ((y ^ 2 - x ^ 2) / 4) * Real.sqrt (gaussianPDFReal 0 1 y) from
      (stationary_sqrt_conjugation x y).symm]
    ring
  simp_rw [hpoint]
  refine ⟨hi.const_mul _, ?_⟩
  rw [integral_const_mul]
  congr 1
  exact (integral_gaussianReal_eq_integral_smul (f := F) (μ := r * x) hv).symm

/-- The positive increment has correlation squared below one, by
`brownian_normalized_variance`. -/
theorem brownianClockRatio_sq_lt_one {a b : ℝ≥0} (ha : 0 < a) (hab : a < b) :
    (Real.sqrt (a : ℝ) / Real.sqrt (b : ℝ)) ^ 2 < 1 := by
  -- The clock increment has strictly positive normalized variance.
  have hv := brownian_normalized_variance ha hab
  have hpos : 0 < ((b - a) / b : ℝ≥0) := div_pos (tsub_pos_of_lt hab) (ha.trans hab)
  exact sub_pos.mp (hv ▸ NNReal.coe_pos.mpr hpos)

/-- The actual Brownian history multiplier determinant in symmetric Gaussian
coordinates, from `brownianChamberEntranceHistoryLaw_hermite_multitime_bounded_multiplier`.
The chamber law is the DOV `SS:brownian` entrance law. Its adjacent
correlations are the half-log clock ratios by
`brownian_normalized_correlation_clock`. -/
theorem brownianChamberEntranceHistoryLaw_symmetric_hermite_multiplier (n k : ℕ)
    (t : ℕ → ℝ≥0) (ht : 0 < t 0) (hs : StrictMono (fun l : Fin (k + 1) => t l))
    (K : ℝ) (hK : 1 ≤ K)
    (q : Fin (k + 1) → ℝ → ℝ) (hq : ∀ l, Measurable (q l))
    (hqK : ∀ l x, |q l x| ≤ K) :
    ∃ g : Fin (k + 1) → Fin n → ℝ → ℝ,
      (∀ i, g 0 i = hermiteMode i) ∧
      (∀ l i, Measurable (g l i)) ∧
      (∀ (l : Fin k) i x,
        let r := Real.sqrt (t l.castSucc : ℝ) / Real.sqrt (t l.succ : ℝ)
        let hr : r ^ 2 < 1 := brownianClockRatio_sq_lt_one
          (ht.trans_le (hs.monotone (Fin.zero_le l.castSucc))) (hs Fin.castSucc_lt_succ)
        Integrable (fun y => symmetricGaussianTransition r x y hr *
          (g l.castSucc i y * q l.castSucc y)) ∧
        g l.succ i x = ∫ y, symmetricGaussianTransition r x y hr *
          (g l.castSucc i y * q l.castSucc y)) ∧
      (∀ i j : Fin n, Integrable (fun y =>
        (g (Fin.last k) i y * q (Fin.last k) y) * hermiteMode j y)) ∧
      Integrable (fun Y => ∏ l : Fin (k + 1), ∏ i : Fin n,
        q l ((Y l).val i / Real.sqrt (t l : ℝ))) (brownianChamberEntranceHistoryLaw n t (k + 1)) ∧
      (∫ Y, ∏ l : Fin (k + 1), ∏ i : Fin n,
        q l ((Y l).val i / Real.sqrt (t l : ℝ)) ∂brownianChamberEntranceHistoryLaw n t (k + 1)) =
        (∏ l : Fin k, ∏ i : Fin n, (Real.sqrt (t l.succ : ℝ) /
          Real.sqrt (t l.castSucc : ℝ)) ^ i.val) *
          (Matrix.of fun i j : Fin n => ∫ y,
            (g (Fin.last k) i y * q (Fin.last k) y) * hermiteMode j y).det := by
  classical
  -- Take the actual polynomial overlaps from the chamber law.
  obtain ⟨f, hf₀, hfmeas, hfstep, hfend, hExpInt, hExp⟩ :=
    brownianChamberEntranceHistoryLaw_hermite_multitime_bounded_multiplier n k t ht hs K hK q hq hqK
  let ϕ (y : ℝ) := Real.sqrt (gaussianPDFReal 0 1 y)
  let g (l : Fin (k + 1)) (i : Fin n) (y : ℝ) := ϕ y * f l i y
  have hmode (i : Fin n) (y : ℝ) : hermiteMode i y = ϕ y * hermitePolynomialMode i y := by
    unfold ϕ hermiteMode hermitePolynomialMode
    ring
  refine ⟨g, ?_, ?_, ?_, ?_, hExpInt, ?_⟩
  · intro i
    funext y
    rw [hmode]
    simp only [g, hf₀]
  · exact fun l i => (Real.continuous_sqrt.measurable.comp
      (measurable_gaussianPDFReal 0 1)).mul (hfmeas l i)
  · -- Conjugate each adjacent Gaussian integral and preserve its integrability.
    intro l i x r hr
    let v : ℝ≥0 := ⟨1 - r ^ 2, (sub_pos.mpr hr).le⟩
    have hv : v = (t l.succ - t l.castSucc) / t l.succ := by
      apply NNReal.eq
      exact (brownian_normalized_variance (ht.trans_le (hs.monotone (Fin.zero_le l.castSucc)))
        (hs Fin.castSucc_lt_succ)).symm
    have hi : Integrable (fun y => f l.castSucc i y * q l.castSucc y)
        (gaussianReal (r * x) v) := by
      rw [hv]
      exact (hfstep l i x).1
    have h := integral_symmetricGaussianTransition_weighted_overlap r x hr _ hi
    simp only [g, mul_assoc] at ⊢
    refine ⟨h.1, ?_⟩
    rw [h.2]
    change ϕ x * f l.succ i x = ϕ x * (∫ y, f l.castSucc i y * q l.castSucc y
      ∂gaussianReal (r * x) v)
    rw [hv, (hfstep l i x).2]
  · -- Two stationary square roots restore the density in the terminal overlap.
    intro i j
    have hv : (1 : ℝ≥0) ≠ 0 := one_ne_zero
    have hpoint (y : ℝ) : (g (Fin.last k) i y * q (Fin.last k) y) * hermiteMode j y =
        gaussianPDFReal 0 1 y * ((f (Fin.last k) i y * q (Fin.last k) y) *
          hermitePolynomialMode j y) := by
      rw [hmode]
      unfold g ϕ
      calc
        _ = (Real.sqrt (gaussianPDFReal 0 1 y)) ^ 2 *
            ((f (Fin.last k) i y * q (Fin.last k) y) * hermitePolynomialMode j y) := by ring
        _ = _ := by rw [Real.sq_sqrt (gaussianPDFReal_nonneg 0 1 y)]
    have hi := hfend i j
    rw [gaussianReal_of_var_ne_zero _ hv,
      integrable_withDensity_iff_integrable_smul' (measurable_gaussianPDF _ _)
        (ae_of_all _ fun _ => gaussianPDF_lt_top)] at hi
    simpa only [hpoint, toReal_gaussianPDF, smul_eq_mul] using hi
  · -- Apply the same terminal density conversion to every determinant entry.
    rw [hExp]
    congr 2
    ext i j
    simp only [Matrix.of_apply, hmode, g, ϕ]
    rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
    simp only [smul_eq_mul]
    apply integral_congr_ae
    filter_upwards [] with y
    calc
      _ = (Real.sqrt (gaussianPDFReal 0 1 y)) ^ 2 *
          ((f (Fin.last k) i y * q (Fin.last k) y) * hermitePolynomialMode j y) := by
        rw [Real.sq_sqrt (gaussianPDFReal_nonneg 0 1 y)]
      _ = _ := by ring
/-- A finite family of clock differences has one square-integrable separable
envelope for the actual kernel, by `hermiteMode_orthonormal` and
`symmetricGaussianTransition_full_line_envelope`. The bound also permits any
nonnegative truncation of the free transition. -/
theorem hermiteExtendedFiniteKernel_family_envelope {I : Type*} [Finite I]
    (N : ℕ) (d : I → ℝ) :
    ∃ (w : ℝ → ℝ) (C : ℝ), Measurable w ∧ (∀ x, 0 < w x) ∧
      Integrable (fun x => w x ^ 2) ∧ 0 ≤ C ∧
      (∀ i x y, |hermiteExtendedFiniteKernel N (d i) x y| ≤ C * w x * w y) ∧
      ∀ i x y, (hd : 0 < d i) → ∀ z : ℝ, 0 ≤ z →
        z ≤ symmetricGaussianTransition (Real.exp (-d i)) x y
          (by have hp := Real.exp_pos (-d i)
              have hl := Real.exp_lt_one_iff.mpr (neg_neg_of_pos hd)
              nlinarith) →
        |hermiteOccupied N (d i) x y - z| ≤ C * w x * w y := by
  classical
  let _ := Fintype.ofFinite I
  -- Choose one Gaussian bound for each positive gap, with a Gaussian at the remaining indices.
  have hex (i : I) : ∃ c A : ℝ, 0 < c ∧ 0 < A ∧
      Integrable (fun x : ℝ => Real.exp (-c * x ^ 2) ^ 2) ∧
      ∀ x y, (hd : 0 < d i) →
        0 ≤ symmetricGaussianTransition (Real.exp (-d i)) x y
          (by have hp := Real.exp_pos (-d i)
              have hl := Real.exp_lt_one_iff.mpr (neg_neg_of_pos hd)
              nlinarith) ∧
        symmetricGaussianTransition (Real.exp (-d i)) x y
          (by have hp := Real.exp_pos (-d i)
              have hl := Real.exp_lt_one_iff.mpr (neg_neg_of_pos hd)
              nlinarith) ≤ A * Real.exp (-c * x ^ 2) * Real.exp (-c * y ^ 2) := by
    by_cases hi : 0 < d i
    · obtain ⟨A, c, hA, hc, hci, hbound⟩ := symmetricGaussianTransition_full_line_envelope
        (Real.exp (-d i)) (Real.exp_pos _) (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hi))
      exact ⟨c, A, hc, hA, hci, fun x y _ => hbound x y⟩
    · refine ⟨1, 1, one_pos, one_pos, ?_, fun _ _ h => (hi h).elim⟩
      convert integrable_exp_neg_mul_sq (show (0 : ℝ) < 2 by norm_num) using 1
      funext x
      rw [pow_two, ← Real.exp_add]
      congr 1
      ring
  choose c A _ hA hcint hfree using hex
  let V (x : ℝ) := Real.exp (-x ^ 2) ^ 2 +
    (∑ m ∈ Finset.range N, hermiteMode m x ^ 2) +
    ∑ i, Real.exp (-c i * x ^ 2) ^ 2
  let w (x : ℝ) := Real.sqrt (V x)
  let C := ∑ i : I, ((∑ m ∈ Finset.range N, Real.exp (-(m : ℝ) * d i)) + A i)
  have hV (x : ℝ) : 0 < V x := by
    unfold V
    positivity
  have hw (x : ℝ) : 0 < w x := Real.sqrt_pos.mpr (hV x)
  have hsq (x : ℝ) : w x ^ 2 = V x := Real.sq_sqrt (hV x).le
  have hmode (x : ℝ) (m : ℕ) (hm : m ∈ Finset.range N) : |hermiteMode m x| ≤ w x := by
    -- Each mode square is a summand in the envelope square.
    have h := Finset.single_le_sum (f := fun j => hermiteMode j x ^ 2)
      (fun j _ => sq_nonneg (hermiteMode j x)) hm
    rw [← sq_abs] at h
    apply (sq_le_sq₀ (abs_nonneg _) (hw x).le).mp
    rw [hsq]
    unfold V
    linarith [sq_nonneg (Real.exp (-x ^ 2)),
      Finset.sum_nonneg (fun i (_ : i ∈ Finset.univ) => sq_nonneg (Real.exp (-c i * x ^ 2)))]
  have hgauss (x : ℝ) (i : I) : Real.exp (-c i * x ^ 2) ≤ w x := by
    have h := Finset.single_le_sum (f := fun j => Real.exp (-c j * x ^ 2) ^ 2)
      (fun j _ => sq_nonneg (Real.exp (-c j * x ^ 2))) (Finset.mem_univ i)
    apply (sq_le_sq₀ (Real.exp_nonneg _) (hw x).le).mp
    rw [hsq]
    unfold V
    linarith [sq_nonneg (Real.exp (-x ^ 2)),
      Finset.sum_nonneg (fun m (_ : m ∈ Finset.range N) => sq_nonneg (hermiteMode m x))]
  have hocc (i : I) (x y : ℝ) : |hermiteOccupied N (d i) x y| ≤
      (∑ m ∈ Finset.range N, Real.exp (-(m : ℝ) * d i)) * w x * w y := by
    -- Factor the common envelope out of the absolute occupied sum.
    unfold hermiteOccupied
    simp only [Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m hm => ?_)
    simp only [abs_mul, abs_of_pos (Real.exp_pos _)]
    gcongr
    · exact hmode x m hm
    · exact hmode y m hm
  have hCi (i : I) :
      (∑ m ∈ Finset.range N, Real.exp (-(m : ℝ) * d i)) + A i ≤ C :=
    Finset.single_le_sum (f := fun j => (∑ m ∈ Finset.range N, Real.exp (-(m : ℝ) * d j)) + A j)
      (fun j _ => add_nonneg (Finset.sum_nonneg fun _ _ => Real.exp_nonneg _)
      (hA j).le) (Finset.mem_univ i)
  have hcut (i : I) (x y z : ℝ) (hz : 0 ≤ z)
      (hle : z ≤ A i * Real.exp (-c i * x ^ 2) * Real.exp (-c i * y ^ 2)) :
      |hermiteOccupied N (d i) x y - z| ≤ C * w x * w y := by
    have hz' : z ≤ A i * w x * w y := hle.trans (mul_le_mul (mul_le_mul_of_nonneg_left (hgauss x i)
      (hA i).le)
      (hgauss y i) (Real.exp_nonneg _) (mul_nonneg (hA i).le (hw x).le))
    calc
      _ ≤ |hermiteOccupied N (d i) x y| + |z| := abs_sub _ _
      _ ≤ _ + A i * w x * w y := add_le_add (hocc i x y) (by simpa [abs_of_nonneg hz] using hz')
      _ ≤ C * w x * w y := by
        rw [← add_mul, ← add_mul]
        gcongr
        exact hCi i
  refine ⟨w, C, ?_, hw, ?_, ?_, ?_, ?_⟩
  · unfold w V hermiteMode gaussianPDFReal
    fun_prop
  · -- Integrate the envelope square as a finite sum of mode squares and Gaussians.
    have hbase : Integrable (fun x : ℝ => Real.exp (-x ^ 2) ^ 2) := by
      convert integrable_exp_neg_mul_sq (show (0 : ℝ) < 2 by norm_num) using 1
      funext x
      rw [pow_two, ← Real.exp_add]
      congr 1
      ring
    simp_rw [hsq]
    exact (hbase.add (integrable_finsetSum _ fun m _ => by
      simpa only [pow_two] using (hermiteMode_orthonormal m m).1)).add
        (integrable_finsetSum _ fun i _ => hcint i)
  · unfold C
    exact Finset.sum_nonneg fun i _ =>
      add_nonneg (Finset.sum_nonneg fun _ _ => Real.exp_nonneg _) (hA i).le
  · -- The actual free term occurs precisely at positive separation.
    intro i x y
    by_cases hi : 0 < d i
    · rw [hermiteExtendedFiniteKernel_pos N _ _ _ hi]
      exact hcut i x y _ (hfree i x y hi).1 (hfree i x y hi).2
    · rw [hermiteExtendedFiniteKernel_nonpos N _ _ _ (le_of_not_gt hi)]
      simpa only [sub_zero] using hcut i x y 0 le_rfl (mul_nonneg (mul_nonneg (hA i).le
        (Real.exp_nonneg _)) (Real.exp_nonneg _))
  · exact fun i x y hi z hz hle => hcut i x y z hz (hle.trans (hfree i x y hi).2)

/-- The scalar factor of the actual multiplier determinant is the product of
the initial row normalizations, by `hermite_history_telescope` and
`brownian_normalized_correlation_clock`. -/
theorem brownian_hermite_endpoint_clock_factor (N k : ℕ) (t : ℕ → ℝ≥0)
    (ht : 0 < t 0) (hs : StrictMono (fun l : Fin (k + 1) => t l)) :
    let s j := Real.log (t j : ℝ) / 2
    (∏ l : Fin k, ∏ m : Fin N, (Real.sqrt (t l.succ : ℝ) /
      Real.sqrt (t l.castSucc : ℝ)) ^ m.val) =
      ∏ m : Fin N, Real.exp ((m.val : ℝ) * (s k - s 0)) := by
  intro s
  rw [Finset.prod_comm]
  apply Finset.prod_congr rfl
  intro m _
  -- Telescope the ratios at each mode separately.
  let v (i : ℕ) := Real.sqrt (t i : ℝ) ^ m.val
  have hpos (i : ℕ) (hi : i ≤ k) : 0 < t i :=
    ht.trans_le (hs.monotone (Fin.zero_le (⟨i, by omega⟩ : Fin (k + 1))))
  have hv (i : ℕ) (hi : i ≤ k) : v i ≠ 0 :=
    pow_ne_zero _ (Real.sqrt_pos.mpr (NNReal.coe_pos.mpr (hpos i hi))).ne'
  have he := hermite_history_telescope v k (fun i hi => hv i hi.le)
  apply (mul_right_inj' (hv 0 (Nat.zero_le _))).mp
  let u (i : ℕ) := (Real.sqrt (t (i + 1) : ℝ) / Real.sqrt (t i : ℝ)) ^ m.val
  change v 0 * (∏ i : Fin k, u i.val) = _
  rw [Fin.prod_univ_eq_prod_range]
  calc
    v 0 * (∏ i ∈ Finset.range k, (Real.sqrt (t (i + 1) : ℝ) / Real.sqrt (t i : ℝ)) ^ m.val)
        = v k := by simpa only [v, div_pow] using he
    _ = v 0 * Real.exp ((m.val : ℝ) * (s k - s 0)) := by
      -- Express the endpoint ratio in half-log clock coordinates.
      have h := brownian_normalized_correlation_clock (hpos k le_rfl) ht
      change Real.sqrt (t k : ℝ) / Real.sqrt (t 0 : ℝ) = Real.exp (-(s 0 - s k)) at h
      rw [show -(s 0 - s k) = s k - s 0 by ring] at h
      rw [Real.exp_natCast_mul, ← h, div_pow]
      rw [← mul_div_assoc]
      exact (mul_div_cancel_left₀ (v k) (hv 0 (Nat.zero_le _))).symm

/-- The closed spatial boxes used for the Fredholm exhaustion. -/
def fredholmBox (n : ℕ) : Set ℝ := Icc (-((n : ℝ) + 1)) ((n : ℝ) + 1)

/-- Every fixed spatial coordinate eventually belongs to the Fredholm boxes,
by `exists_nat_ge` and `eventually_ge_atTop`. -/
theorem eventually_mem_fredholmBox (x : ℝ) : ∀ᶠ n : ℕ in atTop, x ∈ fredholmBox n := by
  -- A radius past the absolute value contains the point at every later radius.
  obtain ⟨N, hN⟩ := exists_nat_ge |x|
  filter_upwards [eventually_ge_atTop N] with n hn
  have hn' : (N : ℝ) ≤ n := by exact_mod_cast hn
  exact abs_le.mp (hN.trans (hn'.trans (by linarith)))

/-- Box exhaustion by `tendsto_integral_of_dominated_convergence`. -/
theorem tendsto_fredholmBox_integral (F : ℕ → ℝ → ℝ) (f b : ℝ → ℝ)
    (hF : ∀ n, Measurable (F n)) (hf : Measurable f) (hb : Integrable b)
    (hbound : ∀ n x, x ∈ fredholmBox n → |F n x| ≤ b x)
    (hlim : ∀ x, Tendsto (fun n => F n x) atTop (nhds (f x))) :
    Integrable f ∧ (∀ n, IntegrableOn (F n) (fredholmBox n)) ∧
    Tendsto (fun n => ∫ x in fredholmBox n, F n x) atTop (nhds (∫ x, f x)) := by
  -- Apply dominated convergence to the integrands extended by zero.
  let G (n : ℕ) := (fredholmBox n).indicator (F n)
  have hm (n : ℕ) : Measurable (G n) := (hF n).indicator measurableSet_Icc
  have hl (x : ℝ) : Tendsto (fun n => G n x) atTop (nhds (f x)) :=
    (hlim x).congr' ((eventually_mem_fredholmBox x).mono fun n hx => (indicator_of_mem hx _).symm)
  have hb₀ (x : ℝ) : 0 ≤ b x := by
    obtain ⟨n, hn⟩ := (eventually_mem_fredholmBox x).exists
    exact (abs_nonneg _).trans (hbound n x hn)
  have hGb (n : ℕ) (x : ℝ) : ‖G n x‖ ≤ b x := by
    by_cases hx : x ∈ fredholmBox n
    · simpa only [G, indicator_of_mem hx, Real.norm_eq_abs] using hbound n x hx
    · simpa only [G, indicator_of_notMem hx, norm_zero] using hb₀ x
  refine ⟨hb.mono' hf.aestronglyMeasurable (ae_of_all _ fun x =>
      le_of_tendsto (hl x).norm (Eventually.of_forall fun n => hGb n x)), ?_, ?_⟩
  · intro n
    exact (integrable_indicator_iff measurableSet_Icc).mp
      (hb.mono' (hm n).aestronglyMeasurable (ae_of_all _ (hGb n)))
  · simpa only [G, integral_indicator (s := fredholmBox _) measurableSet_Icc] using
      (tendsto_integral_of_dominated_convergence (μ := volume) b (fun n => (hm
        n).aestronglyMeasurable)
        hb (fun n => ae_of_all _ (hGb n)) (ae_of_all _ hl))

/-- A bounded signed multiplier preserves the Gaussian convolution envelope and
box limit, by `tendsto_fredholmBox_integral`. -/
theorem compact_signed_mode_convolution_limit
    (P : ℝ → ℝ → ℝ) (hP : ∀ x, Measurable (P x))
    (W : ℝ → ℝ) (hW : ∀ x, 0 ≤ W x) (hWi : Integrable (fun x => W x ^ 2))
    (C D L : ℝ) (hC : 0 ≤ C) (hD : 0 ≤ D) (hL : 0 ≤ L)
    (hPbound : ∀ x y, |P x y| ≤ C * W x * W y)
    (q : ℝ → ℝ) (hq : Measurable q) (hqL : ∀ x, |q x| ≤ L)
    (F : ℕ → ℝ → ℝ) (f G : ℝ → ℝ) (Gn : ℕ → ℝ → ℝ)
    (hF : ∀ n, Measurable (F n)) (hf : Measurable f)
    (hFb : ∀ n x, x ∈ fredholmBox n → |F n x| ≤ D * W x)
    (hFl : ∀ x, Tendsto (fun n => F n x) atTop (nhds (f x)))
    (hGn : ∀ n x, x ∈ fredholmBox n → Gn n x = ∫ z in fredholmBox n, P x z * q z * F n z)
    (hG : ∀ x, G x = ∫ z, P x z * q z * f z) :
    (∀ x, Integrable (fun z => P x z * q z * f z)) ∧
    (∀ n x, IntegrableOn (fun z => P x z * q z * F n z) (fredholmBox n)) ∧
    (∀ n x, x ∈ fredholmBox n → |Gn n x| ≤ (C * L * D * ∫ z, W z ^ 2) * W x) ∧
    ∀ x, Tendsto (fun n => Gn n x) atTop (nhds (G x)) := by
  -- Bound each signed integrand by the integrable square envelope.
  have hb (n x z) (hz : z ∈ fredholmBox n) :
      |P x z * q z * F n z| ≤ (C * L * D * W x) * W z ^ 2 := by
    rw [abs_mul, abs_mul]
    calc
      _ ≤ (C * W x * W z) * L * (D * W z) :=
        mul_le_mul (mul_le_mul (hPbound x z) (hqL z) (abs_nonneg _)
          (mul_nonneg (mul_nonneg hC (hW x)) (hW z)))
          (hFb n z hz) (abs_nonneg _)
          (mul_nonneg (mul_nonneg (mul_nonneg hC (hW x)) (hW z)) hL)
      _ = _ := by ring
  have hc (x : ℝ) := tendsto_fredholmBox_integral (fun n z => P x z * q z * F n z)
    (fun z => P x z * q z * f z) (fun z => (C * L * D * W x) * W z ^ 2)
    (fun n => ((hP x).mul hq).mul (hF n)) (((hP x).mul hq).mul hf)
    (hWi.const_mul _) (fun n z => hb n x z) (fun z => (hFl z).const_mul _)
  refine ⟨fun x => (hc x).1, fun n x => (hc x).2.1 n, ?_, ?_⟩
  · -- Integrate the envelope over the box and then over the whole line.
    intro n x hx
    rw [hGn n x hx]
    calc
      _ ≤ ∫ z in fredholmBox n, |P x z * q z * F n z| := abs_integral_le_integral_abs
      _ ≤ ∫ z in fredholmBox n, (C * L * D * W x) * W z ^ 2 :=
        setIntegral_mono_on ((hc x).2.1 n).abs (hWi.const_mul _).integrableOn measurableSet_Icc
          (fun z hz => hb n x z hz)
      _ ≤ ∫ z, (C * L * D * W x) * W z ^ 2 :=
        setIntegral_le_integral (hWi.const_mul _) (ae_of_all _ fun z =>
          mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hC hL) hD) (hW x)) (sq_nonneg _))
      _ = _ := by rw [integral_const_mul]; ring
  · -- The same compact integrals converge to the full-line pairing.
    intro x
    rw [hG x]
    exact (hc x).2.2.congr' ((eventually_mem_fredholmBox x).mono fun n hx => (hGn n x hx).symm)

end PathLaws
