/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Topology.MetricSpace.Lipschitz

/-!
# Integral probability metrics and the Kolmogorov distance

The integral probability metric (Zolotarev's ideal metric) associated with a class `H` of real
test functions is `ipm H P Q = ⨆ h ∈ H, |∫ h dP - ∫ h dQ|`, valued in `ℝ≥0∞`. Taking for `H` the
`1`-Lipschitz functions gives the `1`-Wasserstein distance for probability measures with finite
first moments (Kantorovich–Rubinstein duality). Taking the indicators of half-lines gives the
Kolmogorov distance.

## Main declarations

* `MeasureTheory.ipm`: the integral probability metric of a class of test functions;
  `ipm_comm`, `ipm_self`, `ipm_triangle` and `ipm_mono` make it an extended pseudometric,
  monotone in the class.
* `MeasureTheory.abs_measureReal_Iio_sub_le_sqrt`: if a probability measure `μ` on `ℝ` has a
  density bounded by `C` and `|∫ h dν - ∫ h dμ| ≤ d` for every `1`-Lipschitz `h`, then
  `|ν(-∞, x) - μ(-∞, x)| ≤ √(2 C d)` for every `x`. With finite first moments,
  Kantorovich–Rubinstein duality gives the bound `√(2 C W₁)`.

## References

* A. Müller, *Integral probability metrics and their generating classes of functions*,
  Adv. in Appl. Probab. 29 (1997) 429–443, doi:10.2307/1428011.
* N. Ross, *Fundamentals of Stein's method*, Probab. Surv. 8 (2011) 210–293,
  doi:10.1214/11-PS182.
-/

@[expose] public section

open MeasureTheory Set Real
open scoped ENNReal

noncomputable section

namespace MeasureTheory

variable {X : Type*} [MeasurableSpace X]

/-- The integral probability metric (Zolotarev's ideal metric) associated with a class `H` of
real test functions: `ipm H P Q = sup_{h ∈ H} |∫ h dP - ∫ h dQ|`, valued in `ℝ≥0∞`.
(Bochner integrals: a non-integrable `h` contributes its junk value `0`.) -/
def ipm (H : Set (X → ℝ)) (P Q : Measure X) : ℝ≥0∞ :=
  ⨆ h ∈ H, ENNReal.ofReal |∫ x, h x ∂P - ∫ x, h x ∂Q|

theorem le_ipm {H : Set (X → ℝ)} {h : X → ℝ} (hh : h ∈ H) (P Q : Measure X) :
    ENNReal.ofReal |∫ x, h x ∂P - ∫ x, h x ∂Q| ≤ ipm H P Q :=
  le_iSup₂ (f := fun h (_ : h ∈ H) => ENNReal.ofReal |∫ x, h x ∂P - ∫ x, h x ∂Q|) h hh

theorem ipm_comm (H : Set (X → ℝ)) (P Q : Measure X) : ipm H P Q = ipm H Q P := by
  simp only [ipm, abs_sub_comm]

@[simp]
theorem ipm_self (H : Set (X → ℝ)) (P : Measure X) : ipm H P P = 0 := by simp [ipm]

/-- The triangle inequality for an integral probability metric. -/
theorem ipm_triangle (H : Set (X → ℝ)) (P Q R : Measure X) :
    ipm H P R ≤ ipm H P Q + ipm H Q R := by
  refine iSup₂_le fun h hh => ?_
  calc ENNReal.ofReal |∫ x, h x ∂P - ∫ x, h x ∂R|
      ≤ ENNReal.ofReal (|∫ x, h x ∂P - ∫ x, h x ∂Q| + |∫ x, h x ∂Q - ∫ x, h x ∂R|) :=
        ENNReal.ofReal_le_ofReal (abs_sub_le _ _ _)
    _ = _ := ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)
    _ ≤ ipm H P Q + ipm H Q R := add_le_add (le_ipm hh P Q) (le_ipm hh Q R)

/-- A larger class of test functions gives a larger distance. -/
theorem ipm_mono {H H' : Set (X → ℝ)} (hHH' : H ⊆ H') (P Q : Measure X) :
    ipm H P Q ≤ ipm H' P Q :=
  biSup_mono fun _ hh => hHH' hh

/-- If `ipm H P Q` is finite, each test function of `H` is controlled by its real value. -/
theorem abs_integral_sub_le_toReal_ipm {H : Set (X → ℝ)} {P Q : Measure X}
    (hfin : ipm H P Q ≠ ∞) {h : X → ℝ} (hh : h ∈ H) :
    |∫ x, h x ∂P - ∫ x, h x ∂Q| ≤ (ipm H P Q).toReal :=
  (ENNReal.ofReal_le_iff_le_toReal hfin).1 (le_ipm hh P Q)

/-! ### Kolmogorov versus Wasserstein -/

section Ramp

private lemma le_sqrt_of_forall {a d C : ℝ} (hd : 0 ≤ d) (hC : 0 ≤ C)
    (h : ∀ ε > 0, ε * a ≤ d + C * ε ^ 2 / 2) : a ≤ √(2 * C * d) := by
  rcases le_or_gt a 0 with ha | ha
  · exact ha.trans (Real.sqrt_nonneg _)
  rcases hC.eq_or_lt with rfl | hC
  · have := h ((d + 1) / a) (by positivity)
    rw [div_mul_cancel₀ _ ha.ne'] at this
    linarith
  · have := h (a / C) (by positivity)
    field_simp at this
    exact Real.le_sqrt_of_sq_le (by nlinarith)

/-- If `μ ≤ C • volume` then `∫ g dμ ≤ C ∫ g dλ` for nonnegative Lebesgue-integrable `g`. -/
theorem integral_le_mul_integral_of_le_smul_volume {μ : Measure ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hμ : μ ≤ ENNReal.ofReal C • volume) {g : ℝ → ℝ} (hg0 : ∀ t, 0 ≤ g t)
    (hg : Integrable g) : ∫ t, g t ∂μ ≤ C * ∫ t, g t := by
  have h1 := integral_mono_measure hμ (ae_of_all _ hg0) (hg.smul_measure ENNReal.ofReal_ne_top)
  rwa [integral_smul_measure, smul_eq_mul, ENNReal.toReal_ofReal hC] at h1

private lemma integral_piece_right (a ε : ℝ) (hε : 0 ≤ ε) :
    ∫ t, (Ico a (a + ε)).indicator (fun t => a + ε - t) t = ε ^ 2 / 2 := by
  rw [integral_indicator measurableSet_Ico, integral_Ico_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith),
    intervalIntegral.integral_comp_sub_left (fun t => t)]
  simp [integral_id]

private lemma integral_piece_left (a ε : ℝ) (hε : 0 ≤ ε) :
    ∫ t, (Ico a (a + ε)).indicator (fun t => t - a) t = ε ^ 2 / 2 := by
  rw [integral_indicator measurableSet_Ico, integral_Ico_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith),
    intervalIntegral.integral_comp_sub_right (fun t => t)]
  simp [integral_id]

/-- The `1`-Lipschitz ramp, equal to `ε` on `(-∞, a]`, to `0` on `[a + ε, ∞)`, affine between. -/
private def ramp (a ε : ℝ) (t : ℝ) : ℝ := min ε (max 0 (a + ε - t))

private theorem lipschitzWith_ramp (a ε : ℝ) : LipschitzWith 1 (ramp a ε) := by
  have h : LipschitzWith 1 (fun t : ℝ => a + ε - t) :=
    LipschitzWith.of_dist_le_mul fun x y => by
      rw [Real.dist_eq, Real.dist_eq, sub_sub_sub_cancel_left, abs_sub_comm, NNReal.coe_one,
        one_mul]
  exact (h.const_max 0).const_min ε

private lemma integrable_ramp (μ : Measure ℝ) [IsFiniteMeasure μ] (a ε : ℝ) (hε : 0 ≤ ε) :
    Integrable (ramp a ε) μ :=
  (integrable_const ε).mono' (lipschitzWith_ramp a ε).continuous.aestronglyMeasurable
    (ae_of_all _ fun t => abs_le.2
      ⟨le_min (by linarith) (by linarith [le_max_left 0 (a + ε - t)]), min_le_left _ _⟩)

private lemma ramp_eq_upper (x ε t : ℝ) (hε : 0 < ε) :
    ramp x ε t =
      ε * (Iio x).indicator 1 t + (Ico x (x + ε)).indicator (fun t => x + ε - t) t := by
  simp only [ramp, indicator, mem_Iio, mem_Ico, Pi.one_apply, min_def, max_def]
  split_ifs <;> first | linarith |
    (rename_i h; push Not at h; have := h (by linarith); linarith)

private lemma ramp_eq_lower (x ε t : ℝ) (hε : 0 < ε) :
    ε * (Iio x).indicator 1 t =
      ramp (x - ε) ε t + (Ico (x - ε) (x - ε + ε)).indicator (fun t => t - (x - ε)) t := by
  simp only [ramp, indicator, mem_Iio, mem_Ico, Pi.one_apply, min_def, max_def]
  split_ifs <;> first | linarith |
    (rename_i h; push Not at h; have := h (by linarith); linarith)

private lemma integrable_piece (f : ℝ → ℝ) (hf : Continuous f) (a b : ℝ) (μ : Measure ℝ)
    [IsLocallyFiniteMeasure μ] : Integrable ((Ico a b).indicator f) μ := by
  rw [integrable_indicator_iff measurableSet_Ico]
  exact (hf.integrableOn_Icc (μ := μ)).mono_set Ico_subset_Icc_self

private lemma piece_right_nonneg (x ε t : ℝ) :
    0 ≤ (Ico x (x + ε)).indicator (fun t => x + ε - t) t :=
  indicator_nonneg (fun _ hs => by linarith [hs.2]) t

private lemma piece_left_nonneg (a b t : ℝ) : 0 ≤ (Ico a b).indicator (fun t => t - a) t :=
  indicator_nonneg (fun _ hs => by linarith [hs.1]) t

/-- **Kolmogorov distance versus Wasserstein distance.** Let `μ` be a probability measure on `ℝ`
with `μ ≤ C • volume` (i.e. with a density bounded by `C`) and `ν` a probability measure such
that `|∫ h dν - ∫ h dμ| ≤ d` for every `1`-Lipschitz `h`. Then for every `x`,
`|ν(-∞, x) - μ(-∞, x)| ≤ √(2 C d)`. -/
theorem abs_measureReal_Iio_sub_le_sqrt (μ ν : Measure ℝ) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {C d : ℝ} (hC : 0 ≤ C) (hμ : μ ≤ ENNReal.ofReal C • volume)
    (hd0 : 0 ≤ d) (hd : ∀ h : ℝ → ℝ, LipschitzWith 1 h → |∫ t, h t ∂ν - ∫ t, h t ∂μ| ≤ d)
    (x : ℝ) : |ν.real (Iio x) - μ.real (Iio x)| ≤ √(2 * C * d) := by
  have hI : ∀ (m : Measure ℝ) [IsFiniteMeasure m] (ε : ℝ),
      ∫ t, ε * (Iio x).indicator 1 t ∂m = ε * m.real (Iio x) := by
    intro m _ ε
    rw [integral_const_mul, integral_indicator_one measurableSet_Iio]
  have hIi : ∀ (m : Measure ℝ) [IsFiniteMeasure m] (ε : ℝ),
      Integrable (fun t => ε * (Iio x).indicator (1 : ℝ → ℝ) t) m := fun m _ ε =>
    ((integrable_const (1 : ℝ)).indicator measurableSet_Iio).const_mul ε
  rw [abs_le]
  constructor
  · have : μ.real (Iio x) - ν.real (Iio x) ≤ √(2 * C * d) := by
      refine le_sqrt_of_forall hd0 hC fun ε hε => ?_
      set e := (Ico (x - ε) (x - ε + ε)).indicator (fun t => t - (x - ε))
      have hsplit : ∫ t, ε * (Iio x).indicator 1 t ∂μ =
          ∫ t, ramp (x - ε) ε t ∂μ + ∫ t, e t ∂μ := by
        rw [← integral_add (integrable_ramp μ _ ε hε.le)
          (integrable_piece _ (by fun_prop) _ _ μ)]
        exact integral_congr_ae (ae_of_all _ fun t => ramp_eq_lower x ε t hε)
      have he : ∫ t, e t ∂μ ≤ C * (ε ^ 2 / 2) := by
        have := integral_le_mul_integral_of_le_smul_volume hC hμ (piece_left_nonneg _ _)
          (integrable_piece (fun t => t - (x - ε)) (by fun_prop) (x - ε) (x - ε + ε) volume)
        rwa [integral_piece_left _ _ hε.le] at this
      have hν : ∫ t, ramp (x - ε) ε t ∂ν ≤ ∫ t, ε * (Iio x).indicator 1 t ∂ν :=
        integral_mono (integrable_ramp ν _ ε hε.le) (hIi ν ε) fun t => by
          rw [ramp_eq_lower x ε t hε]; linarith [piece_left_nonneg (x - ε) (x - ε + ε) t]
      have hl := (abs_le.1 (hd _ (lipschitzWith_ramp (x - ε) ε))).1
      simp only [hI] at hsplit hν
      rw [mul_sub]; linarith
    linarith
  · refine le_sqrt_of_forall hd0 hC fun ε hε => ?_
    set e := (Ico x (x + ε)).indicator (fun t => x + ε - t)
    have hsplit : ∫ t, ramp x ε t ∂μ = ∫ t, ε * (Iio x).indicator 1 t ∂μ + ∫ t, e t ∂μ := by
      rw [← integral_add (hIi μ ε) (integrable_piece _ (by fun_prop) _ _ μ)]
      exact integral_congr_ae (ae_of_all _ fun t => ramp_eq_upper x ε t hε)
    have he : ∫ t, e t ∂μ ≤ C * (ε ^ 2 / 2) := by
      have := integral_le_mul_integral_of_le_smul_volume hC hμ (piece_right_nonneg x ε)
        (integrable_piece (fun t => x + ε - t) (by fun_prop) x (x + ε) volume)
      rwa [integral_piece_right _ _ hε.le] at this
    have hν : ∫ t, ε * (Iio x).indicator 1 t ∂ν ≤ ∫ t, ramp x ε t ∂ν :=
      integral_mono (hIi ν ε) (integrable_ramp ν _ ε hε.le) fun t => by
        rw [ramp_eq_upper x ε t hε]; linarith [piece_right_nonneg x ε t]
    have hl := (abs_le.1 (hd _ (lipschitzWith_ramp x ε))).2
    simp only [hI] at hsplit hν
    rw [mul_sub]; linarith

end Ramp

end MeasureTheory
