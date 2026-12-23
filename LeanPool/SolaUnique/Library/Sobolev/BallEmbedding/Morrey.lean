/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Library.Sobolev.BallEmbedding.Defs
public import LeanPool.SolaUnique.Library.Sobolev.Weak.MeyersSerrin
public import LeanPool.SolaUnique.Frozen.Basic.Len
public import LeanPool.SolaUnique.Frozen.Sobolev.ZeroTraceSubspace
public import Mathlib.Analysis.FunctionalSpaces.SobolevInequality
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import LeanPool.SolaUnique.Library.Common.CoordinateGeometry
public import LeanPool.SolaUnique.Library.Common.WeakGradient

/-!
# Morrey's inequality on round balls

For `n ≥ 2` and `r > n`, every `w ∈ W^{1,r}(B(x₀, R))` has a representative continuous on the
closed ball with `|f x - f y| ≤ C(n, r) |x - y|^{1 - n/r} ‖Dw‖_{Lʳ(B)}` (`morrey_closedBall`).
The proof works directly on the ball `B(x₀, R)` (no rescaling) and on the frozen graph:

* `E4_core`: for `u ∈ C¹(U)`, `x ∈ U`, a measurable `S` within distance `d` of `x` whose segments
  to `x` lie in `U`, `∫_S |u x - u z| dz ≤ d^{1 + n(1 - 1/r)} κ^{1 - 1/r} (1 - n/r)⁻¹ ‖∇u‖_{Lʳ(U)}`,
  where `κ` is the volume of the unit ball (`E4_volume_lenBall`). The fundamental theorem of
  calculus along the segment (`E4_enorm_sub_le`), Tonelli, the change of variables
  `z ↦ x + t (z - x)` (`E4_lintegral_comp_homothety`), Hölder (`E4_setLIntegral_le`) and
  `∫₀¹ t^{-n/r} dt = (1 - n/r)⁻¹` (`E4_lintegral_rpow`);
* `E4_osc`, `E4_osc_real`: the oscillation bound, averaging `E4_core` from `x` and from `y` over a
  ball `S ⊆ B(x₀, R)` of radius `|x - y|/4` within distance `|x - y|` of both points;
  `E4_sup`, `E4_sup_real`: the sup bound, averaging over `B(x₀, R/2)`;
* `E4_grad_ae`: for a representative smooth on `Ω`, the weak gradient equals the classical
  gradient a.e. (integration by parts, then Mathlib's
  `IsOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero`);
* `morrey_closedBall`: with Meyers–Serrin smooth approximations, the representatives converge
pointwise on
  the open ball (sup bound applied to differences); the limit is Hölder there and equals `w`
  a.e. (an a.e. convergent subsequence); it is extended to the closed ball by the radial limits
  `x₀ + (1 - 1/(k+1)) (x - x₀)`.
-/

public section

open MeasureTheory

namespace PLaplace

section E4Helpers

open Set Filter Topology
open scoped ENNReal ContDiff

variable {n : ℕ}

theorem E4_len_smul (c : ℝ) (a : Fin n → ℝ) : len (c • a) = |c| * len a := by
  rw [PLaplace.len_eq_euclideanNorm, PLaplace.len_eq_euclideanNorm, WithLp.toLp_smul, norm_smul,
      Real.norm_eq_abs]

/-- Cauchy–Schwarz for a linear functional on coordinate space. -/
theorem E4_abs_clm_le (L : (Fin n → ℝ) →L[ℝ] ℝ) (h : Fin n → ℝ) :
    |L h| ≤ len (fun i => L (Pi.single i 1)) * len h := by
  have e : L h = ∑ i, h i * L (Pi.single i 1) := by
    conv_lhs => rw [← Finset.univ_sum_single h]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have : (Pi.single i (h i) : Fin n → ℝ) = h i • Pi.single i (1 : ℝ) := by
      ext j
      by_cases hij : j = i
      · subst hij; simp
      · simp [hij]
    rw [this, map_smul, smul_eq_mul]
  rw [e, PLaplace.len_eq_euclideanNorm, PLaplace.len_eq_euclideanNorm, mul_comm]
  have := abs_real_inner_le_norm (WithLp.toLp 2 h : EuclideanSpace ℝ (Fin n))
    (WithLp.toLp 2 (fun i => L (Pi.single i 1)))
  simpa [PiLp.inner_apply, mul_comm] using this

/-- Closed Euclidean balls in coordinate space have volume `sᴺ κ`. -/
theorem E4_volume_lenBall (hn : 0 < n) :
    ∃ κ : ℝ≥0∞, 0 < κ ∧ κ ≠ ⊤ ∧ ∀ (x : Fin n → ℝ) (s : ℝ),
      volume {y : Fin n → ℝ | len (y - x) ≤ s} = ENNReal.ofReal s ^ n * κ := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  refine ⟨ENNReal.ofReal (√Real.pi ^ n / Real.Gamma (n / 2 + 1)), ?_, ENNReal.ofReal_ne_top,
    fun x s => ?_⟩
  · refine ENNReal.ofReal_pos.2 (div_pos (pow_pos (Real.sqrt_pos.2 Real.pi_pos) _)
      (Real.Gamma_pos_of_pos (by positivity)))
  · have hset : {y : Fin n → ℝ | len (y - x) ≤ s} =
        (WithLp.toLp 2 : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n)) ⁻¹'
          Metric.closedBall (WithLp.toLp 2 x) s := by
      ext y
      simp [PLaplace.len_eq_euclideanNorm, dist_eq_norm, WithLp.toLp_sub]
    rw [hset, (PiLp.volume_preserving_toLp (Fin n)).measure_preimage
      Metric.isClosed_closedBall.measurableSet.nullMeasurableSet,
      EuclideanSpace.volume_closedBall, Fintype.card_fin]

/-- The Euclidean length of the classical gradient. -/
noncomputable def E4_gradLen (u : (Fin n → ℝ) → ℝ) (w : Fin n → ℝ) : ℝ :=
  len (fun i => fderiv ℝ u w (Pi.single i 1))

theorem E4_measurable_gradLen (u : (Fin n → ℝ) → ℝ) : Measurable (E4_gradLen u) := by
  have h : Measurable fun w => (fun i => fderiv ℝ u w (Pi.single i (1 : ℝ))) :=
    Measurable.of_eval fun i => measurable_fderiv_apply_const ℝ u _
  exact PLaplace.continuous_len.measurable.comp h

/-- The fundamental theorem of calculus along a segment, with Cauchy–Schwarz. -/
theorem E4_enorm_sub_le {U : Set (Fin n → ℝ)} (hU : IsOpen U) {u : (Fin n → ℝ) → ℝ}
    (hu : ContDiffOn ℝ 1 u U) {x z : Fin n → ℝ}
    (hseg : ∀ t ∈ Icc (0 : ℝ) 1, x + t • (z - x) ∈ U) :
    ‖u x - u z‖ₑ ≤
      (∫⁻ t in Ioc (0 : ℝ) 1, ‖E4_gradLen u (x + t • (z - x))‖ₑ) * ‖len (z - x)‖ₑ := by
  have hd : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun t : ℝ => u (x + t • (z - x)))
      (fderiv ℝ u (x + t • (z - x)) (z - x)) t := by
    intro t ht
    rw [uIcc_of_le zero_le_one] at ht
    have hdiff : DifferentiableAt ℝ u (x + t • (z - x)) :=
      (hu.differentiableOn one_ne_zero _ (hseg t ht)).differentiableAt (hU.mem_nhds (hseg t ht))
    have hγ : HasDerivAt (fun t : ℝ => x + t • (z - x)) (z - x) t := by
      simpa using ((hasDerivAt_id t).smul_const (z - x)).const_add x
    exact hdiff.hasFDerivAt.comp_hasDerivAt t hγ
  have hcont : ContinuousOn (fun t : ℝ => fderiv ℝ u (x + t • (z - x)) (z - x))
      (uIcc 0 1) := by
    have hfc := hu.continuousOn_fderiv_of_isOpen hU le_rfl
    refine (hfc.comp (by fun_prop : Continuous fun t : ℝ => x + t • (z - x)).continuousOn
      ?_).clm_apply continuousOn_const
    intro t ht
    rw [uIcc_of_le zero_le_one] at ht
    exact hseg t ht
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hcont.intervalIntegrable
  simp only [one_smul, zero_smul, add_zero, add_sub_cancel] at hftc
  rw [eNorm_sub_rev, ← hftc, intervalIntegral.integral_of_le zero_le_one,
    ← lintegral_mul_const' _ _ eNorm_ne_top]
  refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun t => ?_)
  rw [← eNorm_mul, Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs]
  refine ENNReal.ofReal_le_ofReal ?_
  unfold E4_gradLen
  rw [abs_of_nonneg (mul_nonneg (PLaplace.len_nonneg _) (PLaplace.len_nonneg _))]
  exact E4_abs_clm_le _ _

/-- Change of variables under the homothety of ratio `t` centred at `x`. -/
theorem E4_lintegral_comp_homothety (x : Fin n → ℝ) {t : ℝ} (ht : 0 < t)
    {H : (Fin n → ℝ) → ℝ≥0∞} (hH : Measurable H) :
    ∫⁻ z, H (x + t • (z - x)) = ENNReal.ofReal ((t ^ n)⁻¹) * ∫⁻ w, H w := by
  have e : ∀ z : Fin n → ℝ, x + t • (z - x) = t • z + (x - t • x) := fun z => by
    rw [smul_sub]; abel
  simp_rw [e]
  have hH' : Measurable fun w => H (w + (x - t • x)) := hH.comp (measurable_add_const _)
  rw [← lintegral_map hH' (continuous_const_smul t).measurable,
    Measure.map_addHaar_smul volume ht.ne', lintegral_smul_measure,
    lintegral_add_right_eq_self H (x - t • x), Module.finrank_fin_fun,
    abs_of_pos (inv_pos.2 (pow_pos ht n)), smul_eq_mul]

/-- Hölder on a subset `A ⊆ U`. -/
theorem E4_setLIntegral_le {r : ℝ} (hr : 1 ≤ r) {U A : Set (Fin n → ℝ)} (hAU : A ⊆ U)
    {g : (Fin n → ℝ) → ℝ} (hg : AEStronglyMeasurable g (volume.restrict U)) :
    ∫⁻ w in A, ‖g w‖ₑ ≤
      eLpNorm g (ENNReal.ofReal r) (volume.restrict U) * volume A ^ (1 - 1 / r) := by
  have hgA : AEStronglyMeasurable g (volume.restrict A) :=
    hg.mono_measure (Measure.restrict_mono hAU le_rfl)
  rw [← eLpNorm_one_eq_lintegral_eNorm hgA]
  refine (eLpNorm_le_eLpNorm_mul_rpow_measure_univ (ENNReal.one_le_ofReal.2 hr) hgA).trans ?_
  rw [Measure.restrict_apply_univ, ENNReal.toReal_ofReal (by linarith), ENNReal.toReal_one,
    div_one]
  gcongr

/-- `∫₀¹ t^{-a} dt = 1 / (1 - a)` for `0 < a < 1`. -/
theorem E4_lintegral_rpow {a : ℝ} (ha1 : a < 1) :
    ∫⁻ t in Ioc (0 : ℝ) 1, ENNReal.ofReal (t ^ (-a)) = ENNReal.ofReal (1 / (1 - a)) := by
  have hi : IntervalIntegrable (fun t : ℝ => t ^ (-a)) volume 0 1 :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  rw [← ofReal_integral_eq_lintegral_ofReal
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1 hi)]
  · rw [← intervalIntegral.integral_of_le zero_le_one, integral_rpow (Or.inl (by linarith)),
      Real.one_rpow, Real.zero_rpow (by linarith)]
    congr 1
    ring
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact Real.rpow_nonneg ht.1.le _

/-- The exponent bookkeeping `t⁻ⁿ ((t d)ⁿ)^{1 - 1/r} = t^{-n/r} d^{n(1 - 1/r)}`. -/
theorem E4_rpow_identity {t d r : ℝ} (ht : 0 < t) (hd : 0 ≤ d) :
    (t ^ n)⁻¹ * ((t * d) ^ n) ^ (1 - 1 / r) =
      t ^ (-((n : ℝ) / r)) * d ^ ((n : ℝ) * (1 - 1 / r)) := by
  rw [← Real.rpow_natCast (t * d), ← Real.rpow_mul (by positivity), Real.mul_rpow ht.le hd,
    ← Real.rpow_natCast t, ← Real.rpow_neg ht.le, ← mul_assoc, ← Real.rpow_add ht,
    show -(n : ℝ) + n * (1 - 1 / r) = -((n : ℝ) / r) by ring]

/-- Morrey's core estimate: the `L¹(S)` distance from `u x` is controlled by `‖∇u‖_{Lʳ(U)}`,
when `S` lies within distance `d` of `x` and the segments from `x` to `S` lie in `U`. -/
theorem E4_core {r : ℝ} (hr1 : 1 < r) (hnr : (n : ℝ) < r) {κ : ℝ≥0∞}
    (hκ : ∀ (x : Fin n → ℝ) (s : ℝ),
      volume {y : Fin n → ℝ | len (y - x) ≤ s} = ENNReal.ofReal s ^ n * κ)
    {U : Set (Fin n → ℝ)} (hU : IsOpen U) {u : (Fin n → ℝ) → ℝ} (hu : ContDiffOn ℝ 1 u U)
    {x : Fin n → ℝ} {S : Set (Fin n → ℝ)} (hS : MeasurableSet S) {d : ℝ} (hd : 0 ≤ d)
    (hSd : ∀ z ∈ S, len (z - x) ≤ d)
    (hseg : ∀ z ∈ S, ∀ t ∈ Icc (0 : ℝ) 1, x + t • (z - x) ∈ U) :
    ∫⁻ z in S, ‖u x - u z‖ₑ ≤
      ENNReal.ofReal (d ^ (1 + (n : ℝ) * (1 - 1 / r))) * κ ^ (1 - 1 / r) *
        ENNReal.ofReal (1 / (1 - (n : ℝ) / r)) *
        eLpNorm (E4_gradLen u) (ENNReal.ofReal r) (volume.restrict U) := by
  have hg : Measurable (E4_gradLen u) := E4_measurable_gradLen u
  have hr0 : 0 < r := by linarith
  have hq : 0 ≤ 1 - 1 / r := by rw [sub_nonneg, div_le_one hr0]; linarith
  have step1 : ∫⁻ z in S, ‖u x - u z‖ₑ ≤
      (∫⁻ z in S, ∫⁻ t in Ioc (0 : ℝ) 1, ‖E4_gradLen u (x + t • (z - x))‖ₑ) *
        ENNReal.ofReal d := by
    rw [← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_mono' hS fun z hz => (E4_enorm_sub_le hU hu (hseg z hz)).trans ?_
    gcongr
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (PLaplace.len_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (hSd z hz)
  have hmeas : Measurable (fun p : (Fin n → ℝ) × ℝ => ‖E4_gradLen u (x + p.2 • (p.1 - x))‖ₑ) :=
    (hg.comp (by fun_prop : Continuous fun p : (Fin n → ℝ) × ℝ =>
      x + p.2 • (p.1 - x)).measurable).eNorm
  have step2 : ∫⁻ z in S, ∫⁻ t in Ioc (0 : ℝ) 1, ‖E4_gradLen u (x + t • (z - x))‖ₑ =
      ∫⁻ t in Ioc (0 : ℝ) 1, ∫⁻ z in S, ‖E4_gradLen u (x + t • (z - x))‖ₑ :=
    lintegral_lintegral_swap hmeas.aemeasurable
  have step3 : ∀ t ∈ Ioc (0 : ℝ) 1, ∫⁻ z in S, ‖E4_gradLen u (x + t • (z - x))‖ₑ ≤
      eLpNorm (E4_gradLen u) (ENNReal.ofReal r) (volume.restrict U) * κ ^ (1 - 1 / r) *
        ENNReal.ofReal (d ^ ((n : ℝ) * (1 - 1 / r))) *
        ENNReal.ofReal (t ^ (-((n : ℝ) / r))) := by
    intro t ht
    set A := U ∩ {y : Fin n → ℝ | len (y - x) ≤ t * d} with hA_def
    have hAm : MeasurableSet A := hU.measurableSet.inter
      (isClosed_le (PLaplace.continuous_len.comp (continuous_id.sub continuous_const))
        continuous_const).measurableSet
    have hmem : ∀ z ∈ S, x + t • (z - x) ∈ A := by
      intro z hz
      refine ⟨hseg z hz t ⟨ht.1.le, ht.2⟩, ?_⟩
      change len (x + t • (z - x) - x) ≤ t * d
      rw [add_sub_cancel_left, E4_len_smul, abs_of_pos ht.1]
      exact mul_le_mul_of_nonneg_left (hSd z hz) ht.1.le
    calc ∫⁻ z in S, ‖E4_gradLen u (x + t • (z - x))‖ₑ
        = ∫⁻ z in S, A.indicator (fun w => ‖E4_gradLen u w‖ₑ) (x + t • (z - x)) :=
          setLIntegral_congr_fun hS fun z hz =>
            (indicator_of_mem (hmem z hz) (fun w => ‖E4_gradLen u w‖ₑ)).symm
      _ ≤ ∫⁻ z, A.indicator (fun w => ‖E4_gradLen u w‖ₑ) (x + t • (z - x)) :=
          setLIntegral_le_lintegral _ _
      _ = ENNReal.ofReal ((t ^ n)⁻¹) * ∫⁻ w in A, ‖E4_gradLen u w‖ₑ := by
          rw [E4_lintegral_comp_homothety x ht.1 (hg.eNorm.indicator hAm),
            lintegral_indicator hAm]
      _ ≤ ENNReal.ofReal ((t ^ n)⁻¹) *
            (eLpNorm (E4_gradLen u) (ENNReal.ofReal r) (volume.restrict U) *
              volume A ^ (1 - 1 / r)) := by
          gcongr
          exact E4_setLIntegral_le hr1.le inter_subset_left hg.aestronglyMeasurable
      _ ≤ ENNReal.ofReal ((t ^ n)⁻¹) *
            (eLpNorm (E4_gradLen u) (ENNReal.ofReal r) (volume.restrict U) *
              (ENNReal.ofReal (t * d) ^ n * κ) ^ (1 - 1 / r)) := by
          gcongr
          rw [← hκ x (t * d)]
          exact measure_mono inter_subset_right
      _ = _ := by
          have htd : 0 ≤ t * d := mul_nonneg ht.1.le hd
          rw [ENNReal.mul_rpow_of_nonneg _ _ hq, ← ENNReal.ofReal_pow htd,
            ENNReal.ofReal_rpow_of_nonneg (pow_nonneg htd _) hq]
          rw [show ∀ a b c e : ℝ≥0∞, a * (b * (c * e)) = b * e * (a * c) by
              intro a b c e; ring,
            ← ENNReal.ofReal_mul (inv_nonneg.2 (pow_nonneg ht.1.le _)),
            E4_rpow_identity ht.1 hd, ENNReal.ofReal_mul (Real.rpow_nonneg ht.1.le _)]
          ring
  have hnr1 : (n : ℝ) / r < 1 := (div_lt_one hr0).2 hnr
  have step4 : ∫⁻ t in Ioc (0 : ℝ) 1, ∫⁻ z in S, ‖E4_gradLen u (x + t • (z - x))‖ₑ ≤
      eLpNorm (E4_gradLen u) (ENNReal.ofReal r) (volume.restrict U) * κ ^ (1 - 1 / r) *
        ENNReal.ofReal (d ^ ((n : ℝ) * (1 - 1 / r))) *
        ENNReal.ofReal (1 / (1 - (n : ℝ) / r)) := by
    refine (setLIntegral_mono' measurableSet_Ioc step3).trans ?_
    have hm : Measurable fun t : ℝ => ENNReal.ofReal (t ^ (-((n : ℝ) / r))) :=
      (measurable_id.pow_const _).ennreal_ofReal
    rw [lintegral_const_mul _ hm, E4_lintegral_rpow hnr1]
  have h1q : (1 : ℝ) + n * (1 - 1 / r) ≠ 0 := by
    have := mul_nonneg (Nat.cast_nonneg n) hq
    linarith
  calc ∫⁻ z in S, ‖u x - u z‖ₑ ≤ _ := step1
    _ = _ := by rw [step2]
    _ ≤ eLpNorm (E4_gradLen u) (ENNReal.ofReal r) (volume.restrict U) * κ ^ (1 - 1 / r) *
          ENNReal.ofReal (d ^ ((n : ℝ) * (1 - 1 / r))) *
          ENNReal.ofReal (1 / (1 - (n : ℝ) / r)) * ENNReal.ofReal d := by gcongr
    _ = _ := by
        rw [Real.rpow_one_add' hd h1q, ENNReal.ofReal_mul hd]
        ring

/-- Open Euclidean balls are convex. -/
theorem E4_convex_ball (x₀ : Fin n → ℝ) (R : ℝ) :
    Convex ℝ {y : Fin n → ℝ | len (y - x₀) < R} := by
  have h := (convex_ball (WithLp.toLp 2 x₀ : EuclideanSpace ℝ (Fin n)) R).linear_preimage
    (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm.toLinearMap
  convert h using 1
  ext y
  simp [PLaplace.len_eq_euclideanNorm, dist_eq_norm, WithLp.toLp_sub]

theorem E4_isOpen_ball (x₀ : Fin n → ℝ) (R : ℝ) : IsOpen {y : Fin n → ℝ | len (y - x₀) < R} :=
  isOpen_lt (PLaplace.continuous_len.comp (continuous_id.sub continuous_const)) continuous_const

theorem E4_measurableSet_closedBall (x₀ : Fin n → ℝ) (R : ℝ) :
    MeasurableSet {y : Fin n → ℝ | len (y - x₀) ≤ R} :=
  (isClosed_le (PLaplace.continuous_len.comp (continuous_id.sub continuous_const))
    continuous_const).measurableSet

/-- Morrey's oscillation estimate for a `C¹` function on an open ball, in `ℝ≥0∞`. -/
theorem E4_osc {r : ℝ} (hr1 : 1 < r) (hnr : (n : ℝ) < r) {κ : ℝ≥0∞}
    (hκ : ∀ (x : Fin n → ℝ) (s : ℝ),
      volume {y : Fin n → ℝ | len (y - x) ≤ s} = ENNReal.ofReal s ^ n * κ)
    {x₀ : Fin n → ℝ} {R : ℝ} (hR : 0 < R) {u : (Fin n → ℝ) → ℝ}
    (hu : ContDiffOn ℝ 1 u {y | len (y - x₀) < R}) {x y : Fin n → ℝ}
    (hx : len (x - x₀) < R) (hy : len (y - x₀) < R) :
    ‖u x - u y‖ₑ * (ENNReal.ofReal (len (x - y) / 4) ^ n * κ) ≤
      2 * (ENNReal.ofReal (len (x - y) ^ (1 + (n : ℝ) * (1 - 1 / r))) * κ ^ (1 - 1 / r) *
        ENNReal.ofReal (1 / (1 - (n : ℝ) / r)) *
        eLpNorm (E4_gradLen u) (ENNReal.ofReal r)
          (volume.restrict {y | len (y - x₀) < R})) := by
  set U := {y : Fin n → ℝ | len (y - x₀) < R} with hU_def
  have hUo : IsOpen U := E4_isOpen_ball x₀ R
  have hUc : Convex ℝ U := E4_convex_ball x₀ R
  set ρ := len (x - y) with hρ
  have hρ0 : 0 ≤ ρ := PLaplace.len_nonneg _
  have hρR : ρ < 2 * R := by
    have := PLaplace.len_add_le (x - x₀) (x₀ - y)
    rw [show x - x₀ + (x₀ - y) = x - y by abel, PLaplace.len_sub_comm x₀ y] at this
    linarith
  set m := x + (1 / 2 : ℝ) • (y - x) with hm
  have hmU : m ∈ U := hUc.add_smul_sub_mem hx hy ⟨by norm_num, by norm_num⟩
  have hmU' : len (m - x₀) < R := hmU
  set lam : ℝ := ρ / (4 * R) with hlam
  have hlam0 : 0 ≤ lam := by positivity
  have hlamR : lam * R = ρ / 4 := by
    rw [hlam, div_mul_eq_mul_div, mul_div_mul_right ρ 4 hR.ne']
  have hlam1 : lam < 1 := by
    rw [hlam, div_lt_one (by positivity)]
    linarith
  set c := m + lam • (x₀ - m) with hc
  set S := {z : Fin n → ℝ | len (z - c) ≤ ρ / 4} with hS_def
  have hSm : MeasurableSet S := E4_measurableSet_closedBall c (ρ / 4)
  have hlen_cm : len (c - m) ≤ ρ / 4 := by
    rw [hc, add_sub_cancel_left, E4_len_smul, abs_of_nonneg hlam0, PLaplace.len_sub_comm, ← hlamR]
    exact mul_le_mul_of_nonneg_left hmU'.le hlam0
  have hhalf : |(1 / 2 : ℝ)| = 1 / 2 := abs_of_pos (by norm_num)
  have hmx : len (m - x) = ρ / 2 := by
    rw [hm, add_sub_cancel_left, E4_len_smul, PLaplace.len_sub_comm, hhalf]
    ring
  have hmy : len (m - y) = ρ / 2 := by
    rw [show m - y = (1 / 2 : ℝ) • (x - y) by rw [hm]; module, E4_len_smul, hhalf]
    ring
  have hSx : ∀ z ∈ S, len (z - x) ≤ ρ := by
    intro z hz
    have hz' : len (z - c) ≤ ρ / 4 := hz
    have h1 := PLaplace.len_add_le (z - c) (c - m)
    have h2 := PLaplace.len_add_le (z - c + (c - m)) (m - x)
    rw [show z - c + (c - m) + (m - x) = z - x by abel] at h2
    linarith
  have hSy : ∀ z ∈ S, len (z - y) ≤ ρ := by
    intro z hz
    have hz' : len (z - c) ≤ ρ / 4 := hz
    have h1 := PLaplace.len_add_le (z - c) (c - m)
    have h2 := PLaplace.len_add_le (z - c + (c - m)) (m - y)
    rw [show z - c + (c - m) + (m - y) = z - y by abel] at h2
    linarith
  have hSU : ∀ z ∈ S, z ∈ U := by
    intro z hz
    have hz' : len (z - c) ≤ ρ / 4 := hz
    have h1 := PLaplace.len_add_le (z - c) (c - x₀)
    rw [show z - c + (c - x₀) = z - x₀ by abel] at h1
    have hcx : c - x₀ = (1 - lam) • (m - x₀) := by rw [hc]; module
    rw [hcx, E4_len_smul, abs_of_pos (by linarith)] at h1
    have h2 : (1 - lam) * len (m - x₀) < (1 - lam) * R :=
      mul_lt_mul_of_pos_left hmU' (by linarith)
    change len (z - x₀) < R
    nlinarith
  have hseg : ∀ p ∈ U, ∀ z ∈ S, ∀ t ∈ Icc (0 : ℝ) 1, p + t • (z - p) ∈ U :=
    fun p hp z hz t ht => hUc.add_smul_sub_mem hp (hSU z hz) ht
  have hcont : ContinuousOn u S := hu.continuousOn.mono hSU
  have core_x := E4_core hr1 hnr hκ hUo hu hSm hρ0 hSx (hseg x hx)
  have core_y := E4_core hr1 hnr hκ hUo hu hSm hρ0 hSy (hseg y hy)
  have hmeas : AEMeasurable (fun z => ‖u x - u z‖ₑ) (volume.restrict S) :=
    ((continuousOn_const.sub hcont).aemeasurable hSm).eNorm
  rw [← hκ c (ρ / 4), ← setLIntegral_const, two_mul]
  calc ∫⁻ _ in S, ‖u x - u y‖ₑ ≤ ∫⁻ z in S, (‖u x - u z‖ₑ + ‖u y - u z‖ₑ) :=
        setLIntegral_mono' hSm fun z _ => by
          calc ‖u x - u y‖ₑ = ‖(u x - u z) + (u z - u y)‖ₑ := by rw [sub_add_sub_cancel]
            _ ≤ ‖u x - u z‖ₑ + ‖u z - u y‖ₑ := eNorm_add_le _ _
            _ = _ := by rw [eNorm_sub_rev (u z)]
    _ = (∫⁻ z in S, ‖u x - u z‖ₑ) + ∫⁻ z in S, ‖u y - u z‖ₑ := lintegral_add_left' hmeas _
    _ ≤ _ := add_le_add core_x core_y

/-- The sup bound for a `C¹` function on an open ball, in `ℝ≥0∞`. -/
theorem E4_sup {r : ℝ} (hr1 : 1 < r) (hnr : (n : ℝ) < r) {κ : ℝ≥0∞}
    (hκ : ∀ (x : Fin n → ℝ) (s : ℝ),
      volume {y : Fin n → ℝ | len (y - x) ≤ s} = ENNReal.ofReal s ^ n * κ)
    {x₀ : Fin n → ℝ} {R : ℝ} (hR : 0 < R) {u : (Fin n → ℝ) → ℝ}
    (hu : ContDiffOn ℝ 1 u {y | len (y - x₀) < R}) {x : Fin n → ℝ}
    (hx : len (x - x₀) < R) :
    ‖u x‖ₑ * (ENNReal.ofReal (R / 2) ^ n * κ) ≤
      ENNReal.ofReal ((2 * R) ^ (1 + (n : ℝ) * (1 - 1 / r))) * κ ^ (1 - 1 / r) *
        ENNReal.ofReal (1 / (1 - (n : ℝ) / r)) *
        eLpNorm (E4_gradLen u) (ENNReal.ofReal r) (volume.restrict {y | len (y - x₀) < R}) +
      eLpNorm u (ENNReal.ofReal r) (volume.restrict {y | len (y - x₀) < R}) *
        (ENNReal.ofReal (R / 2) ^ n * κ) ^ (1 - 1 / r) := by
  set U := {y : Fin n → ℝ | len (y - x₀) < R} with hU_def
  have hUo : IsOpen U := E4_isOpen_ball x₀ R
  have hUc : Convex ℝ U := E4_convex_ball x₀ R
  set S := {z : Fin n → ℝ | len (z - x₀) ≤ R / 2} with hS_def
  have hSm : MeasurableSet S := E4_measurableSet_closedBall x₀ (R / 2)
  have hSU : S ⊆ U := fun z hz => by
    have hz' : len (z - x₀) ≤ R / 2 := hz
    change len (z - x₀) < R
    linarith
  have hSx : ∀ z ∈ S, len (z - x) ≤ 2 * R := by
    intro z hz
    have hz' : len (z - x₀) ≤ R / 2 := hz
    have h1 := PLaplace.len_add_le (z - x₀) (x₀ - x)
    rw [show z - x₀ + (x₀ - x) = z - x by abel, PLaplace.len_sub_comm x₀ x] at h1
    linarith
  have hseg : ∀ z ∈ S, ∀ t ∈ Icc (0 : ℝ) 1, x + t • (z - x) ∈ U :=
    fun z hz t ht => hUc.add_smul_sub_mem hx (hSU hz) ht
  have hcont : ContinuousOn u S := hu.continuousOn.mono hSU
  have core := E4_core hr1 hnr hκ hUo hu hSm (by linarith) hSx hseg
  have hol := E4_setLIntegral_le hr1.le hSU (hu.continuousOn.aestronglyMeasurable hUo.measurableSet)
  have hmeas : AEMeasurable (fun z => ‖u x - u z‖ₑ) (volume.restrict S) :=
    ((continuousOn_const.sub hcont).aemeasurable hSm).eNorm
  rw [← hκ x₀ (R / 2), ← setLIntegral_const]
  calc ∫⁻ _ in S, ‖u x‖ₑ ≤ ∫⁻ z in S, (‖u x - u z‖ₑ + ‖u z‖ₑ) :=
        setLIntegral_mono' hSm fun z _ => by
          calc ‖u x‖ₑ = ‖(u x - u z) + u z‖ₑ := by rw [sub_add_cancel]
            _ ≤ _ := eNorm_add_le _ _
    _ = (∫⁻ z in S, ‖u x - u z‖ₑ) + ∫⁻ z in S, ‖u z‖ₑ := lintegral_add_left' hmeas _
    _ ≤ _ := add_le_add core hol

/-- Real-valued Morrey oscillation estimate for a `C¹` function on an open ball. -/
theorem E4_osc_real {r : ℝ} (hr1 : 1 < r) (hnr : (n : ℝ) < r) {κ : ℝ≥0∞} (hκ0 : 0 < κ)
    (hκtop : κ ≠ ⊤)
    (hκ : ∀ (x : Fin n → ℝ) (s : ℝ),
      volume {y : Fin n → ℝ | len (y - x) ≤ s} = ENNReal.ofReal s ^ n * κ)
    {x₀ : Fin n → ℝ} {R : ℝ} (hR : 0 < R) {u : (Fin n → ℝ) → ℝ}
    (hu : ContDiffOn ℝ 1 u {y | len (y - x₀) < R})
    (hM : eLpNorm (E4_gradLen u) (ENNReal.ofReal r)
      (volume.restrict {y | len (y - x₀) < R}) ≠ ⊤)
    {x y : Fin n → ℝ} (hx : len (x - x₀) < R) (hy : len (y - x₀) < R) :
    |u x - u y| ≤ 2 * 4 ^ n * ((κ ^ (1 - 1 / r)).toReal * (1 / (1 - (n : ℝ) / r))) / κ.toReal *
      len (x - y) ^ (1 - (n : ℝ) / r) *
      (eLpNorm (E4_gradLen u) (ENNReal.ofReal r)
        (volume.restrict {y | len (y - x₀) < R})).toReal := by
  have hr0 : 0 < r := by linarith
  have hq : 0 ≤ 1 - 1 / r := by rw [sub_nonneg, div_le_one hr0]; linarith
  have hnr1 : (n : ℝ) / r < 1 := (div_lt_one hr0).2 hnr
  have hc : 0 < 1 / (1 - (n : ℝ) / r) := one_div_pos.2 (by linarith)
  have hκr : 0 < κ.toReal := ENNReal.toReal_pos hκ0.ne' hκtop
  have hκr' : κ.toReal ≠ 0 := hκr.ne'
  have hκq : κ ^ (1 - 1 / r) ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hq hκtop
  have hC0 : 0 ≤ 2 * 4 ^ n * ((κ ^ (1 - 1 / r)).toReal * (1 / (1 - (n : ℝ) / r))) / κ.toReal :=
    div_nonneg (mul_nonneg (by positivity) (mul_nonneg ENNReal.toReal_nonneg hc.le))
      ENNReal.toReal_nonneg
  rcases (PLaplace.len_nonneg (x - y)).eq_or_lt with hρ | hρ
  · rw [eq_comm, PLaplace.len_eq_euclideanNorm, norm_eq_zero, WithLp.toLp_eq_zero, sub_eq_zero]
      at hρ
    subst hρ
    rw [sub_self, abs_zero]
    exact mul_nonneg (mul_nonneg hC0 (Real.rpow_nonneg (PLaplace.len_nonneg _) _))
      ENNReal.toReal_nonneg
  · have h := E4_osc hr1 hnr hκ hR hu hx hy
    have hfin : 2 * (ENNReal.ofReal (len (x - y) ^ (1 + (n : ℝ) * (1 - 1 / r))) *
        κ ^ (1 - 1 / r) * ENNReal.ofReal (1 / (1 - (n : ℝ) / r)) *
        eLpNorm (E4_gradLen u) (ENNReal.ofReal r)
          (volume.restrict {y | len (y - x₀) < R})) ≠ ⊤ :=
      ENNReal.mul_ne_top (by simp) (ENNReal.mul_ne_top (ENNReal.mul_ne_top
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hκq) ENNReal.ofReal_ne_top) hM)
    have h' := ENNReal.toReal_mono hfin h
    simp only [ENNReal.toReal_mul, toReal_eNorm, ENNReal.toReal_pow,
      ENNReal.toReal_ofReal (div_nonneg hρ.le (by norm_num : (0 : ℝ) ≤ 4)),
      ENNReal.toReal_ofReal (Real.rpow_nonneg hρ.le _), ENNReal.toReal_ofReal hc.le,
      ENNReal.toReal_ofNat, Real.norm_eq_abs] at h'
    have hV : 0 < (len (x - y) / 4) ^ n * κ.toReal := by positivity
    refine le_of_mul_le_mul_right (h'.trans (le_of_eq ?_)) hV
    have e1 : len (x - y) ^ (1 + (n : ℝ) * (1 - 1 / r)) =
        len (x - y) ^ (1 - (n : ℝ) / r) * len (x - y) ^ n := by
      rw [← Real.rpow_natCast (len (x - y)) n, ← Real.rpow_add hρ]
      congr 1
      ring
    rw [e1, div_pow]
    field_simp

/-- Real-valued sup bound for a `C¹` function on an open ball. -/
theorem E4_sup_real {r : ℝ} (hr1 : 1 < r) (hnr : (n : ℝ) < r) {κ : ℝ≥0∞} (hκ0 : 0 < κ)
    (hκtop : κ ≠ ⊤)
    (hκ : ∀ (x : Fin n → ℝ) (s : ℝ),
      volume {y : Fin n → ℝ | len (y - x) ≤ s} = ENNReal.ofReal s ^ n * κ)
    {x₀ : Fin n → ℝ} {R : ℝ} (hR : 0 < R) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ u : (Fin n → ℝ) → ℝ, ContDiffOn ℝ 1 u {y | len (y - x₀) < R} →
      eLpNorm (E4_gradLen u) (ENNReal.ofReal r) (volume.restrict {y | len (y - x₀) < R}) ≠ ⊤ →
      eLpNorm u (ENNReal.ofReal r) (volume.restrict {y | len (y - x₀) < R}) ≠ ⊤ →
      ∀ x, len (x - x₀) < R → |u x| ≤ K *
        ((eLpNorm (E4_gradLen u) (ENNReal.ofReal r)
            (volume.restrict {y | len (y - x₀) < R})).toReal +
          (eLpNorm u (ENNReal.ofReal r) (volume.restrict {y | len (y - x₀) < R})).toReal) := by
  have hr0 : 0 < r := by linarith
  have hq : 0 ≤ 1 - 1 / r := by rw [sub_nonneg, div_le_one hr0]; linarith
  obtain ⟨X, hX⟩ : ∃ X : ℝ≥0∞, X = ENNReal.ofReal ((2 * R) ^ (1 + (n : ℝ) * (1 - 1 / r))) *
      κ ^ (1 - 1 / r) * ENNReal.ofReal (1 / (1 - (n : ℝ) / r)) := ⟨_, rfl⟩
  obtain ⟨V, hV⟩ : ∃ V : ℝ≥0∞, V = ENNReal.ofReal (R / 2) ^ n * κ := ⟨_, rfl⟩
  have hXtop : X ≠ ⊤ := by
    rw [hX]
    exact ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.rpow_ne_top_of_nonneg hq hκtop)) ENNReal.ofReal_ne_top
  have hVtop : V ≠ ⊤ := by
    rw [hV]
    exact ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) hκtop
  have hYtop : V ^ (1 - 1 / r) ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hq hVtop
  have hV0 : 0 < V.toReal := by
    rw [hV]
    exact ENNReal.toReal_pos (mul_ne_zero (pow_ne_zero _ (ENNReal.ofReal_pos.2
      (by positivity)).ne') hκ0.ne') (hV ▸ hVtop)
  refine ⟨(X.toReal + (V ^ (1 - 1 / r)).toReal) / V.toReal, by positivity,
    fun u hu hM hN x hx => ?_⟩
  have h := E4_sup hr1 hnr hκ hR hu hx
  rw [← hX, ← hV] at h
  have hf1 := ENNReal.mul_ne_top hXtop hM
  have hf2 := ENNReal.mul_ne_top hN hYtop
  have h' := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hf1, hf2⟩) h
  rw [ENNReal.toReal_mul, toReal_eNorm, Real.norm_eq_abs, ENNReal.toReal_add hf1 hf2,
    ENNReal.toReal_mul, ENNReal.toReal_mul] at h'
  rw [div_mul_eq_mul_div, le_div_iff₀ hV0]
  have h1 := mul_nonneg (ENNReal.toReal_nonneg (a := X))
    (ENNReal.toReal_nonneg (a := eLpNorm u (ENNReal.ofReal r)
      (volume.restrict {y | len (y - x₀) < R})))
  have h2 := mul_nonneg (ENNReal.toReal_nonneg (a := V ^ (1 - 1 / r)))
    (ENNReal.toReal_nonneg (a := eLpNorm (E4_gradLen u) (ENNReal.ofReal r)
      (volume.restrict {y | len (y - x₀) < R})))
  nlinarith

/-- The weak gradient of a Sobolev element agrees a.e. with the classical gradient of a smooth
representative. -/
theorem E4_grad_ae {Ω : TopologicalSpace.Opens (Fin n → ℝ)} {r : ℝ} [Fact (1 ≤ r)]
    (a : SobolevSpace Ω r) {f : (Fin n → ℝ) → ℝ} (hf : ContDiffOn ℝ ∞ f (Ω : Set (Fin n → ℝ)))
    (haf : a.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] f) :
    ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))), ∀ i,
      a.grad x i = fderiv ℝ f x (Pi.single i 1) := by
  rw [ae_all_iff]
  intro i
  have hΩ : IsOpen (Ω : Set (Fin n → ℝ)) := Ω.isOpen
  have hW : HasWeakGradient Ω (⇑a.value) (fun x i => a.grad x i) := a.2
  have hF := hasWeakGradient_of_contDiffOn hf
  have hr : (1 : ℝ≥0∞) ≤ ENNReal.ofReal r := ENNReal.one_le_ofReal.2 Fact.out
  have hG : LocallyIntegrableOn (fun x => a.grad x i) Ω volume := by
    refine locallyIntegrableOn_of_locallyIntegrable_restrict ?_
    exact ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).comp_memLp
      a.grad).locallyIntegrable hr
  have hD : LocallyIntegrableOn (fun x => fderiv ℝ f x (Pi.single i 1)) Ω volume :=
    ((hf.continuousOn_fderiv_of_isOpen hΩ (by simp)).clm_apply
      continuousOn_const).locallyIntegrableOn hΩ.measurableSet
  have key := hΩ.ae_eq_zero_of_integral_contDiff_smul_eq_zero (hG.sub hD)
    (fun φ hφ hφc hφΩ => ?_)
  · rw [ae_restrict_iff' hΩ.measurableSet]
    filter_upwards [key] with x hx hxΩ
    have := hx hxΩ
    simpa [sub_eq_zero] using this
  · obtain ⟨-, h2, h3⟩ := hW i φ hφ hφc hφΩ
    obtain ⟨-, h2', h3'⟩ := hF i φ hφ hφc hφΩ
    have e : ∫ x in (Ω : Set (Fin n → ℝ)), a.value x * fderiv ℝ φ x (Pi.single i 1) =
        ∫ x in (Ω : Set (Fin n → ℝ)), f x * fderiv ℝ φ x (Pi.single i 1) :=
      integral_congr_ae (haf.mono fun x hx => by simp only [hx])
    have hφ0 : ∀ x, x ∉ (Ω : Set (Fin n → ℝ)) → φ x = 0 := fun x hx =>
      image_eq_zero_of_notMem_tsupport fun h => hx (hφΩ h)
    have e0 : ∫ x, φ x • (a.grad x i - fderiv ℝ f x (Pi.single i 1)) =
        ∫ x in (Ω : Set (Fin n → ℝ)), φ x • (a.grad x i - fderiv ℝ f x (Pi.single i 1)) :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by simp [hφ0 x hx]).symm
    have e2 : ∫ x in (Ω : Set (Fin n → ℝ)), φ x • (a.grad x i - fderiv ℝ f x (Pi.single i 1)) =
        (∫ x in (Ω : Set (Fin n → ℝ)), a.grad x i * φ x) -
          ∫ x in (Ω : Set (Fin n → ℝ)), fderiv ℝ f x (Pi.single i 1) * φ x := by
      rw [← integral_sub h2 h2']
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      simp only [smul_eq_mul]
      ring
    change ∫ x, φ x • (a.grad x i - fderiv ℝ f x (Pi.single i 1)) = 0
    rw [e0, e2]
    linarith

theorem E4_value_sub {Ω : TopologicalSpace.Opens (Fin n → ℝ)} {r : ℝ} [Fact (1 ≤ r)]
    (a b : SobolevSpace Ω r) : (a - b).value = a.value - b.value := by
  simp only [SobolevSpace.value, Submodule.coe_sub, WithLp.ofLp_sub, Prod.fst_sub]

theorem E4_grad_sub {Ω : TopologicalSpace.Opens (Fin n → ℝ)} {r : ℝ} [Fact (1 ≤ r)]
    (a b : SobolevSpace Ω r) : (a - b).grad = a.grad - b.grad := by
  simp only [SobolevSpace.grad, Submodule.coe_sub, WithLp.ofLp_sub, Prod.snd_sub]

theorem E4_norm_value_le {Ω : TopologicalSpace.Opens (Fin n → ℝ)} {r : ℝ} [Fact (1 ≤ r)]
    (a : SobolevSpace Ω r) : ‖a.value‖ ≤ ‖a‖ :=
  WithLp.norm_fst_le _ _

theorem E4_norm_grad_le {Ω : TopologicalSpace.Opens (Fin n → ℝ)} {r : ℝ} [Fact (1 ≤ r)]
    (a : SobolevSpace Ω r) : ‖a.grad‖ ≤ ‖a‖ :=
  WithLp.norm_snd_le _ _

/-- For a smooth representative, the `Lʳ` norm of the classical gradient length is that of the
weak gradient. -/
theorem E4_eLpNorm_gradLen_eq {Ω : TopologicalSpace.Opens (Fin n → ℝ)} {r : ℝ} [Fact (1 ≤ r)]
    (a : SobolevSpace Ω r) {f : (Fin n → ℝ) → ℝ} (hf : ContDiffOn ℝ ∞ f (Ω : Set (Fin n → ℝ)))
    (haf : a.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] f) :
    eLpNorm (E4_gradLen f) (ENNReal.ofReal r) (volume.restrict (Ω : Set (Fin n → ℝ))) =
      eLpNorm (⇑a.grad) (ENNReal.ofReal r) (volume.restrict (Ω : Set (Fin n → ℝ))) := by
  refine eLpNorm_congr_norm_ae (E4_measurable_gradLen f).aestronglyMeasurable
    (Lp.aestronglyMeasurable _) ?_
  filter_upwards [E4_grad_ae a hf haf] with x hx
  rw [Real.norm_eq_abs, E4_gradLen, abs_of_nonneg (PLaplace.len_nonneg _)]
  simp_rw [← hx]
  rw [PLaplace.len_eq_euclideanNorm]

/-- Morrey's Hölder estimate for a smooth representative of a Sobolev element on a ball. -/
theorem E4_holder_sobolev {r : ℝ} [Fact (1 ≤ r)] (hr1 : 1 < r) (hnr : (n : ℝ) < r)
    {κ : ℝ≥0∞} (hκ0 : 0 < κ) (hκtop : κ ≠ ⊤)
    (hκ : ∀ (x : Fin n → ℝ) (s : ℝ),
      volume {y : Fin n → ℝ | len (y - x) ≤ s} = ENNReal.ofReal s ^ n * κ)
    {x₀ : Fin n → ℝ} {R : ℝ} (hR : 0 < R) (a : SobolevSpace (euclidBall x₀ R) r)
    {f : (Fin n → ℝ) → ℝ} (hf : ContDiffOn ℝ ∞ f (euclidBall x₀ R : Set (Fin n → ℝ)))
    (haf : a.value =ᵐ[volume.restrict (euclidBall x₀ R : Set (Fin n → ℝ))] f)
    {x y : Fin n → ℝ} (hx : len (x - x₀) < R) (hy : len (y - x₀) < R) :
    |f x - f y| ≤ 2 * 4 ^ n * ((κ ^ (1 - 1 / r)).toReal * (1 / (1 - (n : ℝ) / r))) /
      κ.toReal * len (x - y) ^ (1 - (n : ℝ) / r) * ‖a.grad‖ := by
  have hM : eLpNorm (E4_gradLen f) (ENNReal.ofReal r)
      (volume.restrict {y | len (y - x₀) < R}) =
      eLpNorm (⇑a.grad) (ENNReal.ofReal r)
        (volume.restrict (euclidBall x₀ R : Set (Fin n → ℝ))) :=
    E4_eLpNorm_gradLen_eq a hf haf
  have h := E4_osc_real hr1 hnr hκ0 hκtop hκ hR (hf.of_le (by simp))
    (by rw [hM]; exact Lp.eLpNorm_ne_top _) hx hy
  rwa [hM, ← Lp.norm_def] at h

/-- The sup bound for a smooth representative of a Sobolev element on a ball. -/
theorem E4_sup_sobolev {r : ℝ} [Fact (1 ≤ r)] (hr1 : 1 < r) (hnr : (n : ℝ) < r)
    {κ : ℝ≥0∞} (hκ0 : 0 < κ) (hκtop : κ ≠ ⊤)
    (hκ : ∀ (x : Fin n → ℝ) (s : ℝ),
      volume {y : Fin n → ℝ | len (y - x) ≤ s} = ENNReal.ofReal s ^ n * κ)
    {x₀ : Fin n → ℝ} {R : ℝ} (hR : 0 < R) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (a : SobolevSpace (euclidBall x₀ R) r) (f : (Fin n → ℝ) → ℝ),
      ContDiffOn ℝ ∞ f (euclidBall x₀ R : Set (Fin n → ℝ)) →
      a.value =ᵐ[volume.restrict (euclidBall x₀ R : Set (Fin n → ℝ))] f →
      ∀ x, len (x - x₀) < R → |f x| ≤ K * ‖a‖ := by
  obtain ⟨K, hK0, hK⟩ := E4_sup_real hr1 hnr hκ0 hκtop hκ (x₀ := x₀) hR
  refine ⟨2 * K, by positivity, fun a f hf haf x hx => ?_⟩
  have hM : eLpNorm (E4_gradLen f) (ENNReal.ofReal r)
      (volume.restrict {y | len (y - x₀) < R}) =
      eLpNorm (⇑a.grad) (ENNReal.ofReal r)
        (volume.restrict (euclidBall x₀ R : Set (Fin n → ℝ))) :=
    E4_eLpNorm_gradLen_eq a hf haf
  have hN : eLpNorm f (ENNReal.ofReal r) (volume.restrict {y | len (y - x₀) < R}) =
      eLpNorm (⇑a.value) (ENNReal.ofReal r)
        (volume.restrict (euclidBall x₀ R : Set (Fin n → ℝ))) :=
    eLpNorm_congr_ae haf.symm
  have h := hK f (hf.of_le (by simp)) (by rw [hM]; exact Lp.eLpNorm_ne_top _)
    (by rw [hN]; exact Lp.eLpNorm_ne_top _) x hx
  rw [hM, hN, ← Lp.norm_def, ← Lp.norm_def] at h
  have h1 := E4_norm_grad_le a
  have h2 := E4_norm_value_le a
  calc |f x| ≤ K * (‖a.grad‖ + ‖a.value‖) := h
    _ ≤ K * (‖a‖ + ‖a‖) := by gcongr
    _ = 2 * K * ‖a‖ := by ring

end E4Helpers

/-- Morrey on round balls: for `n ≥ 2` and `r > n`, every `w ∈ W^{1,r}(B(x₀, R))`, `R > 0`, has a
representative continuous on the closed ball with Hölder bound of order `1 - n/r`, constant
`C(n, r)` times the Euclidean gradient `Lʳ` norm. -/
theorem morrey_closedBall {n : ℕ} (hn : 2 ≤ n) (r : ℝ) [Fact (1 ≤ r)] (hr : (n : ℝ) < r) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x₀ : Fin n → ℝ) (R : ℝ), 0 < R →
      ∀ w : SobolevSpace (euclidBall x₀ R) r, ∃ f : (Fin n → ℝ) → ℝ,
        f =ᵐ[volume.restrict (euclidBall x₀ R : Set (Fin n → ℝ))] ⇑w.value ∧
        ContinuousOn f {y | len (y - x₀) ≤ R} ∧
        ∀ x ∈ {y | len (y - x₀) ≤ R}, ∀ y ∈ {y | len (y - x₀) ≤ R},
          |f x - f y| ≤ C * len (x - y) ^ (1 - (n : ℝ) / r) *
            (eLpNorm (⇑w.grad) (ENNReal.ofReal r)
              (volume.restrict (euclidBall x₀ R : Set (Fin n → ℝ)))).toReal := by
  have hn0 : 0 < n := by omega
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hr1 : 1 < r := by linarith
  have hr0 : 0 < r := by linarith
  have hα : 0 < 1 - (n : ℝ) / r := by linarith [(div_lt_one hr0).2 hr]
  have hq : 0 ≤ 1 - 1 / r := by rw [sub_nonneg, div_le_one hr0]; linarith
  obtain ⟨κ, hκ0, hκtop, hκ⟩ := E4_volume_lenBall hn0
  have hCpos : 0 < 2 * 4 ^ n * ((κ ^ (1 - 1 / r)).toReal * (1 / (1 - (n : ℝ) / r))) /
      κ.toReal := by
    have h1 : 0 < (κ ^ (1 - 1 / r)).toReal :=
      ENNReal.toReal_pos (ENNReal.rpow_pos hκ0 hκtop).ne' (ENNReal.rpow_ne_top_of_nonneg hq hκtop)
    have h2 : 0 < κ.toReal := ENNReal.toReal_pos hκ0.ne' hκtop
    have h3 : 0 < 1 / (1 - (n : ℝ) / r) := one_div_pos.2 hα
    positivity
  refine ⟨_, hCpos, fun x₀ R hR w => ?_⟩
  obtain ⟨C, hC⟩ : ∃ C : ℝ, C = 2 * 4 ^ n * ((κ ^ (1 - 1 / r)).toReal *
      (1 / (1 - (n : ℝ) / r))) / κ.toReal := ⟨_, rfl⟩
  rw [← hC] at hCpos ⊢
  rw [← Lp.norm_def]
  obtain ⟨wseq, fseq, hfs, hlim⟩ := exists_smoothOn_approx (euclidBall x₀ R) r w
  obtain ⟨K, hK0, hK⟩ := E4_sup_sobolev hr1 hr hκ0 hκtop hκ (x₀ := x₀) hR
  have hhol : ∀ j x y, len (x - x₀) < R → len (y - x₀) < R →
      |fseq j x - fseq j y| ≤ C * len (x - y) ^ (1 - (n : ℝ) / r) * ‖(wseq j).grad‖ := by
    intro j x y hx hy
    rw [hC]
    exact E4_holder_sobolev hr1 hr hκ0 hκtop hκ hR (wseq j) (hfs j).1 (hfs j).2 hx hy
  -- pointwise Cauchy on the open ball
  have hcauchy : ∀ x, len (x - x₀) < R → CauchySeq (fun j => fseq j x) := by
    intro x hx
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hlim.cauchySeq (ε / (K + 1)) (by positivity)
    refine ⟨N, fun j hj k hk => ?_⟩
    have hdiff := (hfs j).1.sub (hfs k).1
    have hae : (wseq j - wseq k).value =ᵐ[volume.restrict (euclidBall x₀ R : Set (Fin n → ℝ))]
        (fun z => fseq j z - fseq k z) := by
      rw [E4_value_sub]
      filter_upwards [Lp.coeFn_sub (wseq j).value (wseq k).value, (hfs j).2, (hfs k).2]
        with z h1 h2 h3
      rw [h1, Pi.sub_apply, h2, h3]
    have h := hK (wseq j - wseq k) _ hdiff hae x hx
    rw [Real.dist_eq]
    calc |fseq j x - fseq k x| ≤ K * ‖wseq j - wseq k‖ := h
      _ = K * dist (wseq j) (wseq k) := by rw [dist_eq_norm]
      _ ≤ K * (ε / (K + 1)) := by gcongr; exact (hN j hj k hk).le
      _ < ε := by
          rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
          nlinarith
  obtain ⟨F, hFdef⟩ : ∃ F : (Fin n → ℝ) → ℝ,
      F = fun x => Filter.limUnder Filter.atTop (fun j => fseq j x) := ⟨_, rfl⟩
  have hF : ∀ x, len (x - x₀) < R → Filter.Tendsto (fun j => fseq j x) Filter.atTop (nhds (F x))
      := by
    intro x hx
    rw [hFdef]
    exact tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete (hcauchy x hx))
  -- the gradients and values converge
  have hgrad : Filter.Tendsto (fun j => ‖(wseq j).grad‖) Filter.atTop (nhds ‖w.grad‖) := by
    have : Filter.Tendsto (fun j => (wseq j).grad) Filter.atTop (nhds w.grad) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun j => norm_nonneg _) (fun j => ?_)
        (tendsto_iff_norm_sub_tendsto_zero.1 hlim)
      rw [← E4_grad_sub]
      exact E4_norm_grad_le _
    exact this.norm
  have hFhol : ∀ x y, len (x - x₀) < R → len (y - x₀) < R →
      |F x - F y| ≤ C * len (x - y) ^ (1 - (n : ℝ) / r) * ‖w.grad‖ := by
    intro x y hx hy
    exact le_of_tendsto_of_tendsto' (((hF x hx).sub (hF y hy)).abs)
      (tendsto_const_nhds.mul hgrad) fun j => hhol j x y hx hy
  have hFae : ∀ᵐ x ∂(volume.restrict (euclidBall x₀ R : Set (Fin n → ℝ))), F x = w.value x := by
    have hv : Filter.Tendsto (fun j => (wseq j).value) Filter.atTop (nhds w.value) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun j => norm_nonneg _) (fun j => ?_)
        (tendsto_iff_norm_sub_tendsto_zero.1 hlim)
      rw [← E4_value_sub]
      exact E4_norm_value_le _
    have hm := tendstoInMeasure_of_tendsto_eLpNorm (ENNReal.ofReal_pos.2 hr0).ne'
      ((Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).1 hv)
    obtain ⟨ns, hns, hae⟩ := hm.exists_seq_tendsto_ae
    have hall : ∀ᵐ x ∂(volume.restrict (euclidBall x₀ R : Set (Fin n → ℝ))),
        ∀ j, (wseq j).value x = fseq j x := ae_all_iff.2 fun j => (hfs j).2
    filter_upwards [hae, hall, ae_restrict_mem (euclidBall x₀ R).isOpen.measurableSet]
      with x h1 h2 h3
    have h4 : Filter.Tendsto (fun i => fseq (ns i) x) Filter.atTop (nhds (F x)) :=
      (hF x h3).comp hns.tendsto_atTop
    simp only [h2] at h1
    exact tendsto_nhds_unique h4 h1
  -- radial extension to the closed ball
  have hθ : ∀ k : ℕ, 0 ≤ 1 - 1 / ((k : ℝ) + 1) ∧ 1 - 1 / ((k : ℝ) + 1) < 1 := by
    intro k
    have h1 : 0 < 1 / ((k : ℝ) + 1) := by positivity
    have h2 : 1 / ((k : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith [k.cast_nonneg (α := ℝ)]
    constructor <;> linarith
  obtain ⟨p, hpdef⟩ : ∃ p : ℕ → (Fin n → ℝ) → (Fin n → ℝ),
      p = fun (k : ℕ) x => x₀ + (1 - 1 / ((k : ℝ) + 1)) • (x - x₀) := ⟨_, rfl⟩
  have hpin : ∀ k x, len (x - x₀) ≤ R → len (p k x - x₀) < R := by
    intro k x hx
    rw [hpdef]
    simp only [add_sub_cancel_left]
    rw [E4_len_smul, abs_of_nonneg (hθ k).1]
    calc (1 - 1 / ((k : ℝ) + 1)) * len (x - x₀) ≤ (1 - 1 / ((k : ℝ) + 1)) * R :=
          mul_le_mul_of_nonneg_left hx (hθ k).1
      _ < R := by nlinarith [(hθ k).2]
  have hpp : ∀ k x y, p k x - p k y = (1 - 1 / ((k : ℝ) + 1)) • (x - y) := by
    intro k x y
    rw [hpdef]
    module
  have htend0 : Filter.Tendsto (fun N : ℕ => C * (R * (1 / ((N : ℝ) + 1))) ^ (1 - (n : ℝ) / r) *
      ‖w.grad‖) Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun N : ℕ => R * (1 / ((N : ℝ) + 1))) Filter.atTop (nhds 0) := by
      simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul R
    have h2 := (Real.continuousAt_rpow_const 0 (1 - (n : ℝ) / r) (Or.inr hα.le)).tendsto.comp h1
    rw [Real.zero_rpow hα.ne'] at h2
    simpa using (h2.const_mul C).mul_const ‖w.grad‖
  have hcauchy2 : ∀ x, len (x - x₀) ≤ R → CauchySeq (fun k => F (p k x)) := by
    intro x hx
    refine cauchySeq_of_le_tendsto_0 _ (fun k m N hk hm => ?_) htend0
    rw [Real.dist_eq]
    refine (hFhol _ _ (hpin k x hx) (hpin m x hx)).trans ?_
    have hkm : p k x - p m x = (1 / ((m : ℝ) + 1) - 1 / ((k : ℝ) + 1)) • (x - x₀) := by
      rw [hpdef]
      module
    have hk' : 1 / ((k : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hk 1)
    have hm' : 1 / ((m : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hm 1)
    have hk0 : 0 < 1 / ((k : ℝ) + 1) := by positivity
    have hm0 : 0 < 1 / ((m : ℝ) + 1) := by positivity
    have hlen : len (p k x - p m x) ≤ R * (1 / ((N : ℝ) + 1)) := by
      rw [hkm, E4_len_smul, mul_comm R]
      exact mul_le_mul (abs_sub_le_iff.2 ⟨by linarith, by linarith⟩) hx (PLaplace.len_nonneg _)
        (by positivity)
    gcongr
    exact PLaplace.len_nonneg _
  obtain ⟨f, hfdef⟩ : ∃ f : (Fin n → ℝ) → ℝ,
      f = fun x => Filter.limUnder Filter.atTop (fun k => F (p k x)) := ⟨_, rfl⟩
  have hftend : ∀ x, len (x - x₀) ≤ R → Filter.Tendsto (fun k => F (p k x)) Filter.atTop (nhds
      (f x)) := by
    intro x hx
    rw [hfdef]
    exact tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete (hcauchy2 x hx))
  have hfF : ∀ x, len (x - x₀) < R → f x = F x := by
    intro x hx
    have : Filter.Tendsto (fun k => F (p k x)) Filter.atTop (nhds (F x)) := by
      rw [tendsto_iff_dist_tendsto_zero]
      refine squeeze_zero (fun k => dist_nonneg) (fun k => ?_) htend0
      rw [Real.dist_eq]
      refine (hFhol _ _ (hpin k x hx.le) hx).trans ?_
      have hpx : p k x - x = (-(1 / ((k : ℝ) + 1))) • (x - x₀) := by
        rw [hpdef]
        module
      have hlen : len (p k x - x) ≤ R * (1 / ((k : ℝ) + 1)) := by
        rw [hpx, E4_len_smul, abs_neg, abs_of_pos (by positivity), mul_comm R]
        exact mul_le_mul_of_nonneg_left hx.le (by positivity)
      gcongr
      exact PLaplace.len_nonneg _
    exact tendsto_nhds_unique (hftend x hx.le) this
  have hfhol : ∀ x, len (x - x₀) ≤ R → ∀ y, len (y - x₀) ≤ R →
      |f x - f y| ≤ C * len (x - y) ^ (1 - (n : ℝ) / r) * ‖w.grad‖ := by
    intro x hx y hy
    refine le_of_tendsto' (((hftend x hx).sub (hftend y hy)).abs) fun k => ?_
    refine (hFhol _ _ (hpin k x hx) (hpin k y hy)).trans ?_
    have hlen : len (p k x - p k y) ≤ len (x - y) := by
      rw [hpp, E4_len_smul, abs_of_nonneg (hθ k).1]
      exact mul_le_of_le_one_left (PLaplace.len_nonneg _) (hθ k).2.le
    gcongr
    exact PLaplace.len_nonneg _
  have hlen0 : len (0 : Fin n → ℝ) = 0 := by
    rw [PLaplace.len_eq_euclideanNorm, WithLp.toLp_zero, norm_zero]
  refine ⟨f, ?_, ?_, fun x hx y hy => hfhol x hx y hy⟩
  · filter_upwards [hFae, ae_restrict_mem (euclidBall x₀ R).isOpen.measurableSet] with x h1 h2
    rw [hfF x h2, h1]
  · intro x hx
    rw [ContinuousWithinAt, tendsto_iff_dist_tendsto_zero]
    have hc : Continuous fun y : Fin n → ℝ =>
        C * len (y - x) ^ (1 - (n : ℝ) / r) * ‖w.grad‖ :=
      (continuous_const.mul ((PLaplace.continuous_len.comp (continuous_id.sub
          continuous_const)).rpow_const
        fun _ => Or.inr hα.le)).mul continuous_const
    have hg : Filter.Tendsto (fun y : Fin n → ℝ => C * len (y - x) ^ (1 - (n : ℝ) / r) * ‖w.grad‖)
        (nhdsWithin x {y | len (y - x₀) ≤ R}) (nhds 0) := by
      have := hc.continuousWithinAt (s := {y | len (y - x₀) ≤ R}) (x := x)
      rwa [ContinuousWithinAt, sub_self, hlen0, Real.zero_rpow hα.ne', mul_zero,
        zero_mul] at this
    refine squeeze_zero' (Filter.Eventually.of_forall fun y => dist_nonneg) ?_ hg
    filter_upwards [self_mem_nhdsWithin] with y hy
    rw [Real.dist_eq]
    exact hfhol y hy x hx

end PLaplace

end
