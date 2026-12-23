/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Library.Sobolev.Trace.Defs
public import LeanPool.SolaUnique.Library.Sobolev.Trace.Operator
public import LeanPool.SolaUnique.Library.Geometry.ChartPullback.Sobolev
public import LeanPool.SolaUnique.Library.Geometry.LipschitzDomain.Charts
public import LeanPool.SolaUnique.Library.Geometry.LipschitzDomain.AmbientDensity
public import LeanPool.SolaUnique.Library.Sobolev.Product.CompactSupport
public import LeanPool.SolaUnique.Library.Sobolev.Weak.Graph
public import LeanPool.SolaUnique.Frozen.Basic.IsLipschitzDomain
public import LeanPool.SolaUnique.Frozen.Sobolev.ZeroTraceSubspace
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Geometry.Euclidean.Volume.Measure
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.Topology.EMetricSpace.Lipschitz
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.ContDiff.Convolution
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.MeasureTheory.Integral.MeanInequalities
public import Mathlib.MeasureTheory.Measure.Hausdorff
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import LeanPool.SolaUnique.Library.Common.Sobolev.BoundaryCharts
public import LeanPool.SolaUnique.Library.Common.CoordinateGeometry
public import LeanPool.SolaUnique.Library.Common.Sobolev.NormIntegrals
public import LeanPool.SolaUnique.Library.Common.Sobolev.SobolevTests

/-!
# The kernel of the boundary trace

`ker_trace`: on a bounded Lipschitz domain `Ω ⊆ ℝⁿ`, `n ≥ 2`, `1 ≤ s < ∞`, every trace operator
`T` (`IsTraceOperator hn Ω hb hΩ s T`) has kernel `W^{1,s}_0(Ω)` (`zeroTraceSubspace Ω s`).

Route.
* `⊇` (`DT2_le_ker`): the class of a smooth `φ` with compact support in `Ω` is continuous on
  `closure Ω` and vanishes on `frontier Ω`, so `T` maps it to `0`; the kernel of the continuous `T`
  is closed and contains the generators of `W^{1,s}_0(Ω)`.
* Chart estimate (`DT2_chart`): for a boundary chart `Ψ` of the Lipschitz chart theorem and smooth
compactly supported `φ`,
  on the image of the layer box `(-1, 1)^k × (0, δ)`,
  `∫ |φ|ˢ ≤ C (δ ∫_{target} |φ|ˢ dσ + δˢ ∫ |Dφ|ˢ)`. On each normal line `t ↦ φ(Ψ(y, t))` is
  Lipschitz with derivative at most `L |Dφ|` (`DT2_deriv_le`), so the fundamental theorem of
  calculus and Hölder give `∫₀^δ |q|ˢ ≤ 2^(s-1) (δ |q 0|ˢ + δˢ ∫₀^δ |q'|ˢ)` (`DT2_line`); Fubini,
  the Lipschitz image bound for Lebesgue measure (`DT2_lintegral_image_le`) and the comparison of
  Lebesgue measure on the face with the surface measure (`DT2_face_le`) finish.
* Layer estimate (`DT2_layer_bound`): the `ε`-layer `{x ∈ Ω | dist(x, Ωᶜ) < ε}` (`DT2_layer`) is
  covered by the chart images of the layer boxes of height `c ε` (Lebesgue number of the chart
  cover of the compact frontier, nearest points `DT2_exists_frontier`), and those images lie in
  the `κ ε`-layer, so `∫_{ε-layer} |φ|ˢ ≤ C (ε ∫ |φ|ˢ dσ + εˢ ∫_{κε-layer} |Dφ|ˢ)`.
* `⊆` (`DT2_mem_of_ker`): for `u ∈ ker T` take the ambient smooth approximants `φᵢ`, with
  classes `tᵢ → u`. A mollified clamped distance gives a smooth cutoff `η` vanishing on the
  `ε`-layer, equal to `1` beyond `4ε`, with `|Dη| ≤ 1/ε` (`DT2_cutoff`); `η φᵢ` has compact
  support in `Ω`, so its class lies in `W^{1,s}_0(Ω)`
  (`exists_zeroTrace_of_smooth_compactSupport`). By the layer estimate
  `‖tᵢ - [η φᵢ]‖ˢ ≤ P_ε ∫ |φᵢ|ˢ dσ + Q ∫_{5κε-layer} |Dφᵢ|ˢ` with `Q` independent of `ε`
  (`DT2_cut_bound`). Here `∫ |φᵢ|ˢ dσ = ‖T tᵢ‖ˢ ≤ (‖T‖ ‖tᵢ - u‖)ˢ → 0` (`DT2_trace_bound`) and the
  gradient term tends to the gradient mass of `u` on a thin layer (`DT2_grad_bound`), which is
  small for small `ε` (`DT2_layer_tendsto`). Since `W^{1,s}_0(Ω)` is closed, `u` lies in it. When
  `frontier Ω = ∅`, `Ω` is compact and the compact-support criterion applies directly.

The cutoff argument works for every `s ≥ 1`; Hardy's inequality is not used.
-/

public section

open MeasureTheory
open scoped ContDiff NNReal

namespace PLaplace

section DT2Helpers

open Set Filter Topology Metric
open scoped ENNReal Convolution

/-- The layer `(-1, 1)^k × (0, δ)` of the cube, last coordinate normal. -/
abbrev DT2_box (k : ℕ) (δ : ℝ) : TopologicalSpace.Opens (Fin (k + 1) → ℝ) :=
  openBox (Fin.insertNth (Fin.last k) 0 fun _ => -1) (Fin.insertNth (Fin.last k) δ fun _ => 1)

/-- A point of the layer box lies in the cube, at height in `(0, δ)`. -/
theorem DT2_box_sub {k : ℕ} {δ : ℝ} (hδ : δ ≤ 1) {x : Fin (k + 1) → ℝ}
    (hx : x ∈ (DT2_box k δ : Set (Fin (k + 1) → ℝ))) :
    x ∈ (openBox (n := k + 1) (fun _ => -1) (fun _ => 1) : Set (Fin (k + 1) → ℝ)) ∧
      0 < x (Fin.last k) ∧ x (Fin.last k) < δ := by
  rw [← Fin.insertNth_self_removeNth (Fin.last k) x] at hx ⊢
  obtain ⟨ht, hy⟩ := (insertLast_mem_openBox _ _ _ _ _ _).1 hx
  refine ⟨(insertLast_mem_openCube _ _).2 ⟨⟨by linarith [ht.1], by linarith [ht.2]⟩, hy⟩, ?_⟩
  rw [Fin.insertNth_apply_same]
  exact ht

/-- The Euclidean norm of a vector with all coordinates at most `M` is at most `n M`. -/
theorem DT2_euclid_le {n : ℕ} (v : Fin n → ℝ) {M : ℝ} (hM : 0 ≤ M) (h : ∀ i, |v i| ≤ M) :
    ‖(WithLp.toLp 2 v : EuclideanSpace ℝ (Fin n))‖ ≤ n * M := by
  rw [EuclideanSpace.norm_eq]
  convert sqrt_sum_mul_self_le_dim_mul v hM h using 2
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [Real.norm_eq_abs, sq]

/-- The vector of partial derivatives is bounded by the operator norm. -/
theorem DT2_grad_le {n : ℕ} (L : (Fin n → ℝ) →L[ℝ] ℝ) :
    ‖(WithLp.toLp 2 (fun i => L (Pi.single i 1)) : EuclideanSpace ℝ (Fin n))‖ ≤ n * ‖L‖ :=
  DT2_euclid_le _ (norm_nonneg L) fun i => by
    rw [← Real.norm_eq_abs]
    have h1 : ‖(Pi.single i (1 : ℝ) : Fin n → ℝ)‖ ≤ 1 :=
      (pi_norm_le_iff_of_nonneg zero_le_one).2 fun j => by
        by_cases hj : j = i <;> simp [hj]
    calc ‖L (Pi.single i 1)‖ ≤ ‖L‖ * ‖(Pi.single i (1 : ℝ) : Fin n → ℝ)‖ := L.le_opNorm _
      _ ≤ ‖L‖ * 1 := by gcongr
      _ = ‖L‖ := mul_one _

/-- The operator norm is bounded by the vector of partial derivatives. -/
theorem DT2_opNorm_le {n : ℕ} (L : (Fin n → ℝ) →L[ℝ] ℝ) :
    ‖L‖ ≤ n * ‖(WithLp.toLp 2 (fun i => L (Pi.single i 1)) : EuclideanSpace ℝ (Fin n))‖ := by
  classical
  set G : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun i => L (Pi.single i 1)) with hG
  refine L.opNorm_le_bound (by positivity) fun v => ?_
  have hv : L v = ∑ i, v i * L (Pi.single i 1) := by
    conv_lhs => rw [pi_eq_sum_univ' v]
    simp [map_sum, map_smul, smul_eq_mul]
  calc ‖L v‖ = ‖∑ i, v i * L (Pi.single i 1)‖ := by rw [hv]
    _ ≤ ∑ i, ‖v i * L (Pi.single i 1)‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin n, ‖v‖ * ‖G‖ := Finset.sum_le_sum fun i _ => by
        rw [norm_mul]
        exact mul_le_mul (norm_le_pi_norm v i) (PiLp.norm_apply_le G i) (norm_nonneg _)
          (norm_nonneg _)
    _ = n * ‖G‖ * ‖v‖ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

/-- A map with a Euclidean Lipschitz bound is Lipschitz for the sup norm. -/
theorem DT2_lip_of_len {n : ℕ} {g : (Fin n → ℝ) → (Fin n → ℝ)} {S : Set (Fin n → ℝ)} {A : ℝ≥0}
    (h : ∀ x ∈ S, ∀ y ∈ S, len (g x - g y) ≤ A * len (x - y)) :
    LipschitzOnWith (A * (n : ℝ≥0)) g S := by
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
  rw [dist_eq_norm, dist_eq_norm]
  calc ‖g x - g y‖ ≤ len (g x - g y) := norm_le_len _
    _ ≤ A * len (x - y) := h x hx y hy
    _ ≤ A * (n * ‖x - y‖) := by gcongr; exact len_le _
    _ = ((A * (n : ℝ≥0) : ℝ≥0) : ℝ) * ‖x - y‖ := by push_cast; ring

/-- The insertion of the last coordinate is `1`-Lipschitz. -/
theorem DT2_lip_ins {k : ℕ} (y : Fin k → ℝ) :
    LipschitzWith 1 fun t : ℝ => (Fin.insertNth (Fin.last k) t y : Fin (k + 1) → ℝ) := by
  refine LipschitzWith.of_dist_le_mul fun t t' => ?_
  rw [NNReal.coe_one, one_mul]
  refine (dist_pi_le_iff dist_nonneg).2 ((Fin.forall_iff_succAbove (Fin.last k)).2 ⟨?_, ?_⟩)
  · rw [Fin.insertNth_apply_same, Fin.insertNth_apply_same]
  · intro j
    rw [Fin.insertNth_apply_succAbove, Fin.insertNth_apply_succAbove, dist_self]
    exact dist_nonneg

/-- The Euclidean length of the difference of two points on one normal line. -/
theorem DT2_len_ins_sub {k : ℕ} (t t' : ℝ) (y : Fin k → ℝ) :
    len ((Fin.insertNth (Fin.last k) t y : Fin (k + 1) → ℝ) - Fin.insertNth (Fin.last k) t' y) =
      |t - t'| := by
  unfold len dot
  rw [Fin.sum_univ_succAbove _ (Fin.last k)]
  simp only [Pi.sub_apply, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, sub_self,
    mul_zero, Finset.sum_const_zero, add_zero]
  exact Real.sqrt_mul_self_eq_abs _

/-- Dropping the last coordinate does not increase the Euclidean length. -/
theorem DT2_len_removeNth_le {k : ℕ} (v : Fin (k + 1) → ℝ) :
    len (Fin.removeNth (Fin.last k) v) ≤ len v := by
  unfold len dot
  refine Real.sqrt_le_sqrt ?_
  rw [Fin.sum_univ_succAbove (fun i => v i * v i) (Fin.last k)]
  exact le_add_of_nonneg_left (mul_self_nonneg _)

/-- The Lipschitz image bound for Lebesgue integrals. -/
theorem DT2_lintegral_image_le {m : ℕ} {g : (Fin m → ℝ) → (Fin m → ℝ)} {K : ℝ≥0}
    {S : Set (Fin m → ℝ)} (hS : MeasurableSet S) (hg : LipschitzOnWith K g S)
    {f : (Fin m → ℝ) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x in g '' S, f x ≤ (K : ℝ≥0∞) ^ m * ∫⁻ y in S, f (g y) := by
  classical
  set g' : (Fin m → ℝ) → (Fin m → ℝ) := S.piecewise g fun _ => 0 with hg'
  have hg'm : Measurable g' := hg.continuousOn.measurable_piecewise continuousOn_const hS
  have hgg' : ∀ y ∈ S, g' y = g y := fun y hy => by simp [hg', hy]
  have hH : (μH[(m : ℝ)] : Measure (Fin m → ℝ)) = volume := by
    simpa using hausdorffMeasure_pi_real (ι := Fin m)
  have hle : volume.restrict (g '' S) ≤ ((K : ℝ≥0∞) ^ m) • (volume.restrict S).map g' := by
    rw [Measure.le_iff]
    intro E hE
    rw [Measure.restrict_apply hE, smul_apply, Measure.map_apply hg'm hE,
      Measure.restrict_apply (hg'm hE), smul_eq_mul]
    calc volume (E ∩ g '' S) ≤ volume (g '' (g' ⁻¹' E ∩ S)) := by
          refine measure_mono ?_
          rintro _ ⟨hxE, y, hy, rfl⟩
          exact ⟨y, ⟨show g' y ∈ E by rw [hgg' y hy]; exact hxE, hy⟩, rfl⟩
      _ ≤ (K : ℝ≥0∞) ^ m * volume (g' ⁻¹' E ∩ S) := by
          rw [← hH]
          have := (hg.mono (inter_subset_right : g' ⁻¹' E ∩ S ⊆ S)).hausdorffMeasure_image_le
            (d := (m : ℝ)) (Nat.cast_nonneg m)
          rwa [ENNReal.rpow_natCast] at this
  calc ∫⁻ x in g '' S, f x ≤ ∫⁻ x, f x ∂(((K : ℝ≥0∞) ^ m) • (volume.restrict S).map g') :=
        lintegral_mono' hle le_rfl
    _ = (K : ℝ≥0∞) ^ m * ∫⁻ y in S, f (g' y) := by
        rw [lintegral_smul_measure, lintegral_map hf hg'm, smul_eq_mul]
    _ = (K : ℝ≥0∞) ^ m * ∫⁻ y in S, f (g y) := by
        congr 1
        exact setLIntegral_congr_fun hS fun y hy => by rw [hgg' y hy]

/-- The derivative of `φ ∘ c` for a `K`-Lipschitz curve `c` and a `C¹` function `φ` is bounded by
`K ‖Dφ (c τ)‖`. -/
theorem DT2_deriv_le {n : ℕ} {φ : (Fin n → ℝ) → ℝ} (hφ : ContDiff ℝ 1 φ)
    {c : ℝ → (Fin n → ℝ)} {K : ℝ≥0} {U : Set ℝ} (hU : IsOpen U) (hc : LipschitzOnWith K c U)
    {τ : ℝ} (hτ : τ ∈ U) :
    ‖deriv (fun t => φ (c t)) τ‖ ≤ K * ‖fderiv ℝ φ (c τ)‖ := by
  have hdc : Continuous (fderiv ℝ φ) := hφ.continuous_fderiv (by simp)
  have hev : ∀ᶠ M in 𝓝[>] ‖fderiv ℝ φ (c τ)‖, ‖deriv (fun t => φ (c t)) τ‖ ≤ K * M := by
    filter_upwards [self_mem_nhdsWithin] with M hM
    have hM0 : 0 ≤ M := (norm_nonneg _).trans (le_of_lt hM)
    obtain ⟨r, hr, hball⟩ : ∃ r > 0, ball (c τ) r ⊆ {x | ‖fderiv ℝ φ x‖ < M} :=
      Metric.isOpen_iff.1 (isOpen_lt hdc.norm continuous_const) (c τ) hM
    have hφL : LipschitzOnWith M.toNNReal φ (ball (c τ) r) :=
      (convex_ball (c τ) r).lipschitzOnWith_of_nnNorm_fderiv_le
        (fun x _ => hφ.differentiable (by simp) x)
        (fun x hx => by
          rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal _ hM0]
          exact (hball hx).le)
    have hcont : ContinuousAt c τ := hc.continuousOn.continuousAt (hU.mem_nhds hτ)
    have hW : U ∩ c ⁻¹' ball (c τ) r ∈ 𝓝 τ :=
      inter_mem (hU.mem_nhds hτ) (hcont.preimage_mem_nhds (ball_mem_nhds (c τ) hr))
    have hlip : LipschitzOnWith (M.toNNReal * K) (fun t => φ (c t)) (U ∩ c ⁻¹' ball (c τ) r) :=
      hφL.comp (hc.mono inter_subset_left) (fun t ht => ht.2)
    have h := norm_deriv_le_of_lipschitzOn hW hlip
    rw [NNReal.coe_mul, Real.coe_toNNReal _ hM0] at h
    linarith [mul_comm M (K : ℝ)]
  have ht : Tendsto (fun M : ℝ => (K : ℝ) * M) (𝓝[>] ‖fderiv ℝ φ (c τ)‖)
      (𝓝 ((K : ℝ) * ‖fderiv ℝ φ (c τ)‖)) :=
    ((continuous_const.mul continuous_id).tendsto _).mono_left nhdsWithin_le_nhds
  exact ge_of_tendsto ht hev

/-- Hardy-type bound on one normal line: for `q` Lipschitz on `[0, δ)` with `|q'| ≤ b`,
`∫₀^δ |q|ˢ ≤ 2^(s-1) (δ |q 0|ˢ + δˢ ∫₀^δ bˢ)`. -/
theorem DT2_line {q : ℝ → ℝ} {b : ℝ → ℝ≥0∞} {δ s : ℝ} (hs : 1 ≤ s) (hδ : 0 < δ) {K : ℝ≥0}
    (hq : LipschitzOnWith K q (Ico 0 δ)) (hb : Measurable b)
    (hd : ∀ τ ∈ Ioo 0 δ, ‖deriv q τ‖ₑ ≤ b τ) :
    ∫⁻ t in Ioo 0 δ, ‖q t‖ₑ ^ s ≤
      2 ^ (s - 1) * (ENNReal.ofReal δ * ‖q 0‖ₑ ^ s +
        ENNReal.ofReal δ ^ s * ∫⁻ t in Ioo 0 δ, b t ^ s) := by
  have hs0 : 0 < s := by linarith
  set B := ∫⁻ t in Ioo 0 δ, b t with hB
  have hpt : ∀ t ∈ Ioo 0 δ, ‖q t‖ₑ ≤ ‖q 0‖ₑ + B := by
    intro t ht
    have hac : AbsolutelyContinuousOnInterval q 0 t :=
      (hq.mono (by rw [uIcc_of_le ht.1.le]; exact Icc_subset_Ico_right ht.2)
        ).absolutelyContinuousOnInterval
    have hle : ‖q t - q 0‖ₑ ≤ B := by
      rw [← hac.integral_deriv_eq_sub, intervalIntegral.integral_of_le ht.1.le]
      refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
      calc ∫⁻ x in Ioc 0 t, ‖deriv q x‖ₑ ≤ ∫⁻ x in Ioo 0 δ, ‖deriv q x‖ₑ :=
            lintegral_mono_set fun x hx => ⟨hx.1, hx.2.trans_lt ht.2⟩
        _ ≤ B := setLIntegral_mono' measurableSet_Ioo hd
    calc ‖q t‖ₑ = ‖q 0 + (q t - q 0)‖ₑ := by rw [add_sub_cancel]
      _ ≤ ‖q 0‖ₑ + ‖q t - q 0‖ₑ := eNorm_add_le _ _
      _ ≤ ‖q 0‖ₑ + B := by gcongr
  have hvol : volume (Ioo 0 δ) = ENNReal.ofReal δ := by rw [Real.volume_Ioo, sub_zero]
  have hhold : B ^ s ≤ ENNReal.ofReal δ ^ (s - 1) * ∫⁻ t in Ioo 0 δ, b t ^ s := by
    have hH := ENNReal.lintegral_mul_norm_pow_le (μ := volume.restrict (Ioo (0 : ℝ) δ))
      (f := fun t => b t ^ s) (g := fun _ => 1) (hb.pow_const s).aemeasurable aemeasurable_const
      (p := 1 / s) (q := 1 - 1 / s) (by positivity)
      (by rw [sub_nonneg, div_le_one hs0]; exact hs) (by ring)
    have e : ∀ t, (b t ^ s) ^ (1 / s) = b t := fun t => by
      rw [← ENNReal.rpow_mul, mul_one_div_cancel hs0.ne', ENNReal.rpow_one]
    simp only [ENNReal.one_rpow, mul_one, e, lintegral_const, Measure.restrict_apply_univ,
      hvol, one_mul] at hH
    calc B ^ s ≤ ((∫⁻ t in Ioo 0 δ, b t ^ s) ^ (1 / s) * ENNReal.ofReal δ ^ (1 - 1 / s)) ^ s :=
          ENNReal.rpow_le_rpow hH hs0.le
      _ = ENNReal.ofReal δ ^ (s - 1) * ∫⁻ t in Ioo 0 δ, b t ^ s := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ hs0.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
            one_div_mul_cancel hs0.ne', ENNReal.rpow_one, sub_mul, one_mul,
            one_div_mul_cancel hs0.ne', mul_comm]
  calc ∫⁻ t in Ioo 0 δ, ‖q t‖ₑ ^ s
      ≤ ∫⁻ _t in Ioo 0 δ, 2 ^ (s - 1) * (‖q 0‖ₑ ^ s + B ^ s) :=
        setLIntegral_mono' measurableSet_Ioo fun t ht =>
          (ENNReal.rpow_le_rpow (hpt t ht) hs0.le).trans
            (ENNReal.rpow_add_le_mul_rpow_add_rpow _ _ hs)
    _ = 2 ^ (s - 1) * (‖q 0‖ₑ ^ s + B ^ s) * ENNReal.ofReal δ := by
        rw [setLIntegral_const, hvol]
    _ ≤ 2 ^ (s - 1) * (‖q 0‖ₑ ^ s + ENNReal.ofReal δ ^ (s - 1) * ∫⁻ t in Ioo 0 δ, b t ^ s) *
          ENNReal.ofReal δ := by gcongr
    _ = 2 ^ (s - 1) * (ENNReal.ofReal δ * ‖q 0‖ₑ ^ s +
          ENNReal.ofReal δ ^ s * ∫⁻ t in Ioo 0 δ, b t ^ s) := by
        have hδs : ENNReal.ofReal δ ^ (s - 1) * ENNReal.ofReal δ = ENNReal.ofReal δ ^ s := by
          conv_rhs => rw [show s = (s - 1) + 1 by ring]
          rw [ENNReal.rpow_add _ _ (ENNReal.ofReal_pos.2 hδ).ne' ENNReal.ofReal_ne_top,
            ENNReal.rpow_one]
        rw [← hδs]
        ring

/-- On the face of a boundary chart, Lebesgue measure is at most `A^k` times the surface measure
carried back by the chart. -/
theorem DT2_face_le {k : ℕ} (Ω : TopologicalSpace.Opens (Fin (k + 1) → ℝ))
    (Ψ : OpenPartialHomeomorph (Fin (k + 1) → ℝ) (Fin (k + 1) → ℝ)) (A : ℝ≥0)
    (hsrc : Ψ.source =
      (openBox (n := k + 1) (fun _ => -1) (fun _ => 1) : Set (Fin (k + 1) → ℝ)))
    (hlip : LipPair Ψ A A)
    (hface : ⇑Ψ '' ((openBox (n := k + 1) (fun _ => -1) (fun _ => 1) :
        Set (Fin (k + 1) → ℝ)) ∩ {y | y (Fin.last k) = 0}) =
      Ψ.target ∩ frontier (Ω : Set (Fin (k + 1) → ℝ)))
    {h : (Fin (k + 1) → ℝ) → ℝ≥0∞} (hh : Measurable h) :
    ∫⁻ y in (openBox (fun _ : Fin k => (-1 : ℝ)) (fun _ => 1) : Set (Fin k → ℝ)),
        h (Ψ (Fin.insertNth (Fin.last k) 0 y)) ≤
      (A : ℝ≥0∞) ^ k * ∫⁻ x in Ψ.target, h x ∂surfaceMeasure Ω := by
  classical
  set D : Set (Fin k → ℝ) :=
    (openBox (fun _ : Fin k => (-1 : ℝ)) (fun _ => 1) : Set (Fin k → ℝ)) with hD
  have hDm : MeasurableSet D := (openBox _ _).isOpen.measurableSet
  set ι : (Fin k → ℝ) → (Fin (k + 1) → ℝ) := fun y => Fin.insertNth (Fin.last k) 0 y with hι
  have hιc : Continuous ι := Continuous.finInsertNth (Fin.last k) continuous_const continuous_id
  have hιD : ∀ y ∈ D, ι y ∈ Ψ.source := fun y hy => by
    rw [hsrc]; exact (insertLast_mem_openCube 0 y).2 ⟨⟨by norm_num, by norm_num⟩, hy⟩
  set g : (Fin k → ℝ) → (Fin (k + 1) → ℝ) := fun y => Ψ (ι y) with hg
  have hgc : ContinuousOn g D := Ψ.continuousOn.comp hιc.continuousOn hιD
  set g' : (Fin k → ℝ) → (Fin (k + 1) → ℝ) := D.piecewise g fun _ => 0 with hg'
  have hg'm : Measurable g' := hgc.measurable_piecewise continuousOn_const hDm
  have hgg' : ∀ y ∈ D, g' y = g y := fun y hy => by simp [hg', hy]
  -- the inverse of the face map, in Euclidean coordinates
  set β : EuclideanSpace ℝ (Fin (k + 1)) → EuclideanSpace ℝ (Fin k) :=
    fun z => WithLp.toLp 2 (Fin.removeNth (Fin.last k) (Ψ.symm (WithLp.ofLp z))) with hβ
  have hβlip : LipschitzOnWith A β (WithLp.toLp 2 '' Ψ.target) := by
    refine LipschitzOnWith.of_dist_le_mul fun z hz z' hz' => ?_
    obtain ⟨x, hx, rfl⟩ := hz
    obtain ⟨x', hx', rfl⟩ := hz'
    rw [dist_eq_norm, dist_eq_norm, hβ]
    simp only [← WithLp.toLp_sub, ← PLaplace.len_eq_euclideanNorm]
    calc len (Fin.removeNth (Fin.last k) (Ψ.symm x) - Fin.removeNth (Fin.last k) (Ψ.symm x'))
        = len (Fin.removeNth (Fin.last k) (Ψ.symm x - Ψ.symm x')) := rfl
      _ ≤ len (Ψ.symm x - Ψ.symm x') := DT2_len_removeNth_le _
      _ ≤ A * len (x - x') := hlip.2 x hx x' hx'
  -- the measure comparison
  have hle : (volume.restrict D).map g' ≤
      ((A : ℝ≥0∞) ^ k) • (surfaceMeasure Ω).restrict Ψ.target := by
    rw [Measure.le_iff]
    intro E hE
    have hEt : MeasurableSet (E ∩ Ψ.target) := hE.inter Ψ.open_target.measurableSet
    rw [Measure.map_apply hg'm hE, Measure.restrict_apply (hg'm hE), smul_apply,
      Measure.restrict_apply hE, smul_eq_mul, surfaceMeasure, Measure.restrict_apply hEt,
      Measure.map_apply (PiLp.continuous_ofLp 2 _).measurable
        (hEt.inter isClosed_frontier.measurableSet)]
    simp only [Nat.add_sub_cancel]
    set P : Set (EuclideanSpace ℝ (Fin (k + 1))) :=
      WithLp.ofLp ⁻¹' (E ∩ Ψ.target ∩ frontier (Ω : Set (Fin (k + 1) → ℝ))) with hP
    have hsub : WithLp.toLp 2 '' (g' ⁻¹' E ∩ D) ⊆ β '' P := by
      rintro _ ⟨y, ⟨hyE, hy⟩, rfl⟩
      have hyE' : g y ∈ E := by rw [← hgg' y hy]; exact hyE
      have hyF : g y ∈ Ψ.target ∩ frontier (Ω : Set (Fin (k + 1) → ℝ)) := by
        rw [← hface]
        refine ⟨ι y, ⟨hsrc ▸ hιD y hy, ?_⟩, rfl⟩
        change (Fin.insertNth (Fin.last k) (0 : ℝ) y : Fin (k + 1) → ℝ) (Fin.last k) = 0
        rw [Fin.insertNth_apply_same]
      refine ⟨WithLp.toLp 2 (g y), ⟨⟨hyE', hyF.1⟩, hyF.2⟩, ?_⟩
      change WithLp.toLp 2 (Fin.removeNth (Fin.last k) (Ψ.symm (Ψ (ι y)))) = WithLp.toLp 2 y
      rw [Ψ.left_inv (hιD y hy)]
      simp only [hι, Fin.removeNth_insertNth]
    have hPt : P ⊆ WithLp.toLp 2 '' Ψ.target := fun z hz =>
      ⟨WithLp.ofLp z, hz.1.2, WithLp.toLp_ofLp 2 z⟩
    have hvol : (μHE[k] : Measure (EuclideanSpace ℝ (Fin k))) (WithLp.toLp 2 '' (g' ⁻¹' E ∩ D))
        = volume (g' ⁻¹' E ∩ D) := by
      rw [EuclideanSpace.euclideanHausdorffMeasure_eq_volume]
      change volume ((MeasurableEquiv.toLp 2 (Fin k → ℝ)) '' (g' ⁻¹' E ∩ D)) = _
      rw [MeasurableEquiv.image_eq_preimage_symm]
      exact (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp
        (Fin k)).measure_preimage_equiv _
    calc volume (g' ⁻¹' E ∩ D)
        = (μHE[k] : Measure (EuclideanSpace ℝ (Fin k))) (WithLp.toLp 2 '' (g' ⁻¹' E ∩ D)) :=
          hvol.symm
      _ ≤ (μHE[k] : Measure (EuclideanSpace ℝ (Fin k))) (β '' P) := measure_mono hsub
      _ ≤ (A : ℝ≥0∞) ^ k * (μHE[k] : Measure (EuclideanSpace ℝ (Fin (k + 1)))) P :=
          hausdorffMeasure_image_le_mul (hβlip.mono hPt) k
  calc ∫⁻ y in D, h (Ψ (Fin.insertNth (Fin.last k) 0 y))
      = ∫⁻ y in D, h (g' y) := setLIntegral_congr_fun hDm fun y hy => by rw [hgg' y hy]
    _ = ∫⁻ x, h x ∂((volume.restrict D).map g') := (lintegral_map hh hg'm).symm
    _ ≤ ∫⁻ x, h x ∂(((A : ℝ≥0∞) ^ k) • (surfaceMeasure Ω).restrict Ψ.target) :=
        lintegral_mono' hle le_rfl
    _ = (A : ℝ≥0∞) ^ k * ∫⁻ x in Ψ.target, h x ∂surfaceMeasure Ω := by
        rw [lintegral_smul_measure, smul_eq_mul]

/-- The chart estimate: on the image of the layer box `(-1, 1)^k × (0, δ)` under a boundary chart,
the `Lˢ` mass of a smooth compactly supported `φ` is at most `C (δ ∫ |φ|ˢ dσ + δˢ ∫ |Dφ|ˢ)`. -/
theorem DT2_chart {k : ℕ} (Ω : TopologicalSpace.Opens (Fin (k + 1) → ℝ)) {s : ℝ} (hs : 1 ≤ s)
    (A : ℝ≥0) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧
      ∀ Ψ : OpenPartialHomeomorph (Fin (k + 1) → ℝ) (Fin (k + 1) → ℝ),
      Ψ.source = (openBox (n := k + 1) (fun _ => -1) (fun _ => 1) : Set (Fin (k + 1) → ℝ)) →
      LipPair Ψ A A →
      ⇑Ψ '' ((openBox (n := k + 1) (fun _ => -1) (fun _ => 1) : Set (Fin (k + 1) → ℝ)) ∩
          {y | y (Fin.last k) = 0}) = Ψ.target ∩ frontier (Ω : Set (Fin (k + 1) → ℝ)) →
      ∀ φ : (Fin (k + 1) → ℝ) → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
      ∫⁻ x in ⇑Ψ '' (DT2_box k δ : Set (Fin (k + 1) → ℝ)), ‖φ x‖ₑ ^ s ≤
        C * (ENNReal.ofReal δ * (∫⁻ x in Ψ.target, ‖φ x‖ₑ ^ s ∂surfaceMeasure Ω) +
          ENNReal.ofReal δ ^ s *
            ∫⁻ x in ⇑Ψ '' (DT2_box k δ : Set (Fin (k + 1) → ℝ)), ‖fderiv ℝ φ x‖ₑ ^ s) := by
  classical
  have hs0 : 0 < s := by linarith
  set L : ℝ≥0 := A * ((k + 1 : ℕ) : ℝ≥0) with hL
  set Kn : ℝ≥0∞ := (L : ℝ≥0∞) ^ (k + 1) with hKn
  have hKn : Kn ≠ ⊤ := ENNReal.pow_ne_top ENNReal.coe_ne_top
  have h2 : (2 : ℝ≥0∞) ^ (s - 1) ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (by linarith) ENNReal.ofNat_ne_top
  have hLs : ((L * 1 : ℝ≥0) : ℝ≥0∞) ^ s ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg hs0.le ENNReal.coe_ne_top
  refine ⟨Kn * 2 ^ (s - 1) * ((A : ℝ≥0∞) ^ k + ((L * 1 : ℝ≥0) : ℝ≥0∞) ^ s * Kn),
    ENNReal.mul_ne_top (ENNReal.mul_ne_top hKn h2) (ENNReal.add_ne_top.2
      ⟨ENNReal.pow_ne_top ENNReal.coe_ne_top, ENNReal.mul_ne_top hLs hKn⟩), ?_⟩
  intro Ψ hsrc hlip hface φ hφ hφc δ hδ0 hδ1
  set cube : Set (Fin (k + 1) → ℝ) :=
    (openBox (n := k + 1) (fun _ => -1) (fun _ => 1) : Set (Fin (k + 1) → ℝ)) with hcube
  set face : Set (Fin k → ℝ) :=
    (openBox (fun _ : Fin k => (-1 : ℝ)) (fun _ => 1) : Set (Fin k → ℝ)) with hfaceD
  set H : Set (Fin (k + 1) → ℝ) := (DT2_box k δ : Set (Fin (k + 1) → ℝ)) with hH
  have hHm : MeasurableSet H := (DT2_box k δ).isOpen.measurableSet
  have hcm : MeasurableSet cube := (openBox _ _).isOpen.measurableSet
  have hfm : MeasurableSet face := (openBox _ _).isOpen.measurableSet
  have hHc : H ⊆ cube := fun x hx => (DT2_box_sub hδ1 hx).1
  have hHsrc : H ⊆ Ψ.source := hsrc ▸ hHc
  have hΨlip : LipschitzOnWith L Ψ Ψ.source := DT2_lip_of_len hlip.1
  have hΨslip : LipschitzOnWith L Ψ.symm Ψ.target := DT2_lip_of_len hlip.2
  set Ψ' : (Fin (k + 1) → ℝ) → (Fin (k + 1) → ℝ) := cube.piecewise Ψ fun _ => 0 with hΨ'd
  have hΨ'm : Measurable Ψ' :=
    (hsrc ▸ Ψ.continuousOn).measurable_piecewise continuousOn_const hcm
  have hΨ' : ∀ x ∈ cube, Ψ' x = Ψ x := fun x hx => by simp [hΨ'd, hx]
  have hφm : Measurable φ := hφ.continuous.measurable
  have hDφ : Continuous (fderiv ℝ φ) := hφ.continuous_fderiv (by simp)
  have hφ1 : ContDiff ℝ 1 φ := hφ.of_le (by simp)
  obtain ⟨Cφ, hCφ⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hφc hφ (by simp)
  have hins : ∀ (t : ℝ) (y : Fin k → ℝ), t ∈ Ioo (-1 : ℝ) 1 → y ∈ face →
      (Fin.insertNth (Fin.last k) t y : Fin (k + 1) → ℝ) ∈ cube :=
    fun t y ht hy => (insertLast_mem_openCube t y).2 ⟨ht, hy⟩
  -- step 1: pull back to the box
  have h1 : ∫⁻ x in ⇑Ψ '' H, ‖φ x‖ₑ ^ s ≤ Kn * ∫⁻ y in H, ‖φ (Ψ' y)‖ₑ ^ s := by
    refine (DT2_lintegral_image_le hHm (hΨlip.mono hHsrc) (f := fun x => ‖φ x‖ₑ ^ s)
      (hφm.eNorm.pow_const s)).trans (le_of_eq ?_)
    congr 1
    exact setLIntegral_congr_fun hHm fun y hy => by rw [hΨ' y (hHc hy)]
  -- step 2: the line estimate on every normal line, integrated over the face
  have hline : ∀ y ∈ face, ∫⁻ t in Ioo 0 δ, ‖φ (Ψ' (Fin.insertNth (Fin.last k) t y))‖ₑ ^ s ≤
      2 ^ (s - 1) * (ENNReal.ofReal δ * ‖φ (Ψ' (Fin.insertNth (Fin.last k) 0 y))‖ₑ ^ s +
        ENNReal.ofReal δ ^ s * (((L * 1 : ℝ≥0) : ℝ≥0∞) ^ s *
          ∫⁻ t in Ioo 0 δ, ‖fderiv ℝ φ (Ψ' (Fin.insertNth (Fin.last k) t y))‖ₑ ^ s)) := by
    intro y hy
    have hcurve : LipschitzOnWith (L * 1) (fun t => Ψ (Fin.insertNth (Fin.last k) t y))
        (Ioo (-1 : ℝ) 1) :=
      hΨlip.comp (DT2_lip_ins y).lipschitzOnWith fun t ht => hsrc ▸ hins t y ht hy
    have hIco : Ico (0 : ℝ) δ ⊆ Ioo (-1) 1 := fun t ht =>
      ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hq : LipschitzOnWith (Cφ * (L * 1)) (fun t => φ (Ψ (Fin.insertNth (Fin.last k) t y)))
        (Ico 0 δ) :=
      hCφ.comp_lipschitzOnWith (hcurve.mono hIco)
    have hbm : Measurable fun t : ℝ =>
        ((L * 1 : ℝ≥0) : ℝ≥0∞) * ‖fderiv ℝ φ (Ψ' (Fin.insertNth (Fin.last k) t y))‖ₑ :=
      ((hDφ.measurable.comp (hΨ'm.comp (DT2_lip_ins y).continuous.measurable)).eNorm).const_mul _
    have hd : ∀ τ ∈ Ioo 0 δ,
        ‖deriv (fun t => φ (Ψ (Fin.insertNth (Fin.last k) t y))) τ‖ₑ ≤
          ((L * 1 : ℝ≥0) : ℝ≥0∞) * ‖fderiv ℝ φ (Ψ' (Fin.insertNth (Fin.last k) τ y))‖ₑ := by
      intro τ hτ
      have hτ' : τ ∈ Ioo (-1 : ℝ) 1 := hIco (Ioo_subset_Ico_self hτ)
      have hd := DT2_deriv_le hφ1 isOpen_Ioo hcurve hτ'
      rw [hΨ' _ (hins τ y hτ' hy), ← ofReal_norm, ← ofReal_norm,
        ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal hd
    have hl := DT2_line hs hδ0 hq hbm hd
    have e1 : ∫⁻ t in Ioo 0 δ, ‖φ (Ψ' (Fin.insertNth (Fin.last k) t y))‖ₑ ^ s =
        ∫⁻ t in Ioo 0 δ, ‖φ (Ψ (Fin.insertNth (Fin.last k) t y))‖ₑ ^ s :=
      setLIntegral_congr_fun measurableSet_Ioo fun t ht => by
        rw [hΨ' _ (hins t y (hIco (Ioo_subset_Ico_self ht)) hy)]
    have e2 : ‖φ (Ψ' (Fin.insertNth (Fin.last k) 0 y))‖ₑ =
        ‖φ (Ψ (Fin.insertNth (Fin.last k) 0 y))‖ₑ := by
      rw [hΨ' _ (hins 0 y ⟨by norm_num, by norm_num⟩ hy)]
    have e3 : ∫⁻ t in Ioo 0 δ, (((L * 1 : ℝ≥0) : ℝ≥0∞) *
        ‖fderiv ℝ φ (Ψ' (Fin.insertNth (Fin.last k) t y))‖ₑ) ^ s =
        ((L * 1 : ℝ≥0) : ℝ≥0∞) ^ s *
          ∫⁻ t in Ioo 0 δ, ‖fderiv ℝ φ (Ψ' (Fin.insertNth (Fin.last k) t y))‖ₑ ^ s := by
      simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hs0.le]
      exact lintegral_const_mul' _ _ hLs
    rw [e1, e2]
    rw [e3] at hl
    exact hl
  have hHint : Measurable fun x => ‖φ (Ψ' x)‖ₑ ^ s := (hφm.comp hΨ'm).eNorm.pow_const s
  have hGint : Measurable fun x => ‖fderiv ℝ φ (Ψ' x)‖ₑ ^ s :=
    (hDφ.measurable.comp hΨ'm).eNorm.pow_const s
  have hι0 : Measurable fun y : Fin k → ℝ => ‖φ (Ψ' (Fin.insertNth (Fin.last k) 0 y))‖ₑ ^ s :=
    hHint.comp (Continuous.finInsertNth (Fin.last k) continuous_const continuous_id).measurable
  have h2' : ∫⁻ y in H, ‖φ (Ψ' y)‖ₑ ^ s ≤
      2 ^ (s - 1) * (ENNReal.ofReal δ *
          (∫⁻ y in face, ‖φ (Ψ' (Fin.insertNth (Fin.last k) 0 y))‖ₑ ^ s) +
        ENNReal.ofReal δ ^ s * (((L * 1 : ℝ≥0) : ℝ≥0∞) ^ s *
          ∫⁻ x in H, ‖fderiv ℝ φ (Ψ' x)‖ₑ ^ s)) := by
    rw [hH, ← lintegral_openBox_insertLast hHint, ← lintegral_openBox_insertLast hGint]
    refine (setLIntegral_mono' hfm hline).trans (le_of_eq ?_)
    rw [lintegral_const_mul' _ _ h2, lintegral_add_left (hι0.const_mul _),
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hs0.le ENNReal.ofReal_ne_top),
      lintegral_const_mul' _ _ hLs]
  -- step 3: the face against the surface measure
  have h3 : ∫⁻ y in face, ‖φ (Ψ' (Fin.insertNth (Fin.last k) 0 y))‖ₑ ^ s ≤
      (A : ℝ≥0∞) ^ k * ∫⁻ x in Ψ.target, ‖φ x‖ₑ ^ s ∂surfaceMeasure Ω := by
    refine le_trans (le_of_eq ?_) (DT2_face_le Ω Ψ A hsrc hlip hface (hφm.eNorm.pow_const s))
    exact setLIntegral_congr_fun hfm fun y hy => by
      rw [hΨ' _ (hins 0 y ⟨by norm_num, by norm_num⟩ hy)]
  -- step 4: push the gradient back to the image
  have h4 : ∫⁻ x in H, ‖fderiv ℝ φ (Ψ' x)‖ₑ ^ s ≤
      Kn * ∫⁻ x in ⇑Ψ '' H, ‖fderiv ℝ φ x‖ₑ ^ s := by
    have hIm : MeasurableSet (⇑Ψ '' H) :=
      (Ψ.isOpen_image_of_subset_source (DT2_box k δ).isOpen hHsrc).measurableSet
    have hIt : ⇑Ψ '' H ⊆ Ψ.target := fun _ ⟨x, hx, hxe⟩ => hxe ▸ Ψ.map_source (hHsrc hx)
    have hback : ⇑Ψ.symm '' (⇑Ψ '' H) = H :=
      Ψ.toPartialEquiv.symm_image_image_of_subset_source hHsrc
    have := DT2_lintegral_image_le hIm (hΨslip.mono hIt) hGint
    rw [hback] at this
    refine this.trans (le_of_eq ?_)
    congr 1
    refine setLIntegral_congr_fun hIm fun x hx => ?_
    obtain ⟨y, hy, rfl⟩ := hx
    rw [Ψ.left_inv (hHsrc hy), hΨ' y (hHc hy)]
  -- assemble
  set S0 := ∫⁻ x in Ψ.target, ‖φ x‖ₑ ^ s ∂surfaceMeasure Ω
  set G0 := ∫⁻ x in ⇑Ψ '' H, ‖fderiv ℝ φ x‖ₑ ^ s
  calc ∫⁻ x in ⇑Ψ '' H, ‖φ x‖ₑ ^ s
      ≤ Kn * (2 ^ (s - 1) * (ENNReal.ofReal δ * ((A : ℝ≥0∞) ^ k * S0) +
          ENNReal.ofReal δ ^ s * (((L * 1 : ℝ≥0) : ℝ≥0∞) ^ s * (Kn * G0)))) := by
        refine h1.trans ?_
        gcongr
        exact h2'.trans (by gcongr)
    _ ≤ Kn * (2 ^ (s - 1) * (ENNReal.ofReal δ *
          (((A : ℝ≥0∞) ^ k + ((L * 1 : ℝ≥0) : ℝ≥0∞) ^ s * Kn) * S0) +
          ENNReal.ofReal δ ^ s *
            (((A : ℝ≥0∞) ^ k + ((L * 1 : ℝ≥0) : ℝ≥0∞) ^ s * Kn) * G0))) := by
        rw [← mul_assoc (((L * 1 : ℝ≥0) : ℝ≥0∞) ^ s) Kn G0]
        gcongr
        · exact le_self_add
        · exact le_add_self
    _ = Kn * 2 ^ (s - 1) * ((A : ℝ≥0∞) ^ k + ((L * 1 : ℝ≥0) : ℝ≥0∞) ^ s * Kn) *
          (ENNReal.ofReal δ * S0 + ENNReal.ofReal δ ^ s * G0) := by ring

/-- The part of `Ω` within distance `r` of its complement. -/
@[expose] def DT2_layer {n : ℕ} (Ω : TopologicalSpace.Opens (Fin n → ℝ)) (r : ℝ) :
    Set (Fin n → ℝ) :=
  {x | x ∈ (Ω : Set (Fin n → ℝ)) ∧ infDist x (Ω : Set (Fin n → ℝ))ᶜ < r}

theorem DT2_layer_isOpen {n : ℕ} (Ω : TopologicalSpace.Opens (Fin n → ℝ)) (r : ℝ) :
    IsOpen (DT2_layer Ω r) :=
  Ω.isOpen.inter (isOpen_lt (continuous_infDist_pt _) continuous_const)

theorem DT2_layer_mono {n : ℕ} (Ω : TopologicalSpace.Opens (Fin n → ℝ)) {r r' : ℝ}
    (h : r ≤ r') : DT2_layer Ω r ⊆ DT2_layer Ω r' :=
  fun _ hx => ⟨hx.1, hx.2.trans_le h⟩

theorem DT2_layer_sub {n : ℕ} (Ω : TopologicalSpace.Opens (Fin n → ℝ)) (r : ℝ) :
    DT2_layer Ω r ⊆ (Ω : Set (Fin n → ℝ)) :=
  fun _ hx => hx.1

/-- A nearest point of the complement of `Ω` lies on the frontier. -/
theorem DT2_exists_frontier {n : ℕ} (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hne : ((Ω : Set (Fin n → ℝ))ᶜ).Nonempty) {x : Fin n → ℝ} (hx : x ∈ (Ω : Set (Fin n → ℝ))) :
    ∃ w ∈ frontier (Ω : Set (Fin n → ℝ)), dist x w = infDist x (Ω : Set (Fin n → ℝ))ᶜ := by
  obtain ⟨z, hz, hd⟩ := Ω.isOpen.isClosed_compl.exists_infDist_eq_dist hne x
  refine ⟨z, ?_, hd.symm⟩
  rw [Ω.isOpen.frontier_eq]
  refine ⟨?_, hz⟩
  have hxz : x ≠ z := fun h => hz (h ▸ hx)
  have hd0 : 0 < dist x z := dist_pos.2 hxz
  rw [Metric.mem_closure_iff]
  intro ε hε
  set t : ℝ := ε / (ε + dist x z) with ht
  have ht0 : 0 < t := by positivity
  have ht1 : t < 1 := by rw [ht, div_lt_one (by positivity)]; linarith
  refine ⟨z + t • (x - z), ?_, ?_⟩
  · by_contra hb
    have h1 := infDist_le_dist_of_mem (x := x)
      (show z + t • (x - z) ∈ (Ω : Set (Fin n → ℝ))ᶜ from hb)
    have h2 : dist x (z + t • (x - z)) = (1 - t) * dist x z := by
      rw [dist_eq_norm, dist_eq_norm, show x - (z + t • (x - z)) = (1 - t) • (x - z) by
        simp only [sub_smul, one_smul]; abel, norm_smul, Real.norm_of_nonneg (by linarith)]
    rw [h2, hd] at h1
    nlinarith [mul_pos ht0 hd0]
  · rw [dist_eq_norm, show z - (z + t • (x - z)) = -(t • (x - z)) by abel, norm_neg, norm_smul,
      Real.norm_of_nonneg ht0.le, ← dist_eq_norm]
    calc t * dist x z = ε * (dist x z / (ε + dist x z)) := by rw [ht]; ring
      _ < ε * 1 := by
          gcongr
          rw [div_lt_one (by positivity)]
          linarith
      _ = ε := mul_one ε

/-- The chart image of the layer box lies in a layer of `Ω`. -/
theorem DT2_image_box_sub {k : ℕ} (Ω : TopologicalSpace.Opens (Fin (k + 1) → ℝ))
    (Ψ : OpenPartialHomeomorph (Fin (k + 1) → ℝ) (Fin (k + 1) → ℝ)) (A : ℝ≥0)
    (hsrc : Ψ.source =
      (openBox (n := k + 1) (fun _ => -1) (fun _ => 1) : Set (Fin (k + 1) → ℝ)))
    (hlip : LipPair Ψ A A)
    (hup : ⇑Ψ '' ((openBox (n := k + 1) (fun _ => -1) (fun _ => 1) :
        Set (Fin (k + 1) → ℝ)) ∩ {y | 0 < y (Fin.last k)}) = Ψ.target ∩ Ω)
    (hface : ⇑Ψ '' ((openBox (n := k + 1) (fun _ => -1) (fun _ => 1) :
        Set (Fin (k + 1) → ℝ)) ∩ {y | y (Fin.last k) = 0}) =
      Ψ.target ∩ frontier (Ω : Set (Fin (k + 1) → ℝ)))
    {δ : ℝ} (hδ : δ ≤ 1) :
    ⇑Ψ '' (DT2_box k δ : Set (Fin (k + 1) → ℝ)) ⊆ DT2_layer Ω (((A : ℝ) + 1) * δ) := by
  rintro _ ⟨p, hp, rfl⟩
  obtain ⟨hpc, hp0, hpδ⟩ := DT2_box_sub hδ hp
  set q : Fin (k + 1) → ℝ := Fin.insertNth (Fin.last k) 0 (Fin.removeNth (Fin.last k) p) with hq
  have hpc' := hpc
  rw [← Fin.insertNth_self_removeNth (Fin.last k) p] at hpc'
  have hqc : q ∈ (openBox (n := k + 1) (fun _ => -1) (fun _ => 1) : Set (Fin (k + 1) → ℝ)) :=
    (insertLast_mem_openCube _ _).2 ⟨⟨by norm_num, by norm_num⟩, ((insertLast_mem_openCube _
        _).1 hpc').2⟩
  have hq0 : q (Fin.last k) = 0 := by rw [hq, Fin.insertNth_apply_same]
  have hΨp : Ψ p ∈ (Ω : Set (Fin (k + 1) → ℝ)) := by
    have h : Ψ p ∈ ⇑Ψ '' ((openBox (n := k + 1) (fun _ => -1) (fun _ => 1) :
        Set (Fin (k + 1) → ℝ)) ∩ {y | 0 < y (Fin.last k)}) := ⟨p, ⟨hpc, hp0⟩, rfl⟩
    rw [hup] at h
    exact h.2
  have hΨq : Ψ q ∉ (Ω : Set (Fin (k + 1) → ℝ)) := by
    have h : Ψ q ∈ ⇑Ψ '' ((openBox (n := k + 1) (fun _ => -1) (fun _ => 1) :
        Set (Fin (k + 1) → ℝ)) ∩ {y | y (Fin.last k) = 0}) := ⟨q, ⟨hqc, hq0⟩, rfl⟩
    rw [hface, Ω.isOpen.frontier_eq] at h
    exact h.2.2
  refine ⟨hΨp, ?_⟩
  have hlen : len (p - q) = p (Fin.last k) := by
    have := DT2_len_ins_sub (p (Fin.last k)) 0 (Fin.removeNth (Fin.last k) p)
    rw [Fin.insertNth_self_removeNth, sub_zero, abs_of_pos hp0] at this
    exact this
  have hA := mul_nonneg (NNReal.coe_nonneg A) (sub_nonneg.2 hpδ.le)
  calc infDist (Ψ p) (Ω : Set (Fin (k + 1) → ℝ))ᶜ ≤ dist (Ψ p) (Ψ q) :=
        infDist_le_dist_of_mem hΨq
    _ = ‖Ψ p - Ψ q‖ := dist_eq_norm _ _
    _ ≤ len (Ψ p - Ψ q) := norm_le_len _
    _ ≤ A * len (p - q) := hlip.1 p (hsrc ▸ hpc) q (hsrc ▸ hqc)
    _ = A * p (Fin.last k) := by rw [hlen]
    _ < ((A : ℝ) + 1) * δ := by nlinarith

/-- Boundary-layer estimate for smooth functions: on the `ε`-layer of `Ω` the `Lˢ` mass of `φ` is
at most `C (ε ∫ |φ|ˢ dσ + εˢ ∫ |Dφ|ˢ)`, the gradient integral over the `κ ε`-layer. -/
theorem DT2_layer_bound {k : ℕ} (Ω : TopologicalSpace.Opens (Fin (k + 1) → ℝ))
    (hb : Bornology.IsBounded (Ω : Set (Fin (k + 1) → ℝ)))
    (hΩ : IsLipschitzDomain (Ω : Set (Fin (k + 1) → ℝ)))
    (hne : ((Ω : Set (Fin (k + 1) → ℝ))ᶜ).Nonempty) {s : ℝ} (hs : 1 ≤ s) :
    ∃ ε0 : ℝ, 0 < ε0 ∧ ∃ κ : ℝ, 1 ≤ κ ∧ ∃ C : ℝ≥0∞, C ≠ ⊤ ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ ε0 → ∀ φ : (Fin (k + 1) → ℝ) → ℝ, ContDiff ℝ ∞ φ →
        HasCompactSupport φ →
        ∫⁻ x in DT2_layer Ω ε, ‖φ x‖ₑ ^ s ≤
          C * (ENNReal.ofReal ε * (∫⁻ x, ‖φ x‖ₑ ^ s ∂surfaceMeasure Ω) +
            ENNReal.ofReal ε ^ s * ∫⁻ x in DT2_layer Ω (κ * ε), ‖fderiv ℝ φ x‖ₑ ^ s) := by
  have hs0 : 0 < s := by linarith
  obtain ⟨m, Ψ, A, hcov, hΨ⟩ := exists_boundary_charts Ω hb hΩ
  obtain ⟨C1, hC1, hchart⟩ := DT2_chart Ω hs A
  have hcpt : IsCompact (frontier (Ω : Set (Fin (k + 1) → ℝ))) :=
    Metric.isCompact_of_isClosed_isBounded isClosed_frontier
      (hb.closure.subset frontier_subset_closure)
  obtain ⟨δ0, hδ0, hleb⟩ :=
    lebesgue_number_lemma_of_metric hcpt (fun j => (Ψ j).open_target) hcov
  have hA0 : (0 : ℝ) ≤ A := NNReal.coe_nonneg A
  set c : ℝ := (A : ℝ) * ((k : ℝ) + 1) + 1 with hc
  have hc1 : 1 ≤ c := le_add_of_nonneg_left (by positivity)
  have hc0 : 0 < c := by linarith
  refine ⟨min (δ0 / 2) (1 / c), lt_min (by positivity) (by positivity), ((A : ℝ) + 1) * c,
    one_le_mul_of_one_le_of_one_le (by linarith) hc1,
    (m : ℝ≥0∞) * C1 * (ENNReal.ofReal c + ENNReal.ofReal c ^ s), ?_, ?_⟩
  · exact ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.natCast_ne_top m) hC1)
      (ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top,
        ENNReal.rpow_ne_top_of_nonneg hs0.le ENNReal.ofReal_ne_top⟩)
  intro ε hε hεle φ hφ hφc
  set δ : ℝ := c * ε with hδ
  have hδ0' : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 := by
    have h1 : ε ≤ 1 / c := hεle.trans (min_le_right _ _)
    calc δ = c * ε := rfl
      _ ≤ c * (1 / c) := by gcongr
      _ = 1 := by field_simp
  have hεδ0 : ε < δ0 := by
    have := hεle.trans (min_le_left _ _)
    linarith
  -- the layer is covered by the chart images of the layer box
  have hcover : DT2_layer Ω ε ⊆ ⋃ j, ⇑(Ψ j) '' (DT2_box k δ : Set (Fin (k + 1) → ℝ)) := by
    intro x hx
    obtain ⟨w, hw, hdw⟩ := DT2_exists_frontier Ω hne hx.1
    have hxw : dist x w < ε := by rw [hdw]; exact hx.2
    obtain ⟨j, hj⟩ := hleb w hw
    obtain ⟨hsrc, hlip, hup, hface, -⟩ := hΨ j
    have hxU : x ∈ (Ψ j).target := hj (by rw [mem_ball]; linarith)
    have hxu : x ∈ ⇑(Ψ j) '' ((openBox (n := k + 1) (fun _ => -1) (fun _ => 1) :
        Set (Fin (k + 1) → ℝ)) ∩ {y | 0 < y (Fin.last k)}) := by
      rw [hup]; exact ⟨hxU, hx.1⟩
    have hwf : w ∈ ⇑(Ψ j) '' ((openBox (n := k + 1) (fun _ => -1) (fun _ => 1) :
        Set (Fin (k + 1) → ℝ)) ∩ {y | y (Fin.last k) = 0}) := by
      rw [hface]; exact ⟨hj (mem_ball_self hδ0), hw⟩
    obtain ⟨p, ⟨hpc, hp0⟩, rfl⟩ := hxu
    obtain ⟨q, ⟨hqc, hq0⟩, rfl⟩ := hwf
    refine mem_iUnion.2 ⟨j, p, ?_, rfl⟩
    have hps : p ∈ (Ψ j).source := hsrc ▸ hpc
    have hqs : q ∈ (Ψ j).source := hsrc ▸ hqc
    have hq0' : q (Fin.last k) = 0 := hq0
    have hpq : p (Fin.last k) ≤ (A : ℝ) * ((k : ℝ) + 1) * dist (Ψ j p) (Ψ j q) := by
      calc p (Fin.last k) = (p - q) (Fin.last k) := by
            rw [Pi.sub_apply, hq0', sub_zero]
        _ ≤ ‖p - q‖ := (le_abs_self _).trans (by
            rw [← Real.norm_eq_abs]; exact norm_le_pi_norm (p - q) _)
        _ ≤ len (p - q) := norm_le_len _
        _ = len ((Ψ j).symm (Ψ j p) - (Ψ j).symm (Ψ j q)) := by
            rw [(Ψ j).left_inv hps, (Ψ j).left_inv hqs]
        _ ≤ A * len (Ψ j p - Ψ j q) :=
            hlip.2 _ ((Ψ j).map_source hps) _ ((Ψ j).map_source hqs)
        _ ≤ A * (((k + 1 : ℕ) : ℝ) * ‖Ψ j p - Ψ j q‖) := by gcongr; exact len_le _
        _ = (A : ℝ) * ((k : ℝ) + 1) * dist (Ψ j p) (Ψ j q) := by
            rw [dist_eq_norm]; push_cast; ring
    have hlt : p (Fin.last k) < δ := by
      have hAk : 0 ≤ (A : ℝ) * ((k : ℝ) + 1) := by positivity
      calc p (Fin.last k) ≤ (A : ℝ) * ((k : ℝ) + 1) * dist (Ψ j p) (Ψ j q) := hpq
        _ ≤ (A : ℝ) * ((k : ℝ) + 1) * ε := by gcongr
        _ < δ := by rw [hδ, hc]; nlinarith
    have hpc' := hpc
    rw [← Fin.insertNth_self_removeNth (Fin.last k) p] at hpc' ⊢
    obtain ⟨-, hy⟩ := (insertLast_mem_openCube _ _).1 hpc'
    exact (insertLast_mem_openBox _ _ _ _ _ _).2 ⟨⟨hp0, hlt⟩, hy⟩
  have himg : ∀ j, ⇑(Ψ j) '' (DT2_box k δ : Set (Fin (k + 1) → ℝ)) ⊆
      DT2_layer Ω (((A : ℝ) + 1) * c * ε) := fun j => by
    obtain ⟨hsrc, hlip, hup, hface, -⟩ := hΨ j
    have := DT2_image_box_sub Ω (Ψ j) A hsrc hlip hup hface hδ1
    rwa [hδ, ← mul_assoc] at this
  set Sg := ∫⁻ x, ‖φ x‖ₑ ^ s ∂surfaceMeasure Ω with hSg
  set Gg := ∫⁻ x in DT2_layer Ω (((A : ℝ) + 1) * c * ε), ‖fderiv ℝ φ x‖ₑ ^ s with hGg
  have hδe : ENNReal.ofReal δ = ENNReal.ofReal c * ENNReal.ofReal ε :=
    ENNReal.ofReal_mul hc0.le
  have hδs : ENNReal.ofReal δ ^ s = ENNReal.ofReal c ^ s * ENNReal.ofReal ε ^ s := by
    rw [hδe, ENNReal.mul_rpow_of_nonneg _ _ hs0.le]
  calc ∫⁻ x in DT2_layer Ω ε, ‖φ x‖ₑ ^ s
      ≤ ∫⁻ x in ⋃ j, ⇑(Ψ j) '' (DT2_box k δ : Set (Fin (k + 1) → ℝ)), ‖φ x‖ₑ ^ s :=
        lintegral_mono_set hcover
    _ ≤ ∑' j, ∫⁻ x in ⇑(Ψ j) '' (DT2_box k δ : Set (Fin (k + 1) → ℝ)), ‖φ x‖ₑ ^ s :=
        lintegral_iUnion_le _ _
    _ = ∑ j, ∫⁻ x in ⇑(Ψ j) '' (DT2_box k δ : Set (Fin (k + 1) → ℝ)), ‖φ x‖ₑ ^ s :=
        tsum_fintype _
    _ ≤ ∑ _j : Fin m, C1 * (ENNReal.ofReal δ * Sg + ENNReal.ofReal δ ^ s * Gg) := by
        refine Finset.sum_le_sum fun j _ => ?_
        obtain ⟨hsrc, hlip, hup, hface, -⟩ := hΨ j
        refine (hchart (Ψ j) hsrc hlip hface φ hφ hφc δ hδ0' hδ1).trans ?_
        gcongr
        · exact setLIntegral_le_lintegral _ _
        · exact lintegral_mono_set (himg j)
    _ = (m : ℝ≥0∞) * C1 * (ENNReal.ofReal c * (ENNReal.ofReal ε * Sg) +
          ENNReal.ofReal c ^ s * (ENNReal.ofReal ε ^ s * Gg)) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hδs, hδe]
        ring
    _ ≤ (m : ℝ≥0∞) * C1 * ((ENNReal.ofReal c + ENNReal.ofReal c ^ s) *
          (ENNReal.ofReal ε * Sg) +
          (ENNReal.ofReal c + ENNReal.ofReal c ^ s) * (ENNReal.ofReal ε ^ s * Gg)) := by
        gcongr
        · exact le_self_add
        · exact le_add_self
    _ = (m : ℝ≥0∞) * C1 * (ENNReal.ofReal c + ENNReal.ofReal c ^ s) *
          (ENNReal.ofReal ε * Sg + ENNReal.ofReal ε ^ s * Gg) := by ring

/-- A smooth cutoff vanishing within `ε` of `F`, equal to `1` beyond `4 ε`, with gradient at most
`1 / ε`: a mollified clamped distance function. -/
theorem DT2_cutoff {n : ℕ} (F : Set (Fin n → ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ η : (Fin n → ℝ) → ℝ, ContDiff ℝ ∞ η ∧ (∀ x, 0 ≤ η x ∧ η x ≤ 1) ∧
      (∀ x, infDist x F < ε → η x = 0) ∧ (∀ x, 4 * ε < infDist x F → η x = 1) ∧
      ∀ x, ‖fderiv ℝ η x‖ ≤ 1 / ε := by
  set g : (Fin n → ℝ) → ℝ := fun x => max 0 (min 1 ((infDist x F - 2 * ε) / ε)) with hg
  have hlin : LipschitzWith (1 / ε).toNNReal fun x => (infDist x F - 2 * ε) / ε := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    have h1 := (lipschitz_infDist_pt F).dist_le_mul x y
    rw [Real.dist_eq, NNReal.coe_one, one_mul] at h1
    rw [Real.dist_eq, Real.coe_toNNReal _ (by positivity), div_sub_div_same,
      sub_sub_sub_cancel_right, abs_div, abs_of_pos hε]
    calc |infDist x F - infDist y F| / ε ≤ dist x y / ε := by gcongr
      _ = 1 / ε * dist x y := by ring
  have hgL : LipschitzWith (1 / ε).toNNReal g := (hlin.const_min 1).const_max 0
  have hgc : Continuous g := hgL.continuous
  have hg01 : ∀ x, 0 ≤ g x ∧ g x ≤ 1 := fun x =>
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hg0 : ∀ x, infDist x F ≤ 2 * ε → g x = 0 := fun x hx => by
    simp only [hg]
    refine max_eq_left ((min_le_right _ _).trans ?_)
    rw [div_le_iff₀ hε, zero_mul]
    linarith
  have hg1 : ∀ x, 3 * ε ≤ infDist x F → g x = 1 := fun x hx => by
    simp only [hg]
    have : 1 ≤ (infDist x F - 2 * ε) / ε := by rw [le_div_iff₀ hε]; linarith
    rw [min_eq_left this, max_eq_right zero_le_one]
  let ρ : ContDiffBump (0 : Fin n → ℝ) := ⟨ε / 4, ε / 2, by positivity, by linarith⟩
  have hρr : ρ.rOut = ε / 2 := rfl
  set η := ρ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g with hη
  have hint : ∀ x, Integrable (fun t => ρ.normed volume t * g (x - t)) := fun x =>
    (ρ.continuous_normed.mul (hgc.comp (continuous_const.sub continuous_id))
      ).integrable_of_hasCompactSupport
        (ρ.hasCompactSupport_normed.mul_right (f' := fun t => g (x - t)))
  have hηeq : ∀ x, η x = ∫ t, ρ.normed volume t * g (x - t) := fun x => by
    rw [hη, convolution_def]
    simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul]
  have hηL : LipschitzWith (1 / ε).toNNReal η := by
    refine LipschitzWith.of_dist_le_mul fun x x' => ?_
    rw [dist_eq_norm, hηeq x, hηeq x', ← integral_sub (hint x) (hint x'),
      Real.coe_toNNReal _ (by positivity)]
    refine (norm_integral_le_of_norm_le
      ((ρ.integrable_normed (μ := volume)).mul_const (1 / ε * dist x x'))
      (Eventually.of_forall fun t => ?_)).trans (le_of_eq ?_)
    · rw [← mul_sub, norm_mul, Real.norm_of_nonneg (ρ.nonneg_normed t)]
      refine mul_le_mul_of_nonneg_left ?_ (ρ.nonneg_normed t)
      have := hgL.dist_le_mul (x - t) (x' - t)
      rw [dist_sub_right, Real.coe_toNNReal _ (by positivity), dist_eq_norm] at this
      exact this
    · rw [integral_mul_const, ρ.integral_normed, one_mul]
  refine ⟨η, ρ.hasCompactSupport_normed.contDiff_convolution_left
      (L := ContinuousLinearMap.lsmul ℝ ℝ) ρ.contDiff_normed hgc.locallyIntegrable,
    fun x => ⟨?_, ?_⟩, fun x hx => ?_, fun x hx => ?_, fun x => ?_⟩
  · rw [hηeq]
    exact integral_nonneg fun t => mul_nonneg (ρ.nonneg_normed t) (hg01 _).1
  · rw [hηeq]
    calc ∫ t, ρ.normed volume t * g (x - t) ≤ ∫ t, ρ.normed volume t :=
          integral_mono (hint x) ρ.integrable_normed fun t =>
            mul_le_of_le_one_right (ρ.nonneg_normed t) (hg01 _).2
      _ = 1 := ρ.integral_normed
  · have h0 : ∀ y ∈ ball x ρ.rOut, g y = g x := by
      intro y hy
      rw [hρr, mem_ball] at hy
      have := infDist_le_infDist_add_dist (x := y) (y := x) (s := F)
      rw [hg0 y (by linarith), hg0 x (by linarith)]
    rw [hη, ρ.normed_convolution_eq_right h0, hg0 x (by linarith)]
  · have h1 : ∀ y ∈ ball x ρ.rOut, g y = g x := by
      intro y hy
      rw [hρr, mem_ball, dist_comm] at hy
      have := infDist_le_infDist_add_dist (x := x) (y := y) (s := F)
      rw [hg1 y (by linarith), hg1 x (by linarith)]
    rw [hη, ρ.normed_convolution_eq_right h1, hg1 x (by linarith)]
  · have := norm_fderiv_le_of_lipschitz ℝ hηL (x₀ := x)
    rwa [Real.coe_toNNReal _ (by positivity)] at this

/-- The `s`-th power of the Sobolev norm is the sum of the `s`-th power integrals. -/
theorem DT2_norm_rpow {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)} {s : ℝ} [Fact (1 ≤ s)]
    (v : SobolevSpace Ω s) :
    ENNReal.ofReal ‖v‖ ^ s = (∫⁻ x in (Ω : Set (Fin n → ℝ)), ‖v.value x‖ₑ ^ s) +
      ∫⁻ x in (Ω : Set (Fin n → ℝ)), ‖v.grad x‖ₑ ^ s := by
  have hs0 : 0 < s := by linarith [(Fact.out : 1 ≤ s)]
  have hp : (ENNReal.ofReal s).toReal = s := ENNReal.toReal_ofReal hs0.le
  rw [lintegral_enorm_rpow_eq hs0, lintegral_enorm_rpow_eq hs0]
  have hn : ‖v‖ = (‖v.value‖ ^ s + ‖v.grad‖ ^ s) ^ (1 / s) := by
    have := WithLp.prod_norm_eq_add (by rw [hp]; exact hs0)
      (v : WithLp (ENNReal.ofReal s)
        (Lp ℝ (ENNReal.ofReal s) (volume.restrict (Ω : Set (Fin n → ℝ))) ×
          Lp (EuclideanSpace ℝ (Fin n)) (ENNReal.ofReal s)
            (volume.restrict (Ω : Set (Fin n → ℝ)))))
    rw [hp] at this
    exact this
  rw [hn, ENNReal.ofReal_rpow_of_nonneg (by positivity) hs0.le, ← Real.rpow_mul (by positivity),
    one_div_mul_cancel hs0.ne', Real.rpow_one, ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hs0.le,
    ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hs0.le]

theorem DT2_value_sub {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)} {s : ℝ} [Fact (1 ≤ s)]
    (v w : SobolevSpace Ω s) : (v - w).value = v.value - w.value := rfl

theorem DT2_grad_sub {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)} {s : ℝ} [Fact (1 ≤ s)]
    (v w : SobolevSpace Ω s) : (v - w).grad = v.grad - w.grad := rfl

/-- An integral over `Ω` of a function dominated a.e. by the indicator of a layer. -/
theorem DT2_lintegral_le_layer {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
    {L : Set (Fin n → ℝ)} (hL : MeasurableSet L) (hLΩ : L ⊆ (Ω : Set (Fin n → ℝ)))
    {f g : (Fin n → ℝ) → ℝ≥0∞}
    (h : ∀ᵐ x ∂volume.restrict (Ω : Set (Fin n → ℝ)), f x ≤ L.indicator g x) :
    ∫⁻ x in (Ω : Set (Fin n → ℝ)), f x ≤ ∫⁻ x in L, g x := by
  calc ∫⁻ x in (Ω : Set (Fin n → ℝ)), f x
      ≤ ∫⁻ x in (Ω : Set (Fin n → ℝ)), L.indicator g x := lintegral_mono_ae h
    _ = ∫⁻ x in L ∩ (Ω : Set (Fin n → ℝ)), g x := by
        rw [lintegral_indicator hL, Measure.restrict_restrict hL]
    _ = ∫⁻ x in L, g x := by rw [inter_eq_left.2 hLΩ]

/-- The pointwise bounds for `φ - η φ` and its gradient: both vanish beyond the `4ε`-layer, and in
the `5ε`-layer they are bounded by `|φ|` and `(k + 1)(|Dφ| + |φ| / ε)`. -/
theorem DT2_pt {k : ℕ} (Ω : TopologicalSpace.Opens (Fin (k + 1) → ℝ)) {s : ℝ} (hs : 1 ≤ s)
    {ε : ℝ} (hε : 0 < ε) {η φ : (Fin (k + 1) → ℝ) → ℝ} (hη : ContDiff ℝ ∞ η)
    (hφ : ContDiff ℝ ∞ φ) (hη01 : ∀ x, 0 ≤ η x ∧ η x ≤ 1)
    (hη1 : ∀ x, 4 * ε < infDist x (Ω : Set (Fin (k + 1) → ℝ))ᶜ → η x = 1)
    (hDη : ∀ x, ‖fderiv ℝ η x‖ ≤ 1 / ε) {x : Fin (k + 1) → ℝ}
    (hx : x ∈ (Ω : Set (Fin (k + 1) → ℝ))) :
    ‖φ x - η x * φ x‖ₑ ^ s ≤ (DT2_layer Ω (5 * ε)).indicator (fun y => ‖φ y‖ₑ ^ s) x ∧
    ‖(WithLp.toLp 2 (fun j => fderiv ℝ φ x (Pi.single j 1) -
        fderiv ℝ (fun y => η y * φ y) x (Pi.single j 1)) : EuclideanSpace ℝ (Fin (k + 1)))‖ₑ ^ s
      ≤ (DT2_layer Ω (5 * ε)).indicator (fun y => 2 ^ (s - 1) *
          (ENNReal.ofReal ((k + 1 : ℕ) : ℝ) ^ s * ‖fderiv ℝ φ y‖ₑ ^ s +
            ENNReal.ofReal ((k + 1 : ℕ) : ℝ) ^ s * ENNReal.ofReal (1 / ε) ^ s *
              ‖φ y‖ₑ ^ s)) x := by
  have hs0 : 0 < s := by linarith
  by_cases hxL : x ∈ DT2_layer Ω (5 * ε)
  · rw [indicator_of_mem hxL, indicator_of_mem hxL]
    have h01 := hη01 x
    constructor
    · refine ENNReal.rpow_le_rpow ?_ hs0.le
      rw [← ofReal_norm, ← ofReal_norm]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [show φ x - η x * φ x = (1 - η x) * φ x by ring, norm_mul]
      calc ‖1 - η x‖ * ‖φ x‖ ≤ 1 * ‖φ x‖ := by
            gcongr
            rw [Real.norm_eq_abs, abs_le]
            constructor <;> linarith
        _ = ‖φ x‖ := one_mul _
    · have hd : fderiv ℝ (fun y => η y * φ y) x = η x • fderiv ℝ φ x + φ x • fderiv ℝ η x :=
        fderiv_mul (hη.differentiable (by simp) x) (hφ.differentiable (by simp) x)
      set D : (Fin (k + 1) → ℝ) →L[ℝ] ℝ :=
        fderiv ℝ φ x - fderiv ℝ (fun y => η y * φ y) x with hD
      have hcomp : (fun j => fderiv ℝ φ x (Pi.single j 1) -
          fderiv ℝ (fun y => η y * φ y) x (Pi.single j 1)) = fun j => D (Pi.single j 1) := by
        ext j
        simp [hD]
      have hDn : ‖D‖ ≤ ‖fderiv ℝ φ x‖ + 1 / ε * ‖φ x‖ := by
        rw [hD, hd, show fderiv ℝ φ x - (η x • fderiv ℝ φ x + φ x • fderiv ℝ η x) =
          (1 - η x) • fderiv ℝ φ x - φ x • fderiv ℝ η x by
            ext v
            simp only [sub_apply, add_apply, smul_apply, smul_eq_mul]
            ring]
        calc ‖(1 - η x) • fderiv ℝ φ x - φ x • fderiv ℝ η x‖
            ≤ ‖(1 - η x) • fderiv ℝ φ x‖ + ‖φ x • fderiv ℝ η x‖ := norm_sub_le _ _
          _ = ‖1 - η x‖ * ‖fderiv ℝ φ x‖ + ‖φ x‖ * ‖fderiv ℝ η x‖ := by
              rw [norm_smul, norm_smul]
          _ ≤ 1 * ‖fderiv ℝ φ x‖ + ‖φ x‖ * (1 / ε) := by
              gcongr
              · rw [Real.norm_eq_abs, abs_le]
                constructor <;> linarith
              · exact hDη x
          _ = ‖fderiv ℝ φ x‖ + 1 / ε * ‖φ x‖ := by ring
      have hreal : ‖(WithLp.toLp 2 (fun j => D (Pi.single j 1)) :
          EuclideanSpace ℝ (Fin (k + 1)))‖ ≤
          ((k + 1 : ℕ) : ℝ) * ‖fderiv ℝ φ x‖ + ((k + 1 : ℕ) : ℝ) * (1 / ε) * ‖φ x‖ := by
        calc _ ≤ ((k + 1 : ℕ) : ℝ) * ‖D‖ := DT2_grad_le D
          _ ≤ ((k + 1 : ℕ) : ℝ) * (‖fderiv ℝ φ x‖ + 1 / ε * ‖φ x‖) := by gcongr
          _ = _ := by ring
      have henn : ‖(WithLp.toLp 2 (fun j => D (Pi.single j 1)) :
          EuclideanSpace ℝ (Fin (k + 1)))‖ₑ ≤
          ENNReal.ofReal ((k + 1 : ℕ) : ℝ) * ‖fderiv ℝ φ x‖ₑ +
            ENNReal.ofReal ((k + 1 : ℕ) : ℝ) * ENNReal.ofReal (1 / ε) * ‖φ x‖ₑ := by
        rw [← ofReal_norm, ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        exact ENNReal.ofReal_le_ofReal hreal
      rw [hcomp]
      refine (ENNReal.rpow_le_rpow henn hs0.le).trans ?_
      refine (ENNReal.rpow_add_le_mul_rpow_add_rpow _ _ hs).trans (le_of_eq ?_)
      rw [ENNReal.mul_rpow_of_nonneg _ _ hs0.le, ENNReal.mul_rpow_of_nonneg _ _ hs0.le,
        ENNReal.mul_rpow_of_nonneg _ _ hs0.le]
  · rw [indicator_of_notMem hxL, indicator_of_notMem hxL]
    have hfar : 4 * ε < infDist x (Ω : Set (Fin (k + 1) → ℝ))ᶜ := by
      have : ¬ infDist x (Ω : Set (Fin (k + 1) → ℝ))ᶜ < 5 * ε := fun h => hxL ⟨hx, h⟩
      linarith
    have hev : (fun y => η y * φ y) =ᶠ[𝓝 x] φ := by
      filter_upwards [(isOpen_lt continuous_const (continuous_infDist_pt _)).mem_nhds hfar]
        with y hy
      rw [hη1 y hy, one_mul]
    have hfd : fderiv ℝ (fun y => η y * φ y) x = fderiv ℝ φ x := hev.fderiv_eq
    have hz : (fun j => fderiv ℝ φ x (Pi.single j 1) -
        fderiv ℝ (fun y => η y * φ y) x (Pi.single j 1)) = 0 := by
      ext j
      simp [hfd]
    rw [hη1 x hfar, one_mul, sub_self, hz, WithLp.toLp_zero, eNorm_zero, eNorm_zero,
      ENNReal.zero_rpow_of_pos hs0]
    exact ⟨le_rfl, le_rfl⟩

/-- `W^{1,s}_0(Ω) ⊆ ker T`: a smooth function compactly supported in `Ω` vanishes on the frontier,
so its trace is zero, and the kernel is closed. -/
theorem DT2_le_ker {n : ℕ} (hn : 2 ≤ n) (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (hΩ : IsLipschitzDomain (Ω : Set (Fin n → ℝ))) (s : ℝ) [Fact (1 ≤ s)]
    (T : SobolevSpace Ω s →L[ℝ] Lp ℝ (ENNReal.ofReal s) (surfaceMeasure Ω))
    (hT : IsTraceOperator hn Ω hb hΩ s T) :
    zeroTraceSubspace Ω s ≤ LinearMap.ker T.toLinearMap := by
  refine Submodule.topologicalClosure_minimal _ ?_ T.isClosed_ker
  rw [Submodule.span_le]
  rintro w ⟨φ, hφ, -, hs, hval, -⟩
  rw [SetLike.mem_coe, LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
  refine Lp.eq_zero_iff_ae_eq_zero.2 ((hT w φ hφ.continuous.continuousOn hval).trans ?_)
  rw [surfaceMeasure, EventuallyEq, ae_restrict_iff' isClosed_frontier.measurableSet]
  refine Eventually.of_forall fun x hx => ?_
  have hxΩ : x ∉ (Ω : Set (Fin n → ℝ)) := by
    rw [Ω.isOpen.frontier_eq] at hx
    exact hx.2
  exact image_eq_zero_of_notMem_tsupport fun h => hxΩ (hs h)

/-- The trace mass of an approximant `v` of `u ∈ ker T` is at most `(‖T‖ ‖v - u‖)ˢ`. -/
theorem DT2_trace_bound {n : ℕ} (hn : 2 ≤ n) (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (hΩ : IsLipschitzDomain (Ω : Set (Fin n → ℝ))) (s : ℝ) [Fact (1 ≤ s)]
    (T : SobolevSpace Ω s →L[ℝ] Lp ℝ (ENNReal.ofReal s) (surfaceMeasure Ω))
    (hT : IsTraceOperator hn Ω hb hΩ s T) {u v : SobolevSpace Ω s} (hu : T u = 0)
    {φ : (Fin n → ℝ) → ℝ} (hφ : Continuous φ)
    (hv : v.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] φ) :
    ∫⁻ x, ‖φ x‖ₑ ^ s ∂surfaceMeasure Ω ≤ ENNReal.ofReal (‖T‖ * ‖v - u‖) ^ s := by
  have hs0 : 0 < s := by linarith [(Fact.out : 1 ≤ s)]
  have hTφ := hT v φ hφ.continuousOn hv
  have hae : (fun x => ‖T v x‖ₑ ^ s) =ᵐ[surfaceMeasure Ω] fun x => ‖φ x‖ₑ ^ s :=
    hTφ.mono fun x hx => by dsimp only; rw [hx]
  rw [← lintegral_congr_ae hae, lintegral_enorm_rpow_eq hs0]
  refine ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal ?_) hs0.le
  have hTd : T v = T (v - u) := by rw [T.map_sub, hu, sub_zero]
  rw [hTd]
  exact T.le_opNorm _

/-- The gradient mass of an approximant `φ` of `u` on `S ⊆ Ω`, through the gradient of `u` and the
distance `‖v - u‖` of the class `v` of `φ`. -/
theorem DT2_grad_bound {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)} {s : ℝ} [Fact (1 ≤ s)]
    {S : Set (Fin n → ℝ)} (hS : S ⊆ (Ω : Set (Fin n → ℝ))) (u v : SobolevSpace Ω s)
    {φ : (Fin n → ℝ) → ℝ}
    (hvg : (fun x => WithLp.ofLp (v.grad x)) =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
      fun x i => fderiv ℝ φ x (Pi.single i 1)) :
    ∫⁻ x in S, ‖fderiv ℝ φ x‖ₑ ^ s ≤ ENNReal.ofReal (n : ℝ) ^ s * 2 ^ (s - 1) *
      ((∫⁻ x in S, ‖u.grad x‖ₑ ^ s) + ENNReal.ofReal ‖v - u‖ ^ s) := by
  have hs : 1 ≤ s := Fact.out
  have hs0 : 0 < s := by linarith
  have h2t : (2 : ℝ≥0∞) ^ (s - 1) ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (by linarith) ENNReal.ofNat_ne_top
  have hMs : ENNReal.ofReal (n : ℝ) ^ s ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg hs0.le ENNReal.ofReal_ne_top
  have hpt : ∀ᵐ x ∂volume.restrict S, ‖fderiv ℝ φ x‖ₑ ^ s ≤
      ENNReal.ofReal (n : ℝ) ^ s * 2 ^ (s - 1) * (‖u.grad x‖ₑ ^ s + ‖(v - u).grad x‖ₑ ^ s) := by
    refine ae_restrict_of_ae_restrict_of_subset hS ?_
    filter_upwards [hvg, Lp.coeFn_sub v.grad u.grad] with x h1 h2
    have hG : (WithLp.toLp 2 (fun l => fderiv ℝ φ x (Pi.single l 1)) :
        EuclideanSpace ℝ (Fin n)) = u.grad x + (v - u).grad x := by
      rw [DT2_grad_sub, h2, Pi.sub_apply, ← h1, WithLp.toLp_ofLp]
      abel
    have hop : ‖fderiv ℝ φ x‖ ≤ (n : ℝ) * (‖u.grad x‖ + ‖(v - u).grad x‖) := by
      refine (DT2_opNorm_le _).trans ?_
      rw [hG]
      gcongr
      exact norm_add_le _ _
    have henn : ‖fderiv ℝ φ x‖ₑ ≤
        ENNReal.ofReal (n : ℝ) * (‖u.grad x‖ₑ + ‖(v - u).grad x‖ₑ) := by
      rw [← ofReal_norm, ← ofReal_norm, ← ofReal_norm,
        ← ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _),
        ← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal hop
    calc ‖fderiv ℝ φ x‖ₑ ^ s
        ≤ (ENNReal.ofReal (n : ℝ) * (‖u.grad x‖ₑ + ‖(v - u).grad x‖ₑ)) ^ s :=
          ENNReal.rpow_le_rpow henn hs0.le
      _ = ENNReal.ofReal (n : ℝ) ^ s * (‖u.grad x‖ₑ + ‖(v - u).grad x‖ₑ) ^ s :=
          ENNReal.mul_rpow_of_nonneg _ _ hs0.le
      _ ≤ ENNReal.ofReal (n : ℝ) ^ s *
            (2 ^ (s - 1) * (‖u.grad x‖ₑ ^ s + ‖(v - u).grad x‖ₑ ^ s)) := by
          gcongr
          exact ENNReal.rpow_add_le_mul_rpow_add_rpow _ _ hs
      _ = ENNReal.ofReal (n : ℝ) ^ s * 2 ^ (s - 1) *
            (‖u.grad x‖ₑ ^ s + ‖(v - u).grad x‖ₑ ^ s) := by ring
  calc ∫⁻ x in S, ‖fderiv ℝ φ x‖ₑ ^ s
      ≤ ∫⁻ x in S, ENNReal.ofReal (n : ℝ) ^ s * 2 ^ (s - 1) *
          (‖u.grad x‖ₑ ^ s + ‖(v - u).grad x‖ₑ ^ s) := lintegral_mono_ae hpt
    _ = ENNReal.ofReal (n : ℝ) ^ s * 2 ^ (s - 1) *
          ((∫⁻ x in S, ‖u.grad x‖ₑ ^ s) + ∫⁻ x in S, ‖(v - u).grad x‖ₑ ^ s) := by
        rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top hMs h2t), lintegral_add_left
          ((Lp.stronglyMeasurable u.grad).measurable.eNorm.pow_const s)]
    _ ≤ ENNReal.ofReal (n : ℝ) ^ s * 2 ^ (s - 1) *
          ((∫⁻ x in S, ‖u.grad x‖ₑ ^ s) + ENNReal.ofReal ‖v - u‖ ^ s) := by
        gcongr
        rw [DT2_norm_rpow]
        exact (lintegral_mono_set hS).trans le_add_self

/-- The mass of an integrable function on the layers `DT2_layer Ω (r j)`, `r j ↓ 0`, tends
to `0`. -/
theorem DT2_layer_tendsto {n : ℕ} (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (hne : ((Ω : Set (Fin n → ℝ))ᶜ).Nonempty) {f : (Fin n → ℝ) → ℝ≥0∞}
    (hf : ∫⁻ x in (Ω : Set (Fin n → ℝ)), f x ≠ ⊤) {r : ℕ → ℝ} (hr : Antitone r)
    (hr0 : Tendsto r atTop (𝓝 0)) :
    Tendsto (fun j => ∫⁻ x in DT2_layer Ω (r j), f x) atTop (𝓝 0) := by
  have hSm : ∀ j, MeasurableSet (DT2_layer Ω (r j)) := fun j =>
    (DT2_layer_isOpen Ω _).measurableSet
  have hanti : Antitone fun j => DT2_layer Ω (r j) := fun i j hij => DT2_layer_mono Ω (hr hij)
  have hΩfin : volume (Ω : Set (Fin n → ℝ)) ≠ ⊤ := hb.measure_lt_top.ne
  have hempty : (⋂ j, DT2_layer Ω (r j)) = ∅ := by
    refine eq_empty_iff_forall_notMem.2 fun x hx => ?_
    rw [mem_iInter] at hx
    have hx0 : x ∈ (Ω : Set (Fin n → ℝ)) := (hx 0).1
    have hd : 0 < infDist x (Ω : Set (Fin n → ℝ))ᶜ :=
      (Ω.isOpen.isClosed_compl.notMem_iff_infDist_pos hne).1 fun h => h hx0
    obtain ⟨j, hj⟩ := (hr0.eventually (gt_mem_nhds hd)).exists
    exact absurd (hx j).2 (not_lt.2 hj.le)
  have hμ : Tendsto ((volume.restrict (Ω : Set (Fin n → ℝ))) ∘ fun j => DT2_layer Ω (r j))
      atTop (𝓝 0) := by
    have h := tendsto_measure_iInter_atTop (μ := volume.restrict (Ω : Set (Fin n → ℝ)))
      (fun j => (hSm j).nullMeasurableSet) hanti ⟨0, by
        rw [Measure.restrict_apply (hSm 0)]
        exact ne_top_of_le_ne_top hΩfin (measure_mono inter_subset_right)⟩
    rwa [hempty, measure_empty] at h
  refine (tendsto_setLIntegral_zero hf hμ).congr fun j => ?_
  rw [Measure.restrict_restrict (hSm j), inter_eq_left.2 (DT2_layer_sub Ω _)]

/-- The distance from `v` to the class of the cut-off function `η φ`, in terms of integrals of `φ`
over the `5 ε`-layer. -/
theorem DT2_cut_integrals {k : ℕ} (Ω : TopologicalSpace.Opens (Fin (k + 1) → ℝ)) {s : ℝ}
    [Fact (1 ≤ s)] {ε : ℝ} (hε : 0 < ε) {η φ : (Fin (k + 1) → ℝ) → ℝ} (hη : ContDiff ℝ ∞ η)
    (hφ : ContDiff ℝ ∞ φ) (hη01 : ∀ x, 0 ≤ η x ∧ η x ≤ 1)
    (hη1 : ∀ x, 4 * ε < infDist x (Ω : Set (Fin (k + 1) → ℝ))ᶜ → η x = 1)
    (hDη : ∀ x, ‖fderiv ℝ η x‖ ≤ 1 / ε) (v w : SobolevSpace Ω s)
    (hv : v.value =ᵐ[volume.restrict (Ω : Set (Fin (k + 1) → ℝ))] φ)
    (hvg : (fun x => WithLp.ofLp (v.grad x)) =ᵐ[volume.restrict (Ω : Set (Fin (k + 1) → ℝ))]
      fun x i => fderiv ℝ φ x (Pi.single i 1))
    (hw : w.value =ᵐ[volume.restrict (Ω : Set (Fin (k + 1) → ℝ))] fun x => η x * φ x)
    (hwg : (fun x => WithLp.ofLp (w.grad x)) =ᵐ[volume.restrict (Ω : Set (Fin (k + 1) → ℝ))]
      fun x i => fderiv ℝ (fun y => η y * φ y) x (Pi.single i 1)) :
    ENNReal.ofReal ‖v - w‖ ^ s ≤ (∫⁻ x in DT2_layer Ω (5 * ε), ‖φ x‖ₑ ^ s) +
      2 ^ (s - 1) * (ENNReal.ofReal ((k + 1 : ℕ) : ℝ) ^ s *
          (∫⁻ x in DT2_layer Ω (5 * ε), ‖fderiv ℝ φ x‖ₑ ^ s) +
        ENNReal.ofReal ((k + 1 : ℕ) : ℝ) ^ s * ENNReal.ofReal (1 / ε) ^ s *
          ∫⁻ x in DT2_layer Ω (5 * ε), ‖φ x‖ₑ ^ s) := by
  have hs : 1 ≤ s := Fact.out
  have hs0 : 0 < s := by linarith
  have h2t : (2 : ℝ≥0∞) ^ (s - 1) ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (by linarith) ENNReal.ofNat_ne_top
  have hMs : ENNReal.ofReal ((k + 1 : ℕ) : ℝ) ^ s ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg hs0.le ENNReal.ofReal_ne_top
  have hes : ENNReal.ofReal (1 / ε) ^ s ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg hs0.le ENNReal.ofReal_ne_top
  have hLm : MeasurableSet (DT2_layer Ω (5 * ε)) := (DT2_layer_isOpen Ω _).measurableSet
  have hLΩ := DT2_layer_sub Ω (5 * ε)
  have hval : ∫⁻ x in (Ω : Set (Fin (k + 1) → ℝ)), ‖(v - w).value x‖ₑ ^ s ≤
      ∫⁻ x in DT2_layer Ω (5 * ε), ‖φ x‖ₑ ^ s := by
    refine DT2_lintegral_le_layer hLm hLΩ ?_
    filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet,
      Lp.coeFn_sub v.value w.value, hv, hw] with x hx h1 h2 h3
    rw [DT2_value_sub, h1, Pi.sub_apply, h2, h3]
    exact (DT2_pt Ω hs hε hη hφ hη01 hη1 hDη hx).1
  have hgrad : ∫⁻ x in (Ω : Set (Fin (k + 1) → ℝ)), ‖(v - w).grad x‖ₑ ^ s ≤
      ∫⁻ x in DT2_layer Ω (5 * ε), 2 ^ (s - 1) *
        (ENNReal.ofReal ((k + 1 : ℕ) : ℝ) ^ s * ‖fderiv ℝ φ x‖ₑ ^ s +
          ENNReal.ofReal ((k + 1 : ℕ) : ℝ) ^ s * ENNReal.ofReal (1 / ε) ^ s * ‖φ x‖ₑ ^ s) := by
    refine DT2_lintegral_le_layer hLm hLΩ ?_
    filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet,
      Lp.coeFn_sub v.grad w.grad, hvg, hwg] with x hx h1 h2 h3
    have hG : (v - w).grad x = WithLp.toLp 2 (fun j => fderiv ℝ φ x (Pi.single j 1) -
        fderiv ℝ (fun y => η y * φ y) x (Pi.single j 1)) := by
      rw [DT2_grad_sub, h1, Pi.sub_apply, ← WithLp.toLp_ofLp 2 (v.grad x - w.grad x),
        WithLp.ofLp_sub, h2, h3]
      rfl
    rw [hG]
    exact (DT2_pt Ω hs hε hη hφ hη01 hη1 hDη hx).2
  have hm1 : Measurable fun x => ‖fderiv ℝ φ x‖ₑ ^ s :=
    (hφ.continuous_fderiv (by simp)).measurable.eNorm.pow_const s
  rw [DT2_norm_rpow]
  refine add_le_add hval (hgrad.trans (le_of_eq ?_))
  rw [lintegral_const_mul' _ _ h2t, lintegral_add_left (hm1.const_mul _),
    lintegral_const_mul' _ _ hMs, lintegral_const_mul' _ _ (ENNReal.mul_ne_top hMs hes)]

/-- One cutoff scale: for `5 ε ≤ ε0`, `ε ≤ 1`, every smooth compactly supported `φ` with class `v`
is within `P ∫ |φ|ˢ dσ + Q ∫ |Dφ|ˢ` (on the `5 κ ε`-layer) of `W^{1,s}_0(Ω)`, with `Q`
independent of `ε`. -/
theorem DT2_cut_bound {k : ℕ} (Ω : TopologicalSpace.Opens (Fin (k + 1) → ℝ)) {s : ℝ}
    [Fact (1 ≤ s)] {ε0 κ : ℝ} (hκ : 1 ≤ κ) {C : ℝ≥0∞} (hC : C ≠ ⊤)
    (hLB : ∀ ε : ℝ, 0 < ε → ε ≤ ε0 → ∀ φ : (Fin (k + 1) → ℝ) → ℝ, ContDiff ℝ ∞ φ →
        HasCompactSupport φ →
        ∫⁻ x in DT2_layer Ω ε, ‖φ x‖ₑ ^ s ≤
          C * (ENNReal.ofReal ε * (∫⁻ x, ‖φ x‖ₑ ^ s ∂surfaceMeasure Ω) +
            ENNReal.ofReal ε ^ s * ∫⁻ x in DT2_layer Ω (κ * ε), ‖fderiv ℝ φ x‖ₑ ^ s)) :
    ∃ Q : ℝ≥0∞, Q ≠ ⊤ ∧ ∀ ε : ℝ, 0 < ε → 5 * ε ≤ ε0 → ε ≤ 1 → ∃ P : ℝ≥0∞, P ≠ ⊤ ∧
      ∀ φ : (Fin (k + 1) → ℝ) → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      ∀ v : SobolevSpace Ω s, v.value =ᵐ[volume.restrict (Ω : Set (Fin (k + 1) → ℝ))] φ →
      (fun x => WithLp.ofLp (v.grad x)) =ᵐ[volume.restrict (Ω : Set (Fin (k + 1) → ℝ))]
        (fun x i => fderiv ℝ φ x (Pi.single i 1)) →
      ∃ w ∈ zeroTraceSubspace Ω s, ENNReal.ofReal ‖v - w‖ ^ s ≤
        P * (∫⁻ x, ‖φ x‖ₑ ^ s ∂surfaceMeasure Ω) +
          Q * ∫⁻ x in DT2_layer Ω (κ * (5 * ε)), ‖fderiv ℝ φ x‖ₑ ^ s := by
  have hs : 1 ≤ s := Fact.out
  have hs0 : 0 < s := by linarith
  have h2t : (2 : ℝ≥0∞) ^ (s - 1) ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (by linarith) ENNReal.ofNat_ne_top
  have hMs : ENNReal.ofReal ((k + 1 : ℕ) : ℝ) ^ s ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg hs0.le ENNReal.ofReal_ne_top
  have h5s : ENNReal.ofReal 5 ^ s ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg hs0.le ENNReal.ofReal_ne_top
  refine ⟨C * ENNReal.ofReal 5 ^ s + 2 ^ (s - 1) * ENNReal.ofReal ((k + 1 : ℕ) : ℝ) ^ s +
      2 ^ (s - 1) * ENNReal.ofReal ((k + 1 : ℕ) : ℝ) ^ s * (C * ENNReal.ofReal 5 ^ s),
    ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top hC h5s,
      ENNReal.mul_ne_top h2t hMs⟩, ENNReal.mul_ne_top (ENNReal.mul_ne_top h2t hMs)
        (ENNReal.mul_ne_top hC h5s)⟩, fun ε hε hε5 hε1 => ?_⟩
  have hes : ENNReal.ofReal (1 / ε) ^ s ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg hs0.le ENNReal.ofReal_ne_top
  refine ⟨C * ENNReal.ofReal (5 * ε) + 2 ^ (s - 1) * (ENNReal.ofReal ((k + 1 : ℕ) : ℝ) ^ s *
      ENNReal.ofReal (1 / ε) ^ s) * (C * ENNReal.ofReal (5 * ε)),
    ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top hC ENNReal.ofReal_ne_top,
      ENNReal.mul_ne_top (ENNReal.mul_ne_top h2t (ENNReal.mul_ne_top hMs hes))
        (ENNReal.mul_ne_top hC ENNReal.ofReal_ne_top)⟩, fun φ hφ hφc v hv hvg => ?_⟩
  obtain ⟨η, hηs, hη01, hη0, hη1, hDη⟩ := DT2_cutoff (Ω : Set (Fin (k + 1) → ℝ))ᶜ hε
  have hψs : ContDiff ℝ ∞ (fun x => η x * φ x) := hηs.mul hφ
  have hψc : HasCompactSupport (fun x => η x * φ x) := hφc.mul_left
  have hψΩ : tsupport (fun x => η x * φ x) ⊆ (Ω : Set (Fin (k + 1) → ℝ)) := by
    have hcl : IsClosed {x : Fin (k + 1) → ℝ | ε ≤ infDist x (Ω : Set (Fin (k + 1) → ℝ))ᶜ} :=
      isClosed_le continuous_const (continuous_infDist_pt _)
    refine (closure_minimal (fun x hx => ?_) hcl).trans fun x hx => ?_
    · by_contra h
      exact hx (show η x * φ x = 0 by rw [hη0 x (not_le.1 h), zero_mul])
    · by_contra h
      have h0 : infDist x (Ω : Set (Fin (k + 1) → ℝ))ᶜ = 0 := infDist_zero_of_mem h
      have hx' : ε ≤ infDist x (Ω : Set (Fin (k + 1) → ℝ))ᶜ := hx
      linarith
  obtain ⟨w, hw0, hwv, hwg⟩ := exists_zeroTrace_of_smooth_compactSupport Ω s _ hψs hψc hψΩ
  refine ⟨w, hw0, ?_⟩
  have hmain := DT2_cut_integrals Ω hε hηs hφ hη01 hη1 hDη v w hv hvg hwv hwg
  have hX := hLB (5 * ε) (by positivity) hε5 φ hφ hφc
  have hD' : ∫⁻ x in DT2_layer Ω (5 * ε), ‖fderiv ℝ φ x‖ₑ ^ s ≤
      ∫⁻ x in DT2_layer Ω (κ * (5 * ε)), ‖fderiv ℝ φ x‖ₑ ^ s :=
    lintegral_mono_set (DT2_layer_mono Ω (by nlinarith))
  have hea : ENNReal.ofReal (1 / ε) ^ s * ENNReal.ofReal (5 * ε) ^ s = ENNReal.ofReal 5 ^ s := by
    rw [← ENNReal.mul_rpow_of_nonneg _ _ hs0.le, ← ENNReal.ofReal_mul (by positivity)]
    congr 2
    field_simp
  have ha5 : ENNReal.ofReal (5 * ε) ^ s ≤ ENNReal.ofReal 5 ^ s :=
    ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal (by linarith)) hs0.le
  generalize ENNReal.ofReal (5 * ε) = a at hX ha5 hea ⊢
  generalize ENNReal.ofReal (1 / ε) = e at hmain hea ⊢
  generalize ENNReal.ofReal ((k + 1 : ℕ) : ℝ) = M at hmain ⊢
  generalize (∫⁻ x in DT2_layer Ω (5 * ε), ‖φ x‖ₑ ^ s) = X at hmain hX
  generalize (∫⁻ x in DT2_layer Ω (5 * ε), ‖fderiv ℝ φ x‖ₑ ^ s) = D' at hmain hD'
  generalize (∫⁻ x in DT2_layer Ω (κ * (5 * ε)), ‖fderiv ℝ φ x‖ₑ ^ s) = D at hX hD' ⊢
  generalize (∫⁻ x, ‖φ x‖ₑ ^ s ∂surfaceMeasure Ω) = Sg at hX ⊢
  calc ENNReal.ofReal ‖v - w‖ ^ s ≤ X + 2 ^ (s - 1) * (M ^ s * D' + M ^ s * e ^ s * X) := hmain
    _ ≤ C * (a * Sg + a ^ s * D) +
          2 ^ (s - 1) * (M ^ s * D + M ^ s * e ^ s * (C * (a * Sg + a ^ s * D))) := by
        gcongr
    _ = (C * a + 2 ^ (s - 1) * (M ^ s * e ^ s) * (C * a)) * Sg +
          (C * a ^ s + 2 ^ (s - 1) * M ^ s + 2 ^ (s - 1) * M ^ s * (C * (e ^ s * a ^ s))) * D := by
        ring
    _ ≤ (C * a + 2 ^ (s - 1) * (M ^ s * e ^ s) * (C * a)) * Sg +
          (C * ENNReal.ofReal 5 ^ s + 2 ^ (s - 1) * M ^ s +
            2 ^ (s - 1) * M ^ s * (C * ENNReal.ofReal 5 ^ s)) * D := by
        rw [hea]
        gcongr

/-- `ker T ⊆ W^{1,s}_0(Ω)`: cut off the ambient smooth approximants of `u` near the boundary; the
boundary-layer estimate bounds the error by the trace of the approximant, which tends to
`T u = 0`, and by the gradient mass of `u` on a thin layer. -/
theorem DT2_mem_of_ker {n : ℕ} (hn : 2 ≤ n) (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (hΩ : IsLipschitzDomain (Ω : Set (Fin n → ℝ))) (s : ℝ) [Fact (1 ≤ s)]
    (T : SobolevSpace Ω s →L[ℝ] Lp ℝ (ENNReal.ofReal s) (surfaceMeasure Ω))
    (hT : IsTraceOperator hn Ω hb hΩ s T) (u : SobolevSpace Ω s) (hu : T u = 0) :
    u ∈ zeroTraceSubspace Ω s := by
  have hs : 1 ≤ s := Fact.out
  have hs0 : 0 < s := by linarith
  by_cases hF : (frontier (Ω : Set (Fin n → ℝ))).Nonempty
  swap
  · rw [Set.not_nonempty_iff_eq_empty] at hF
    have hcl : IsClosed (Ω : Set (Fin n → ℝ)) := by
      refine closure_subset_iff_isClosed.1 fun x hx => ?_
      by_contra h
      have hfx : x ∈ frontier (Ω : Set (Fin n → ℝ)) := ⟨hx, by rwa [Ω.isOpen.interior_eq]⟩
      rw [hF] at hfx
      exact hfx
    refine mem_zeroTraceSubspace_of_isCompact u
      (Metric.isCompact_of_isClosed_isBounded hcl hb) subset_rfl ?_
    filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx h
    exact absurd hx h
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have hne : ((Ω : Set (Fin (k + 1) → ℝ))ᶜ).Nonempty := by
    obtain ⟨x, hx⟩ := hF
    rw [Ω.isOpen.frontier_eq] at hx
    exact ⟨x, hx.2⟩
  obtain ⟨ε0, hε0, κ, hκ, C, hC, hLB⟩ := DT2_layer_bound Ω hb hΩ hne hs
  obtain ⟨φ, wE, sX, t, hφ, -, -, ht, -⟩ := exists_ambient_smooth_approx Ω hb hΩ s u
  obtain ⟨Q, hQt, hcut⟩ := DT2_cut_bound Ω hκ hC hLB
  have h2t : (2 : ℝ≥0∞) ^ (s - 1) ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (by linarith) ENNReal.ofNat_ne_top
  have hMs : ENNReal.ofReal ((k + 1 : ℕ) : ℝ) ^ s ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg hs0.le ENNReal.ofReal_ne_top
  -- the cutoff scales
  obtain ⟨εs, hεpos, hε5, hε1, hεanti, hεt⟩ : ∃ εs : ℕ → ℝ, (∀ j, 0 < εs j) ∧
      (∀ j, 5 * εs j ≤ ε0) ∧ (∀ j, εs j ≤ 1) ∧ Antitone εs ∧ Tendsto εs atTop (𝓝 0) := by
    have hε1p : 0 < min (ε0 / 5) 1 := lt_min (by positivity) one_pos
    have hle : ∀ j : ℕ, min (ε0 / 5) 1 / ((j : ℝ) + 1) ≤ min (ε0 / 5) 1 := fun j =>
      div_le_self hε1p.le (by linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)])
    refine ⟨fun j => min (ε0 / 5) 1 / ((j : ℝ) + 1), fun j => by positivity, fun j => ?_,
      fun j => (hle j).trans (min_le_right _ _), fun i j hij => ?_,
      tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)⟩
    · have := (hle j).trans (min_le_left _ _)
      linarith
    · have hij' : ((i : ℝ) + 1) ≤ (j : ℝ) + 1 := by
        have : (i : ℝ) ≤ j := by exact_mod_cast hij
        linarith
      exact div_le_div_of_nonneg_left hε1p.le (by positivity) hij'
  -- thin layers carry little gradient mass of `u`
  have hfin : ∫⁻ x in (Ω : Set (Fin (k + 1) → ℝ)), ‖u.grad x‖ₑ ^ s ≠ ⊤ := by
    rw [lintegral_enorm_rpow_eq hs0]
    exact ENNReal.rpow_ne_top_of_nonneg hs0.le ENNReal.ofReal_ne_top
  have hγt : Tendsto (fun j => ∫⁻ x in DT2_layer Ω (κ * (5 * εs j)), ‖u.grad x‖ₑ ^ s) atTop
      (𝓝 0) := by
    refine DT2_layer_tendsto Ω hb hne hfin (fun i j hij => ?_) ?_
    · exact mul_le_mul_of_nonneg_left (by linarith [hεanti hij]) (by linarith)
    · simpa using (hεt.const_mul 5).const_mul κ
  -- conclude
  have hcl0 : IsClosed (zeroTraceSubspace Ω s : Set (SobolevSpace Ω s)) :=
    Submodule.isClosed_topologicalClosure _
  rw [← SetLike.mem_coe, ← hcl0.closure_eq, Metric.mem_closure_iff]
  intro r hr
  have hR0 : 0 < ENNReal.ofReal (r / 2) ^ s :=
    ENNReal.rpow_pos (ENNReal.ofReal_pos.2 (by positivity)) ENNReal.ofReal_ne_top
  have hQ't : Q * (ENNReal.ofReal ((k + 1 : ℕ) : ℝ) ^ s * 2 ^ (s - 1)) ≠ ⊤ :=
    ENNReal.mul_ne_top hQt (ENNReal.mul_ne_top hMs h2t)
  have hQγ := ENNReal.Tendsto.const_mul hγt (Or.inr hQ't)
  rw [mul_zero] at hQγ
  obtain ⟨j, hj⟩ : ∃ j, Q * (ENNReal.ofReal ((k + 1 : ℕ) : ℝ) ^ s * 2 ^ (s - 1)) *
      (∫⁻ x in DT2_layer Ω (κ * (5 * εs j)), ‖u.grad x‖ₑ ^ s) < ENNReal.ofReal (r / 2) ^ s :=
    (hQγ.eventually (gt_mem_nhds hR0)).exists
  obtain ⟨P, hPt, hP⟩ := hcut (εs j) (hεpos j) (hε5 j) (hε1 j)
  have he : Tendsto (fun i => ‖t i - u‖) atTop (𝓝 0) := tendsto_iff_norm_sub_tendsto_zero.1 ht
  have hrp : ∀ c : ℝ, Tendsto (fun i => ENNReal.ofReal (c * ‖t i - u‖) ^ s) atTop (𝓝 0) := by
    intro c
    have h1 : Tendsto (fun i => ENNReal.ofReal (c * ‖t i - u‖)) atTop (𝓝 0) := by
      simpa using ENNReal.tendsto_ofReal (he.const_mul c)
    have h2 := ((ENNReal.continuous_rpow_const (y := s)).tendsto 0).comp h1
    rw [ENNReal.zero_rpow_of_pos hs0] at h2
    exact h2
  have hc : Tendsto (fun _ : ℕ => ∫⁻ x in DT2_layer Ω (κ * (5 * εs j)), ‖u.grad x‖ₑ ^ s)
      atTop (𝓝 (∫⁻ x in DT2_layer Ω (κ * (5 * εs j)), ‖u.grad x‖ₑ ^ s)) := tendsto_const_nhds
  have hFt := (ENNReal.Tendsto.const_mul (hrp ‖T‖) (Or.inr hPt)).add
    (ENNReal.Tendsto.const_mul (hc.add (hrp 1)) (Or.inr hQ't))
  simp only [mul_zero, zero_add, add_zero] at hFt
  obtain ⟨i, hi1, hi2⟩ :=
    ((hFt.eventually (gt_mem_nhds hj)).and (he.eventually (gt_mem_nhds (half_pos hr)))).exists
  obtain ⟨hφs, hφc, -, -, hφv, hφg⟩ := hφ i
  obtain ⟨w, hw, hbound⟩ := hP (φ i) hφs hφc (t i) hφv hφg
  refine ⟨w, hw, ?_⟩
  have hSb := DT2_trace_bound hn Ω hb hΩ s T hT hu hφs.continuous hφv
  have hDb := DT2_grad_bound (DT2_layer_sub Ω (κ * (5 * εs j))) u (t i) hφg
  have hlt : ENNReal.ofReal ‖t i - w‖ ^ s < ENNReal.ofReal (r / 2) ^ s := by
    refine lt_of_le_of_lt (hbound.trans ?_) hi1
    rw [one_mul, mul_assoc Q]
    gcongr
  have hlt' : ‖t i - w‖ < r / 2 := by
    rw [ENNReal.rpow_lt_rpow_iff hs0, ENNReal.ofReal_lt_ofReal_iff (by positivity)] at hlt
    exact hlt
  calc dist u w ≤ dist u (t i) + dist (t i) w := dist_triangle _ _ _
    _ = ‖t i - u‖ + ‖t i - w‖ := by rw [dist_comm u, dist_eq_norm, dist_eq_norm]
    _ < r / 2 + r / 2 := add_lt_add hi2 hlt'
    _ = r := add_halves r

end DT2Helpers

/-- The kernel of the trace is `W^{1,s}_0(Ω)`. -/
theorem ker_trace {n : ℕ} (hn : 2 ≤ n) (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (hΩ : IsLipschitzDomain (Ω : Set (Fin n → ℝ))) (s : ℝ) [Fact (1 ≤ s)]
    (T : SobolevSpace Ω s →L[ℝ] Lp ℝ (ENNReal.ofReal s) (surfaceMeasure Ω))
    (hT : IsTraceOperator hn Ω hb hΩ s T) :
    LinearMap.ker T.toLinearMap = zeroTraceSubspace Ω s := by
  refine le_antisymm (fun u hu => DT2_mem_of_ker hn Ω hb hΩ s T hT u (LinearMap.mem_ker.1 hu))
    (DT2_le_ker hn Ω hb hΩ s T hT)

end PLaplace

end
