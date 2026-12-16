/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib.Topology.MetricSpace.Thickening
public import Mathlib.Probability.Distributions.Gaussian.Real
public import LeanPool.StochasticAnalysisToolkit.IntegralProbabilityMetric
import Mathlib.Analysis.Normed.Module.Connected

/-!
# Multivariate Kolmogorov distance versus Wasserstein distance

The lemma `MeasureTheory.abs_measureReal_Iio_sub_le_sqrt` bounds the
Kolmogorov distance on `ℝ` to a target with density bounded by `C` by `√(2 C d_W)`. Here the
half-lines are replaced by sets `K` of a metric space, and the bound becomes
`|ν(K) - μ(K)| ≤ δ / ε + μ(boundaryLayer ε K)`, where `δ` bounds `|∫ h dν - ∫ h dμ|` over the
`1`-Lipschitz `h` (for instance `δ = d_W(ν, μ)`, the `ipm` of the `1`-Lipschitz functions).

## Main results

* `abs_measureReal_sub_le_of_lipschitz`: the smoothing inequality above, in any pseudometric
  space, with `boundaryLayer ε K = K^ε ∩ (Kᶜ)^ε`.
* `abs_measureReal_sub_le_sqrt_of_boundaryLayer`: if `μ(boundaryLayer ε K) ≤ L ε` for all
  `ε > 0`, then `|ν(K) - μ(K)| ≤ 2 √(L δ)`; `abs_measureReal_sub_le_sqrt_lipschitzIpm` is the
  version with `δ = d_W(ν, μ)`.
* `measureReal_boundaryLayer_pi_le`: in `ι → ℝ` with the sup metric, the boundary layer of a
  product set is controlled by the one-dimensional marginals of `μ`.
* `abs_measureReal_orthant_sub_le_sqrt`: **multivariate Kolmogorov distance.** If the marginals
  of `μ` have densities bounded by `C`, then for every orthant `K = ∏ (-∞, t i)`,
  `|ν(K) - μ(K)| ≤ 2 √(2 d C δ)` with `d = card ι`. `abs_measureReal_box_sub_le_sqrt` does the
  same for closed boxes, with `4 d C` in place of `2 d C`.
* `abs_measureReal_orthant_sub_stdGaussian_le`: for the standard Gaussian target the orthant
  bound reads `2 √(d δ)`.
* `abs_measureReal_convex_sub_le_sqrt`: in a real normed space, if the target
  satisfies `μ((∂K)^ε) ≤ L ε` for every convex `K`, then `|ν(K) - μ(K)| ≤ 2 √(L δ)` for every
  measurable convex `K`. The frontier estimate is a hypothesis in the ambient metric. Ball
  bounds the Euclidean Gaussian perimeter of convex bodies. Bentkus, equations (1.3)–(1.4),
  gives finite-width bounds of order `d^{1/4} ε` for the inner and outer Euclidean Gaussian
  boundary layers.

## The choice of `ι → ℝ`

The space `ι → ℝ` carries the sup metric and the product Lebesgue measure, so marginals are images
under `fun x => x i` and the standard Gaussian is `Measure.pi fun _ => gaussianReal 0 1`. The
proof only uses `dist (x i) (y i) ≤ dist x y`, which also holds for the Euclidean metric. Since
the sup norm is below the Euclidean norm, a function `1`-Lipschitz for the sup metric is
`1`-Lipschitz for the Euclidean metric: the hypothesis on `ι → ℝ` is the weaker one, and the
results imply their Euclidean versions.

## References

* N. Ross, *Fundamentals of Stein's method*, Probab. Surv. 8 (2011) 210–293,
  doi:10.1214/11-PS182.
* K. Ball, *The reverse isoperimetric problem for Gaussian measure*, Discrete Comput. Geom. 10
  (1993) 411–420, doi:10.1007/BF02573986.
* V. Bentkus, *A Lyapunov-type bound in R^d*, Theory Probab. Appl. 49 (2005) 311–323,
  doi:10.1137/S0040585X97981123.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Metric

noncomputable section

namespace MeasureTheory

section General

variable {X : Type*} [PseudoMetricSpace X]

/-- The `ε`-boundary layer of `K`: the points at distance `< ε` from both `K` and `Kᶜ`. -/
def boundaryLayer (ε : ℝ) (K : Set X) : Set X := thickening ε K ∩ thickening ε Kᶜ

theorem isOpen_boundaryLayer (ε : ℝ) (K : Set X) : IsOpen (boundaryLayer ε K) :=
  isOpen_thickening.inter isOpen_thickening

theorem boundaryLayer_compl (ε : ℝ) (K : Set X) : boundaryLayer ε Kᶜ = boundaryLayer ε K := by
  rw [boundaryLayer, boundaryLayer, compl_compl, inter_comm]

/-- The `1`-Lipschitz function `x ↦ max 0 (ε - d(x, K))`. For `0 ≤ ε` it equals `ε` on `K`, and
for nonempty `K` it vanishes off the `ε`-thickening of `K`. If `K` is empty, it is the constant
`max 0 ε`, since `infDist x ∅ = 0`. -/
def lipschitzBump (ε : ℝ) (K : Set X) (x : X) : ℝ := max 0 (ε - infDist x K)

theorem lipschitzWith_lipschitzBump (ε : ℝ) (K : Set X) :
    LipschitzWith 1 (lipschitzBump ε K) :=
  (LipschitzWith.const ε |>.sub (lipschitz_infDist_pt (s := K))).const_max 0 |>.weaken
    (by norm_num)

variable [MeasurableSpace X] [OpensMeasurableSpace X]

theorem integrable_lipschitzBump (μ : Measure X) [IsFiniteMeasure μ] {ε : ℝ} (hε : 0 ≤ ε)
    (K : Set X) : Integrable (lipschitzBump ε K) μ :=
  (integrable_const ε).mono' (lipschitzWith_lipschitzBump ε K).continuous.aestronglyMeasurable
    (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (le_max_left _ _)]
      exact max_le hε (by linarith [infDist_nonneg (x := x) (s := K)]))

/-- **One-sided smoothing bound.** If `|∫ h dν - ∫ h dμ| ≤ δ` for every `1`-Lipschitz `h`, then
`ν(K) - μ(K) ≤ δ / ε + μ(K^ε \ K)` for every measurable `K` and `ε > 0`. -/
theorem measureReal_sub_le_of_lipschitz (μ ν : Measure X) [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] {δ : ℝ} (hd : ∀ h : X → ℝ, LipschitzWith 1 h →
      |∫ x, h x ∂ν - ∫ x, h x ∂μ| ≤ δ) {K : Set X} (hK : MeasurableSet K) {ε : ℝ}
    (hε : 0 < ε) : ν.real K - μ.real K ≤ δ / ε + μ.real (thickening ε K \ K) := by
  have hδ : 0 ≤ δ := by simpa using hd (fun _ => 0) ((LipschitzWith.const 0).weaken zero_le_one)
  rcases K.eq_empty_or_nonempty with rfl | hne
  · simp only [measureReal_empty, sub_self]
    positivity
  have hI : ∀ (m : Measure X) (s : Set X), MeasurableSet s →
      ∫ x, ε * s.indicator 1 x ∂m = ε * m.real s := fun m s hs => by
    rw [integral_const_mul, integral_indicator_one hs]
  have hIi : ∀ (m : Measure X) [IsFiniteMeasure m] (s : Set X), MeasurableSet s →
      Integrable (fun x => ε * s.indicator (1 : X → ℝ) x) m := fun m _ s hs =>
    ((integrable_const (1 : ℝ)).indicator hs).const_mul ε
  have hT : MeasurableSet (thickening ε K) := isOpen_thickening.measurableSet
  have h1 : ε * ν.real K ≤ ∫ x, lipschitzBump ε K x ∂ν := by
    rw [← hI ν K hK]
    refine integral_mono (hIi ν K hK) (integrable_lipschitzBump ν hε.le K) fun x => ?_
    by_cases hx : x ∈ K
    · simp [indicator_of_mem hx, lipschitzBump, infDist_zero_of_mem hx, hε.le]
    · simp only [indicator_of_notMem hx, mul_zero, lipschitzBump]
      exact le_max_left _ _
  have h2 : ∫ x, lipschitzBump ε K x ∂μ ≤ ε * μ.real (thickening ε K) := by
    rw [← hI μ _ hT]
    refine integral_mono (integrable_lipschitzBump μ hε.le K) (hIi μ _ hT) fun x => ?_
    by_cases hx : x ∈ thickening ε K
    · simp only [indicator_of_mem hx, Pi.one_apply, mul_one, lipschitzBump]
      exact max_le hε.le (by linarith [infDist_nonneg (x := x) (s := K)])
    · rw [indicator_of_notMem hx, mul_zero, lipschitzBump, max_eq_left]
      rw [mem_thickening_iff_infDist_lt hne, not_lt] at hx
      linarith
  have h3 : μ.real (thickening ε K) ≤ μ.real K + μ.real (thickening ε K \ K) :=
    (measureReal_mono (by intro x hx; by_cases h : x ∈ K <;> simp_all)).trans
      (measureReal_union_le _ _)
  have h4 := (abs_le.1 (hd _ (lipschitzWith_lipschitzBump ε K))).2
  have h5 : ε * (ν.real K - μ.real K) ≤ ε * (δ / ε + μ.real (thickening ε K \ K)) := by
    rw [mul_add, mul_div_cancel₀ _ hε.ne']
    nlinarith
  exact le_of_mul_le_mul_left h5 hε

/-- **Two-sided smoothing bound.** For probability measures, if `|∫ h dν - ∫ h dμ| ≤ δ` for every
`1`-Lipschitz `h`, then `|ν(K) - μ(K)| ≤ δ / ε + μ(boundaryLayer ε K)`. -/
theorem abs_measureReal_sub_le_of_lipschitz (μ ν : Measure X) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {δ : ℝ} (hd : ∀ h : X → ℝ, LipschitzWith 1 h →
      |∫ x, h x ∂ν - ∫ x, h x ∂μ| ≤ δ) {K : Set X} (hK : MeasurableSet K) {ε : ℝ}
    (hε : 0 < ε) : |ν.real K - μ.real K| ≤ δ / ε + μ.real (boundaryLayer ε K) := by
  have hup := measureReal_sub_le_of_lipschitz μ ν hd hK hε
  have hlo := measureReal_sub_le_of_lipschitz μ ν hd hK.compl hε
  have s1 : μ.real (thickening ε K \ K) ≤ μ.real (boundaryLayer ε K) :=
    measureReal_mono fun x hx => ⟨hx.1, self_subset_thickening hε _ hx.2⟩
  have s2 : μ.real (thickening ε Kᶜ \ Kᶜ) ≤ μ.real (boundaryLayer ε K) :=
    measureReal_mono fun x hx =>
      ⟨self_subset_thickening hε _ (not_not.1 hx.2), hx.1⟩
  rw [probReal_compl_eq_one_sub hK, probReal_compl_eq_one_sub hK] at hlo
  rw [abs_le]
  constructor <;> linarith

/-- If `a ≤ δ / ε + L ε` for every `ε > 0`, then `a ≤ 2 √(L δ)`. -/
theorem le_two_mul_sqrt_of_forall {a δ L : ℝ} (hδ : 0 ≤ δ) (hL : 0 ≤ L)
    (h : ∀ ε > 0, a ≤ δ / ε + L * ε) : a ≤ 2 * √(L * δ) := by
  rcases le_or_gt a 0 with ha | ha
  · exact ha.trans (by positivity)
  rcases hL.eq_or_lt with rfl | hL
  · have := h ((δ + 1) / a) (by positivity)
    rw [zero_mul, add_zero, div_div_eq_mul_div, mul_div_assoc] at this
    have h1 : δ * (a / (δ + 1)) < a := by
      rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
      nlinarith
    linarith
  · have := h (a / (2 * L)) (by positivity)
    have h1 : a ^ 2 / 4 ≤ L * δ := by
      field_simp at this
      nlinarith
    have h2 : a / 2 ≤ √(L * δ) := Real.le_sqrt_of_sq_le (by nlinarith)
    linarith

/-- **Kolmogorov-type bound from a boundary-layer estimate.** If `μ`, `ν` are probability measures
with `|∫ h dν - ∫ h dμ| ≤ δ` for every `1`-Lipschitz `h`, and the target `μ` gives mass at most
`L ε` to the `ε`-boundary layer of a measurable `K`, then `|ν(K) - μ(K)| ≤ 2 √(L δ)`. -/
theorem abs_measureReal_sub_le_sqrt_of_boundaryLayer (μ ν : Measure X) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {δ L : ℝ} (hδ : 0 ≤ δ) (hL : 0 ≤ L)
    (hd : ∀ h : X → ℝ, LipschitzWith 1 h → |∫ x, h x ∂ν - ∫ x, h x ∂μ| ≤ δ) {K : Set X}
    (hK : MeasurableSet K) (hlayer : ∀ ε > 0, μ.real (boundaryLayer ε K) ≤ L * ε) :
    |ν.real K - μ.real K| ≤ 2 * √(L * δ) :=
  le_two_mul_sqrt_of_forall hδ hL fun ε hε =>
    (abs_measureReal_sub_le_of_lipschitz μ ν hd hK hε).trans (by linarith [hlayer ε hε])

/-- The Wasserstein-type distance: the integral probability metric of `1`-Lipschitz functions. -/
abbrev lipschitzIpm (ν μ : Measure X) : ENNReal := ipm {h : X → ℝ | LipschitzWith 1 h} ν μ

/-- `abs_measureReal_sub_le_sqrt_of_boundaryLayer` with `δ` the (finite) Lipschitz integral
probability metric `d_W(ν, μ)`. -/
theorem abs_measureReal_sub_le_sqrt_lipschitzIpm (μ ν : Measure X) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (hfin : lipschitzIpm ν μ ≠ ⊤) {L : ℝ} (hL : 0 ≤ L) {K : Set X}
    (hK : MeasurableSet K) (hlayer : ∀ ε > 0, μ.real (boundaryLayer ε K) ≤ L * ε) :
    |ν.real K - μ.real K| ≤ 2 * √(L * (lipschitzIpm ν μ).toReal) :=
  abs_measureReal_sub_le_sqrt_of_boundaryLayer μ ν ENNReal.toReal_nonneg hL
    (fun _ hh => abs_integral_sub_le_toReal_ipm hfin hh) hK hlayer

end General

section Product

/-! ### Product sets in `ι → ℝ` -/

variable {ι : Type*} [Fintype ι]

/-- In the sup metric of `ι → ℝ`, the boundary layer of a product set lies in the union of the
preimages of the boundary layers of its factors. -/
theorem boundaryLayer_pi_subset (S : ι → Set ℝ) (ε : ℝ) :
    boundaryLayer ε (univ.pi S) ⊆ ⋃ i, (fun x : ι → ℝ => x i) ⁻¹' boundaryLayer ε (S i) := by
  rintro x ⟨hx1, hx2⟩
  rw [mem_thickening_iff] at hx1 hx2
  obtain ⟨z, hz, hxz⟩ := hx1
  obtain ⟨y, hy, hxy⟩ := hx2
  obtain ⟨i, hi⟩ : ∃ i, y i ∉ S i := by simpa [mem_univ_pi] using hy
  refine mem_iUnion.2 ⟨i, ?_, ?_⟩
  · exact mem_thickening_iff.2 ⟨z i, hz i (mem_univ i), (dist_le_pi_dist x z i).trans_lt hxz⟩
  · exact mem_thickening_iff.2 ⟨y i, hi, (dist_le_pi_dist x y i).trans_lt hxy⟩

omit [Fintype ι] in
/-- If the `i`-th marginal of `μ` has a density bounded by `C`, then
`μ(x_i ∈ A) ≤ C r` whenever `λ(A) ≤ r`. -/
theorem measureReal_preimage_eval_le {μ : Measure (ι → ℝ)} {C : ℝ}
    (hC : 0 ≤ C) {i : ι} (hμ : μ.map (fun x => x i) ≤ ENNReal.ofReal C • volume) {A : Set ℝ}
    (hA : MeasurableSet A) {r : ℝ} (hr : 0 ≤ r) (hAr : volume A ≤ ENNReal.ofReal r) :
    μ.real ((fun x : ι → ℝ => x i) ⁻¹' A) ≤ C * r := by
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
  rw [← Measure.map_apply (measurable_pi_apply i) hA, ENNReal.ofReal_mul hC]
  calc μ.map (fun x => x i) A ≤ (ENNReal.ofReal C • volume) A := Measure.le_iff'.1 hμ A
    _ ≤ ENNReal.ofReal C * ENNReal.ofReal r := by
      rw [smul_apply, smul_eq_mul]
      exact mul_le_mul_right hAr _

/-- **Boundary layers of product sets.** If every marginal of `μ` has a density bounded by `C`
and every factor `S i` has `λ(boundaryLayer ε (S i)) ≤ ℓ ε`, then
`μ(boundaryLayer ε (∏ S i)) ≤ (card ι) C ℓ ε`. -/
theorem measureReal_boundaryLayer_pi_le {μ : Measure (ι → ℝ)} [IsFiniteMeasure μ] {C ℓ : ℝ}
    (hC : 0 ≤ C) (hℓ : 0 ≤ ℓ) (hμ : ∀ i, μ.map (fun x => x i) ≤ ENNReal.ofReal C • volume)
    (S : ι → Set ℝ) (hS : ∀ i, ∀ ε > 0, volume (boundaryLayer ε (S i)) ≤ ENNReal.ofReal (ℓ * ε))
    {ε : ℝ} (hε : 0 < ε) :
    μ.real (boundaryLayer ε (univ.pi S)) ≤ Fintype.card ι * C * ℓ * ε := by
  refine (measureReal_mono (boundaryLayer_pi_subset S ε)).trans
    ((measureReal_iUnion_fintype_le _).trans ?_)
  calc ∑ i, μ.real ((fun x : ι → ℝ => x i) ⁻¹' boundaryLayer ε (S i))
      ≤ ∑ _i : ι, C * (ℓ * ε) := Finset.sum_le_sum fun i _ =>
        measureReal_preimage_eval_le hC (hμ i) (isOpen_boundaryLayer ε _).measurableSet
          (by positivity) (hS i ε hε)
    _ = Fintype.card ι * C * ℓ * ε := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      ring

/-- **Kolmogorov-type distance on product sets.** Let `μ`, `ν` be probability measures on
`ι → ℝ` (sup metric) with `|∫ h dν - ∫ h dμ| ≤ δ` for every `1`-Lipschitz `h`, the marginals of
`μ` having densities bounded by `C`. If every factor of the measurable product set `∏ S i` has
one-dimensional boundary layers of length at most `ℓ ε`, then
`|ν(∏ S i) - μ(∏ S i)| ≤ 2 √((card ι) C ℓ δ)`. -/
theorem abs_measureReal_pi_sub_le_sqrt (μ ν : Measure (ι → ℝ)) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {C ℓ δ : ℝ} (hC : 0 ≤ C) (hℓ : 0 ≤ ℓ) (hδ : 0 ≤ δ)
    (hμ : ∀ i, μ.map (fun x => x i) ≤ ENNReal.ofReal C • volume)
    (hd : ∀ h : (ι → ℝ) → ℝ, LipschitzWith 1 h → |∫ x, h x ∂ν - ∫ x, h x ∂μ| ≤ δ)
    (S : ι → Set ℝ) (hSm : ∀ i, MeasurableSet (S i))
    (hS : ∀ i, ∀ ε > 0, volume (boundaryLayer ε (S i)) ≤ ENNReal.ofReal (ℓ * ε)) :
    |ν.real (univ.pi S) - μ.real (univ.pi S)| ≤ 2 * √(Fintype.card ι * C * ℓ * δ) :=
  abs_measureReal_sub_le_sqrt_of_boundaryLayer μ ν hδ (by positivity) hd
    (MeasurableSet.univ_pi hSm) fun ε hε => measureReal_boundaryLayer_pi_le hC hℓ hμ S hS hε

/-! ### One-dimensional boundary layers -/

theorem boundaryLayer_Iio_subset (t ε : ℝ) : boundaryLayer ε (Iio t) ⊆ Ioo (t - ε) (t + ε) := by
  rintro x ⟨hx1, hx2⟩
  rw [mem_thickening_iff] at hx1 hx2
  obtain ⟨z, hz, hxz⟩ := hx1
  obtain ⟨y, hy, hxy⟩ := hx2
  rw [Real.dist_eq, abs_lt] at hxz hxy
  simp only [mem_compl_iff, mem_Iio, not_lt] at hy hz
  constructor <;> linarith [hxz.1, hxy.2]

theorem volume_boundaryLayer_Iio_le (t ε : ℝ) :
    volume (boundaryLayer ε (Iio t)) ≤ ENNReal.ofReal (2 * ε) :=
  (measure_mono (boundaryLayer_Iio_subset t ε)).trans_eq (by rw [Real.volume_Ioo]; ring_nf)

theorem boundaryLayer_Icc_subset (a b ε : ℝ) :
    boundaryLayer ε (Icc a b) ⊆ Ioo (a - ε) (a + ε) ∪ Ioo (b - ε) (b + ε) := by
  rintro x ⟨hx1, hx2⟩
  rw [mem_thickening_iff] at hx1 hx2
  obtain ⟨z, hz, hxz⟩ := hx1
  obtain ⟨y, hy, hxy⟩ := hx2
  rw [Real.dist_eq, abs_lt] at hxz hxy
  simp only [mem_compl_iff, mem_Icc, not_and_or, not_le] at hy hz
  rcases hy with hy | hy
  · exact Or.inl ⟨by linarith [hz.1, hxz.1], by linarith [hxy.2]⟩
  · exact Or.inr ⟨by linarith [hxy.1], by linarith [hz.2, hxz.2]⟩

theorem volume_boundaryLayer_Icc_le (a b : ℝ) {ε : ℝ} (hε : 0 < ε) :
    volume (boundaryLayer ε (Icc a b)) ≤ ENNReal.ofReal (4 * ε) := by
  refine (measure_mono (boundaryLayer_Icc_subset a b ε)).trans ((measure_union_le _ _).trans ?_)
  rw [Real.volume_Ioo, Real.volume_Ioo, ← ENNReal.ofReal_add (by linarith) (by linarith)]
  exact ENNReal.ofReal_le_ofReal (by linarith)

/-! ### Orthants and boxes -/

/-- **Multivariate Kolmogorov distance versus Wasserstein distance.** For the orthant
`K = {x | ∀ i, x i < t i}`: `|ν(K) - μ(K)| ≤ 2 √(2 (card ι) C δ)`. -/
theorem abs_measureReal_orthant_sub_le_sqrt (μ ν : Measure (ι → ℝ)) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {C δ : ℝ} (hC : 0 ≤ C) (hδ : 0 ≤ δ)
    (hμ : ∀ i, μ.map (fun x => x i) ≤ ENNReal.ofReal C • volume)
    (hd : ∀ h : (ι → ℝ) → ℝ, LipschitzWith 1 h → |∫ x, h x ∂ν - ∫ x, h x ∂μ| ≤ δ)
    (t : ι → ℝ) :
    |ν.real (univ.pi fun i => Iio (t i)) - μ.real (univ.pi fun i => Iio (t i))| ≤
      2 * √(2 * Fintype.card ι * C * δ) := by
  have h := abs_measureReal_pi_sub_le_sqrt μ ν hC zero_le_two hδ hμ hd _
    (fun _ => measurableSet_Iio) fun i ε _ => volume_boundaryLayer_Iio_le (t i) ε
  have e : (Fintype.card ι : ℝ) * C * 2 * δ = 2 * Fintype.card ι * C * δ := by ring
  rwa [e] at h

/-- **Boxes.** For `K = ∏ [a i, b i]`: `|ν(K) - μ(K)| ≤ 2 √(4 (card ι) C δ)`. -/
theorem abs_measureReal_box_sub_le_sqrt (μ ν : Measure (ι → ℝ)) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {C δ : ℝ} (hC : 0 ≤ C) (hδ : 0 ≤ δ)
    (hμ : ∀ i, μ.map (fun x => x i) ≤ ENNReal.ofReal C • volume)
    (hd : ∀ h : (ι → ℝ) → ℝ, LipschitzWith 1 h → |∫ x, h x ∂ν - ∫ x, h x ∂μ| ≤ δ)
    (a b : ι → ℝ) :
    |ν.real (univ.pi fun i => Icc (a i) (b i)) - μ.real (univ.pi fun i => Icc (a i) (b i))| ≤
      2 * √(4 * Fintype.card ι * C * δ) := by
  have h := abs_measureReal_pi_sub_le_sqrt μ ν hC zero_le_four hδ hμ hd _
    (fun _ => measurableSet_Icc) fun i _ hε => volume_boundaryLayer_Icc_le (a i) (b i) hε
  have e : (Fintype.card ι : ℝ) * C * 4 * δ = 4 * Fintype.card ι * C * δ := by ring
  rwa [e] at h

/-- The orthant bound with `δ` the (finite) Lipschitz integral probability metric. -/
theorem abs_measureReal_orthant_sub_le_sqrt_lipschitzIpm (μ ν : Measure (ι → ℝ))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hfin : lipschitzIpm ν μ ≠ ⊤) {C : ℝ}
    (hC : 0 ≤ C) (hμ : ∀ i, μ.map (fun x => x i) ≤ ENNReal.ofReal C • volume) (t : ι → ℝ) :
    |ν.real (univ.pi fun i => Iio (t i)) - μ.real (univ.pi fun i => Iio (t i))| ≤
      2 * √(2 * Fintype.card ι * C * (lipschitzIpm ν μ).toReal) :=
  abs_measureReal_orthant_sub_le_sqrt μ ν hC ENNReal.toReal_nonneg hμ
    (fun _ hh => abs_integral_sub_le_toReal_ipm hfin hh) t

/-! ### The standard Gaussian target -/

/-- The standard Gaussian density is at most `1 / 2`. -/
theorem gaussianReal_zero_one_le : gaussianReal 0 1 ≤ ENNReal.ofReal (1 / 2) • volume := by
  refine Measure.le_iff.2 fun s hs => ?_
  rw [gaussianReal_apply 0 one_ne_zero s, smul_apply, smul_eq_mul,
    ← setLIntegral_const]
  refine setLIntegral_mono measurable_const fun x _ => ENNReal.ofReal_le_ofReal ?_
  have hpi : 2 ≤ √(2 * Real.pi * ((1 : NNReal) : ℝ)) := by
    rw [NNReal.coe_one, mul_one]
    exact Real.le_sqrt_of_sq_le (by nlinarith [Real.two_le_pi])
  rw [gaussianPDFReal_def]
  calc (√(2 * Real.pi * ((1 : NNReal) : ℝ)))⁻¹ * Real.exp (-(x - 0) ^ 2 / (2 * (1 : NNReal)))
      ≤ (√(2 * Real.pi * ((1 : NNReal) : ℝ)))⁻¹ * 1 := by
        gcongr
        exact Real.exp_le_one_iff.2
          (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (sq_nonneg _)) (by positivity))
    _ ≤ 1 / 2 := by
        rw [mul_one, one_div]
        exact inv_anti₀ two_pos hpi

/-- **Orthants, standard Gaussian target.** If `γ` is the standard Gaussian measure on `ι → ℝ`
and `|∫ h dν - ∫ h dγ| ≤ δ` for every `1`-Lipschitz `h`, then `|ν(K) - γ(K)| ≤ 2 √((card ι) δ)`
for every orthant `K = {x | ∀ i, x i < t i}`. -/
theorem abs_measureReal_orthant_sub_stdGaussian_le (ν : Measure (ι → ℝ))
    [IsProbabilityMeasure ν] {δ : ℝ} (hδ : 0 ≤ δ)
    (hd : ∀ h : (ι → ℝ) → ℝ, LipschitzWith 1 h →
      |∫ x, h x ∂ν - ∫ x, h x ∂(Measure.pi fun _ : ι => gaussianReal 0 1)| ≤ δ)
    (t : ι → ℝ) :
    |ν.real (univ.pi fun i => Iio (t i)) -
        (Measure.pi fun _ : ι => gaussianReal 0 1).real (univ.pi fun i => Iio (t i))| ≤
      2 * √(Fintype.card ι * δ) := by
  have h := abs_measureReal_orthant_sub_le_sqrt _ ν (by norm_num) hδ
    (fun i => ((measurePreserving_eval (fun _ : ι => gaussianReal 0 1) i).map_eq).trans_le
      gaussianReal_zero_one_le) hd t
  have e : 2 * (Fintype.card ι : ℝ) * (1 / 2) * δ = Fintype.card ι * δ := by ring
  rwa [e] at h

end Product

section Convex

/-! ### Convex sets in a real normed space -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The boundary layer of `K` lies in the `ε`-neighbourhood of its frontier. -/
theorem boundaryLayer_subset_thickening_frontier (ε : ℝ) (K : Set E) :
    boundaryLayer ε K ⊆ thickening ε (frontier K) := by
  rintro x ⟨hxK, hxKc⟩
  obtain ⟨y, hyK, hxy⟩ := mem_thickening_iff.1 hxK
  obtain ⟨z, hzKc, hxz⟩ := mem_thickening_iff.1 hxKc
  have hcover : ball x ε ⊆ closure K ∪ closure Kᶜ := by
    simp only [← closure_union, union_compl_self, closure_univ, subset_univ]
  obtain ⟨w, hw, hwfrontier⟩ := isPreconnected_closed_iff.1
    (isPreconnected_ball (x := x) (r := ε)) _ _ isClosed_closure isClosed_closure hcover
    ⟨y, mem_ball.2 (dist_comm x y ▸ hxy), subset_closure hyK⟩
    ⟨z, mem_ball.2 (dist_comm x z ▸ hxz), subset_closure hzKc⟩
  rw [mem_thickening_iff, frontier_eq_closure_inter_closure]
  exact ⟨w, hwfrontier, dist_comm w x ▸ mem_ball.1 hw⟩

variable [MeasurableSpace E] [OpensMeasurableSpace E]

/-- **Kolmogorov-type bound from a frontier estimate.** In a real normed space,
if `|∫ h dν - ∫ h dμ| ≤ δ` for every `1`-Lipschitz `h` and `μ((∂K)^ε) ≤ L ε` for every `ε > 0`,
then `|ν(K) - μ(K)| ≤ 2 √(L δ)` for the measurable set `K`. -/
theorem abs_measureReal_sub_le_sqrt_of_frontier (μ ν : Measure E) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {δ L : ℝ} (hδ : 0 ≤ δ) (hL : 0 ≤ L)
    (hd : ∀ h : E → ℝ, LipschitzWith 1 h → |∫ x, h x ∂ν - ∫ x, h x ∂μ| ≤ δ) {K : Set E}
    (hK : MeasurableSet K) (hfr : ∀ ε > 0, μ.real (thickening ε (frontier K)) ≤ L * ε) :
    |ν.real K - μ.real K| ≤ 2 * √(L * δ) :=
  abs_measureReal_sub_le_sqrt_of_boundaryLayer μ ν hδ hL hd hK fun ε hε =>
    (measureReal_mono (boundaryLayer_subset_thickening_frontier ε K)).trans (hfr ε hε)

/-- **Convex-set distance, conditional form.** If the target `μ` satisfies the boundary estimate
`μ((∂K)^ε) ≤ L ε` for every convex `K` and every `ε > 0`, then every measurable convex `K`
satisfies `|ν(K) - μ(K)| ≤ 2 √(L δ)`, where `δ` bounds `|∫ h dν - ∫ h dμ|` over `1`-Lipschitz
`h`. -/
theorem abs_measureReal_convex_sub_le_sqrt (μ ν : Measure E) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {δ L : ℝ} (hδ : 0 ≤ δ) (hL : 0 ≤ L)
    (hd : ∀ h : E → ℝ, LipschitzWith 1 h → |∫ x, h x ∂ν - ∫ x, h x ∂μ| ≤ δ)
    (hconv : ∀ K : Set E, Convex ℝ K → ∀ ε > 0, μ.real (thickening ε (frontier K)) ≤ L * ε)
    {K : Set E} (hK : Convex ℝ K) (hKm : MeasurableSet K) :
    |ν.real K - μ.real K| ≤ 2 * √(L * δ) :=
  abs_measureReal_sub_le_sqrt_of_frontier μ ν hδ hL hd hKm (hconv K hK)

end Convex

end MeasureTheory
