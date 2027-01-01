/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib.MeasureTheory.Measure.Portmanteau
public import Mathlib.Probability.CDF
public import TauCeti.Probability.Cdf
public import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Cdf

/-!
# Pólya's theorem and first absolute moments under weak convergence

Two classical facts about weak convergence of probability measures on `ℝ`.

* **A generalization of Pólya's theorem.** Satz I of G. Pólya, *Über den zentralen
  Grenzwertsatz der Wahrscheinlichkeitsrechnung und das Momentenproblem*, Math. Z. 8
  (1920), p. 173, doi:10.1007/BF01206525, treats sequences of right-continuous
  distribution functions with endpoint limits zero and one. Here the approximating
  functions need only be monotone with values in `[0, 1]`. Pointwise convergence along
  any filter to a continuous monotone function `G` with `G(-∞) = 0` and `G(+∞) = 1` is
  uniform. Under weak convergence to an atomless law, both `x ↦ P(X ≤ x)` and
  `x ↦ P(X < x)` therefore converge uniformly.
* **First absolute moments.** If `μₙ → μ` weakly, `x²` is integrable under every `μₙ` and
  under `μ`, and `∫ x² dμₙ ≤ M` for all `n`, then `∫ |x| dμₙ → ∫ |x| dμ`. The second-moment bound
  makes `|x|` uniformly integrable.

## Main results

* `tendstoUniformly_of_monotone_of_continuous`: uniform convergence of monotone functions
  along an arbitrary filter.
* `ProbabilityMeasure.tendstoUniformly_cdf_of_tendsto`,
  `ProbabilityMeasure.tendstoUniformly_measureReal_Iio_of_tendsto`: weak-convergence corollaries
  for right- and left-continuous distribution functions with an atomless limit.
* `ProbabilityMeasure.tendsto_integral_abs_of_tendsto_of_integral_sq_le`: convergence of the first
  absolute moments under bounded second moments.

## Proof of uniform convergence

Fix `k` with `3 / k < ε`. By the intermediate value theorem there are points `y_j` with
`G(y_j) = j / k` for `0 < j < k`; eventually `|F(y_j) - j / k| < 1 / k` for all these `j`. For
any `x`, with `j = ⌊k G(x)⌋`, monotonicity puts `x` between `y_{j-1}` and `y_{j+1}` (or beyond the
first or last point, where `0 ≤ F ≤ 1` is used), so `|F(x) - G(x)| < 3 / k`.
-/

@[expose] public section

open Filter Set MeasureTheory ProbabilityTheory
open scoped Topology BoundedContinuousFunction

namespace MeasureTheory

/-- Generalization of Pólya's Satz I (1920, p. 173). Monotone functions `F i : ℝ → [0, 1]`
converging pointwise along an arbitrary filter to a continuous monotone `G` with
`G(-∞) = 0` and `G(+∞) = 1` converge uniformly. -/
theorem tendstoUniformly_of_monotone_of_continuous {ι : Type*} {l : Filter ι}
    {F : ι → ℝ → ℝ} {G : ℝ → ℝ} (hF : ∀ i, Monotone (F i)) (hF0 : ∀ i x, 0 ≤ F i x)
    (hF1 : ∀ i x, F i x ≤ 1) (hG : Continuous G) (hGm : Monotone G)
    (hbot : Tendsto G atBot (𝓝 0)) (htop : Tendsto G atTop (𝓝 1))
    (h : ∀ x, Tendsto (fun i => F i x) l (𝓝 (G x))) : TendstoUniformly F G l := by
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_gt (3 / ε)
  have hk0 : (0 : ℝ) < k := (div_pos three_pos hε).trans hk
  have h3k : 3 < ε * k := by rwa [div_lt_iff₀ hε, mul_comm] at hk
  have hlev : ∀ j : ℕ, ∃ y, 0 < j → j < k → (k : ℝ) * G y = j := by
    intro j
    by_cases hj : 0 < j ∧ j < k
    · have hj0 : (0 : ℝ) < j / k := div_pos (by exact_mod_cast hj.1) hk0
      have hj1 : (j : ℝ) / k < 1 := by rw [div_lt_one hk0]; exact_mod_cast hj.2
      obtain ⟨a, ha⟩ := (hbot.eventually (gt_mem_nhds hj0)).exists
      obtain ⟨b, hb⟩ := (htop.eventually (lt_mem_nhds hj1)).exists
      obtain ⟨y, hy⟩ := intermediate_value_univ a b hG ⟨ha.le, hb.le⟩
      exact ⟨y, fun _ _ => by rw [hy, mul_div_cancel₀ _ hk0.ne']⟩
    · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ hj⟩
  choose y hy using hlev
  have hev : ∀ᶠ i in l, ∀ j ∈ Finset.range k, dist (F i (y j)) (G (y j)) < 1 / k :=
    (eventually_all_finset _).2 fun j _ =>
      (h (y j)).eventually (Metric.ball_mem_nhds _ (one_div_pos.2 hk0))
  filter_upwards [hev] with i hi x
  -- `k F(y_j)` is within `1` of `j`
  have key : ∀ j : ℕ, 0 < j → j < k →
      (j : ℝ) - 1 < k * F i (y j) ∧ (k : ℝ) * F i (y j) < j + 1 := by
    intro j h1 h2
    have hd := hi j (Finset.mem_range.2 h2)
    rw [Real.dist_eq, abs_sub_lt_iff] at hd
    have e := hy j h1 h2
    have a1 := mul_lt_mul_of_pos_left hd.1 hk0
    have a2 := mul_lt_mul_of_pos_left hd.2 hk0
    rw [mul_sub, mul_one_div_cancel hk0.ne', e] at a1
    rw [mul_sub, mul_one_div_cancel hk0.ne', e] at a2
    constructor <;> linarith
  have hG0 : 0 ≤ G x :=
    le_of_tendsto hbot (eventually_atBot.2 ⟨x, fun z hz => hGm hz⟩)
  have hG1 : G x ≤ 1 :=
    ge_of_tendsto htop (eventually_atTop.2 ⟨x, fun z hz => hGm hz⟩)
  set j := ⌊(k : ℝ) * G x⌋₊ with hj
  have hj1 : (j : ℝ) ≤ k * G x := Nat.floor_le (by positivity)
  have hj2 : (k : ℝ) * G x < j + 1 := Nat.lt_floor_add_one _
  have hkG : (k : ℝ) * G x ≤ k := by nlinarith
  have hFk0 : 0 ≤ (k : ℝ) * F i x := mul_nonneg hk0.le (hF0 i x)
  have hFk1 : (k : ℝ) * F i x ≤ k := by nlinarith [hF1 i x]
  -- upper bound: `k F(x) < k G(x) + 2`
  have hup : (k : ℝ) * F i x < k * G x + 2 := by
    by_cases hjk : j + 1 < k
    · have e := hy (j + 1) (Nat.succ_pos j) hjk
      have hlt : G x < G (y (j + 1)) := by
        have : (k : ℝ) * G x < k * G (y (j + 1)) := by rw [e]; push_cast; exact hj2
        exact lt_of_mul_lt_mul_left this hk0.le
      have hxy := hGm.reflect_lt hlt
      have := (key (j + 1) (Nat.succ_pos j) hjk).2
      have hmono : (k : ℝ) * F i x ≤ k * F i (y (j + 1)) :=
        mul_le_mul_of_nonneg_left (hF i hxy.le) hk0.le
      push_cast at this
      linarith
    · have : (k : ℝ) ≤ j + 1 := by exact_mod_cast not_lt.1 hjk
      linarith
  -- lower bound: `k G(x) < k F(x) + 3`
  have hlow : (k : ℝ) * G x < k * F i x + 3 := by
    by_cases hj2' : 2 ≤ j
    · obtain ⟨m, hm⟩ : ∃ m, j = m + 2 := ⟨j - 2, by omega⟩
      have hmk : m + 1 < k := by
        have : (j : ℝ) ≤ k := hj1.trans hkG
        have : j ≤ k := by exact_mod_cast this
        omega
      have e := hy (m + 1) (Nat.succ_pos m) hmk
      have hjm : (j : ℝ) = m + 2 := by rw [hm]; push_cast; ring
      have hlt : G (y (m + 1)) < G x := by
        have : (k : ℝ) * G (y (m + 1)) < k * G x := by rw [e]; push_cast; linarith
        exact lt_of_mul_lt_mul_left this hk0.le
      have hxy := hGm.reflect_lt hlt
      have := (key (m + 1) (Nat.succ_pos m) hmk).1
      have hmono : (k : ℝ) * F i (y (m + 1)) ≤ k * F i x :=
        mul_le_mul_of_nonneg_left (hF i hxy.le) hk0.le
      push_cast at this
      linarith
    · have : (j : ℝ) ≤ 1 := by exact_mod_cast (show j ≤ 1 by omega)
      linarith
  rw [Real.dist_eq, abs_sub_lt_iff]
  constructor
  · have : (k : ℝ) * (G x - F i x) < k * ε := by rw [mul_sub]; linarith
    exact lt_of_mul_lt_mul_left this hk0.le
  · have : (k : ℝ) * (F i x - G x) < k * ε := by rw [mul_sub]; linarith
    exact lt_of_mul_lt_mul_left this hk0.le

namespace ProbabilityMeasure

variable {ι : Type*} {l : Filter ι} {μs : ι → ProbabilityMeasure ℝ} {μ : ProbabilityMeasure ℝ}

/-- Weak-convergence corollary of Pólya's theorem for right-continuous distribution functions.
If `μᵢ → μ` weakly and `μ` has no atoms, then `cdf μᵢ → cdf μ` uniformly on `ℝ`. -/
theorem tendstoUniformly_cdf_of_tendsto [NullSingletonClass (μ : Measure ℝ)]
    (h : Tendsto μs l (𝓝 μ)) :
    TendstoUniformly (fun i => cdf (μs i : Measure ℝ)) (cdf (μ : Measure ℝ)) l :=
  tendstoUniformly_of_monotone_of_continuous (fun _ => monotone_cdf _) (fun _ => cdf_nonneg _)
    (fun _ => cdf_le_one _) (Measure.continuous_cdf_of_noAtoms _) (monotone_cdf _)
    (tendsto_cdf_atBot _) (tendsto_cdf_atTop _) fun _ =>
    MeasureTheory.ProbabilityMeasure.tendsto_cdf_of_tendsto_of_continuousAt h
      (Measure.continuous_cdf_of_noAtoms (μ : Measure ℝ)).continuousAt

/-- Weak-convergence corollary of Pólya's theorem for left-continuous distribution functions.
If `μᵢ → μ` weakly and `μ` has no atoms, then `x ↦ μᵢ((-∞, x))` converges to `cdf μ`
uniformly on `ℝ`. -/
theorem tendstoUniformly_measureReal_Iio_of_tendsto [NullSingletonClass (μ : Measure ℝ)]
    (h : Tendsto μs l (𝓝 μ)) :
    TendstoUniformly (fun i x => (μs i : Measure ℝ).real (Iio x)) (cdf (μ : Measure ℝ)) l := by
  refine tendstoUniformly_of_monotone_of_continuous
    (fun _ _ _ hab => measureReal_mono (Iio_subset_Iio hab)) (fun _ _ => measureReal_nonneg)
    (fun _ _ => measureReal_le_one) (Measure.continuous_cdf_of_noAtoms _) (monotone_cdf _)
    (tendsto_cdf_atBot _) (tendsto_cdf_atTop _) fun x => ?_
  have hnull : (μ : Measure ℝ) (frontier (Iio x)) = 0 := by
    rw [frontier_Iio]; exact measure_singleton x
  have hmeas :=
    MeasureTheory.ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' h hnull
  have e : (μ : Measure ℝ).real (Iio x) = cdf (μ : Measure ℝ) x := by
    rw [cdf_eq_real, Measure.real, Measure.real,
      measure_congr (Iio_ae_eq_Iic' (measure_singleton x))]
  rw [← e]
  exact (ENNReal.tendsto_toReal (measure_ne_top (μ : Measure ℝ) (Iio x))).comp hmeas

/-- **First absolute moments under weak convergence**: if `μᵢ → μ` weakly, the second moments
`∫ x² dμᵢ` are bounded by `M`, and `x²` is integrable under every `μᵢ` and under `μ`, then
`∫ |x| dμᵢ → ∫ |x| dμ`. -/
theorem tendsto_integral_abs_of_tendsto_of_integral_sq_le (h : Tendsto μs l (𝓝 μ)) {M : ℝ}
    (hint : ∀ i, Integrable (fun x => x ^ 2) (μs i : Measure ℝ))
    (hM : ∀ i, ∫ x, x ^ 2 ∂(μs i : Measure ℝ) ≤ M)
    (hμ : Integrable (fun x => x ^ 2) (μ : Measure ℝ)) :
    Tendsto (fun i => ∫ x, |x| ∂(μs i : Measure ℝ)) l (𝓝 (∫ x, |x| ∂(μ : Measure ℝ))) := by
  -- `|x|` is integrable as soon as `x²` is, on a probability measure
  have habs : ∀ ν : Measure ℝ, IsProbabilityMeasure ν → Integrable (fun x => x ^ 2) ν →
      Integrable (fun x : ℝ => |x|) ν := fun ν _ hν =>
    (hν.add (integrable_const 1)).mono' (continuous_abs.aestronglyMeasurable) (ae_of_all _
      fun x => by
        change ‖|x|‖ ≤ x ^ 2 + 1
        rw [Real.norm_eq_abs, abs_abs]; nlinarith [abs_nonneg x, sq_abs x, sq_nonneg (|x| - 1)])
  -- the truncation `min |x| R` and the error bound `|x| - min |x| R ≤ x² / R`
  have htrunc : ∀ (R : ℝ), 0 < R → ∀ ν : Measure ℝ, IsProbabilityMeasure ν →
      Integrable (fun x => x ^ 2) ν →
      |∫ x, |x| ∂ν - ∫ x, min |x| R ∂ν| ≤ (∫ x, x ^ 2 ∂ν) / R := by
    intro R hR ν _ hν
    have hmin : Integrable (fun x : ℝ => min |x| R) ν :=
      ((habs ν inferInstance hν).inf (integrable_const R)).congr (ae_of_all _ fun x => rfl)
    rw [← integral_sub (habs ν inferInstance hν) hmin, ← integral_div]
    rw [abs_of_nonneg (integral_nonneg fun x => sub_nonneg.2 (min_le_left _ _))]
    refine integral_mono ((habs ν inferInstance hν).sub hmin) (hν.div_const R) fun x => ?_
    simp only
    rw [le_div_iff₀ hR]
    rcases le_total |x| R with hx | hx
    · rw [min_eq_left hx, sub_self, zero_mul]; positivity
    · rw [min_eq_right hx]
      nlinarith [abs_nonneg x, sq_abs x]
  rw [Metric.tendsto_nhds]
  intro ε hε
  set A := ∫ x, x ^ 2 ∂(μ : Measure ℝ)
  have hA : 0 ≤ A := integral_nonneg fun x => sq_nonneg x
  set R := 4 * (|M| + A + 1) / ε with hRdef
  have hR : 0 < R := by positivity
  have hRe : (|M| + A) / R < ε / 2 := by
    rw [div_lt_iff₀ hR, hRdef]
    field_simp
    nlinarith [abs_nonneg M]
  let f : ℝ →ᵇ ℝ := BoundedContinuousFunction.mkOfBound ⟨fun x => min |x| R, by fun_prop⟩ R
    fun x y => by
      simp only [ContinuousMap.coe_mk, Real.dist_eq]
      have h1 : 0 ≤ min |x| R := le_min (abs_nonneg _) hR.le
      have h2 : 0 ≤ min |y| R := le_min (abs_nonneg _) hR.le
      rw [abs_le]
      constructor <;> linarith [min_le_right |x| R, min_le_right |y| R]
  have hf := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 h) f
  filter_upwards [Metric.tendsto_nhds.1 hf (ε / 2) (half_pos hε)] with i hi
  rw [Real.dist_eq] at hi ⊢
  have e1 := htrunc R hR _ inferInstance (hint i)
  have e2 := htrunc R hR _ inferInstance hμ
  have hMi : (∫ x, x ^ 2 ∂(μs i : Measure ℝ)) / R ≤ |M| / R :=
    div_le_div_of_nonneg_right ((hM i).trans (le_abs_self M)) hR.le
  have hsplit : (|M| + A) / R = |M| / R + A / R := add_div _ _ _
  change |∫ x, min |x| R ∂(μs i : Measure ℝ) - ∫ x, min |x| R ∂(μ : Measure ℝ)| < ε / 2 at hi
  set a := ∫ x, |x| ∂(μs i : Measure ℝ)
  set b := ∫ x, min |x| R ∂(μs i : Measure ℝ)
  set c := ∫ x, min |x| R ∂(μ : Measure ℝ)
  set d := ∫ x, |x| ∂(μ : Measure ℝ)
  have t1 := abs_sub_le a b d
  have t2 := abs_sub_le b c d
  rw [abs_sub_comm c d] at t2
  linarith

end ProbabilityMeasure

end MeasureTheory
