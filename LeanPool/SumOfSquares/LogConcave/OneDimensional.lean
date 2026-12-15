/-
Copyright (c) 2026 Rares Buhai. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rares Buhai
-/

/-
Adapted for Lean Pool from raresbuhai/sos-lean at 13b34721bc0969efa46f814a7f72c2f7605da988.
Changes include module paths, imports, and proof or lint repairs where needed.
-/

module

public import LeanPool.SumOfSquares.LogConcave.Envelope
public import Mathlib.Probability.CDF

/-!
# The Poincaré inequality for one-dimensional log-concave laws

Let `p` be a log-concave probability density on `ℝ` (`IsLogConcave p`) whose law `ν = p(x) dx`
has mean zero and variance one.

* **Medians** (`ProbabilityTheory.exists_measure_Iic_eq_inv_two`): a probability measure on `ℝ`
  without atoms has a median `m`, `ν((-∞, m]) = 1/2`.
* **Median hazard bounds**: for a median `m` of `ν`, `p ≤ 2 p(m)`
  (`IsLogConcave.le_two_mul_of_median`), `2 p(m) ν([t, ∞)) ≤ p(t)` for `t ≥ m`
  (`IsLogConcave.ofReal_mul_measure_Ici_le_of_median`), likewise `2 p(m) ν((-∞, t)) ≤ p(t)` for
  `t ≤ m`, and `p(m) ≥ 3/32` (`IsLogConcave.three_div_thirtyTwo_le_of_median`).
* **The Poincaré inequality about the median**
  (`IsLogConcave.lintegral_sq_sub_le_of_median`): for `g` with a continuous derivative `g'` on
  `ℝ`, `∫ (g - g(m))² dν ≤ (1024/9) ∫ g'² dν`.
* **The Poincaré inequality** (`IsLogConcave.variance_le_of_hasDerivAt`): if moreover
  `∫ g'² dν < ∞`, then `Var_ν g ≤ (1024/9) ∫ g'² dν`.

**Proof sketch.** *Medians*: without atoms the distribution function is continuous; apply the
intermediate value theorem. *Hazard*: log-concavity gives
`p(b + t + w) p(b) ≤ p(b + t) p(b + w)` for `t, w ≥ 0` (`IsLogConcave.apply_add_add_mul_le`),
e.g. `p(y) p(m) ≤ p(t) p(m - t + y)` for `m ≤ t ≤ y`; integrating over `y` gives
`p(m) ν([t, ∞)) ≤ p(t) ν([m, ∞)) = p(t)/2` for `t ≥ m`, likewise `p(m) ν((-∞, t)) ≤ p(t)/2` for
`t ≤ m`, and `p(x)/2 ≤ p(m)` for all `x`. Chebyshev, `ν([-2, 2]) ≥ 3/4`, and `p ≤ 2 p(m)` give
`p(m) ≥ 3/32` (`ProbabilityTheory.three_div_sixteen_le_of_forall_le`). *Poincaré*: put
`u = g - g(m)`, `c = 1/(2 p(m))`, and `W(t) = ν({x : t ∈ Ι m x})`, which is `ν([t, ∞))` for
`t > m` and `ν((-∞, t))` for `t ≤ m`, so `W ≤ c p`. By the fundamental theorem of calculus
`u(x)² ≤ ∫_{Ι m x} 2 |u u'|`, and by Tonelli, on `T = [m - R, m + R]`,
`∫_T u² p ≤ ∫_T 2 |u u'| W ≤ ∫_T 2 c |u u'| p ≤ (1/2) ∫_T u² p + 2 c² ∫ u'² p`. The left side is
finite, so `∫_T u² p ≤ 4 c² ∫ u'² p = (1/p(m)²) ∫ u'² p ≤ (1024/9) ∫ g'² p`; let `R → ∞`. Finally
`Var g ≤ ∫ (g - g(m))² dν`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal

namespace ProbabilityTheory

/-- **Medians**: a probability measure on `ℝ` without atoms has a median `m`,
`ν((-∞, m]) = 1/2`. -/
theorem exists_measure_Iic_eq_inv_two {ν : Measure ℝ} [IsProbabilityMeasure ν]
    [NullSingletonClass ν] : ∃ m, ν (Iic m) = 2⁻¹ := by
  have hc : Continuous (cdf ν) := continuous_iff_continuousAt.2 fun x ↦ by
    rw [(monotone_cdf ν).continuousAt_iff_leftLim_eq_rightLim, StieltjesFunction.rightLim_eq]
    have h1 := (cdf ν).measure_singleton x
    rw [measure_cdf, measure_singleton] at h1
    have h2 := (monotone_cdf ν).leftLim_le (le_refl x)
    have h3 := ENNReal.ofReal_eq_zero.1 h1.symm
    linarith
  obtain ⟨a, ha⟩ := ((tendsto_cdf_atBot ν).eventually
    (gt_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num))).exists
  obtain ⟨b, hb⟩ := ((tendsto_cdf_atTop ν).eventually
    (lt_mem_nhds (show (1 / 2 : ℝ) < 1 by norm_num))).exists
  obtain ⟨m, hm⟩ := intermediate_value_univ a b hc ⟨ha.le, hb.le⟩
  refine ⟨m, ?_⟩
  rw [← ofReal_cdf, hm, one_div, ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]

end ProbabilityTheory

namespace IsLogConcave

variable {p : ℝ → ℝ} {ν : Measure ℝ}

/-! ### Medians -/

/-- A law with a density has no atoms. -/
private lemma measure_singleton_eq_zero
    (hν : ν = volume.withDensity fun x ↦ ENNReal.ofReal (p x)) (x : ℝ) : ν {x} = 0 := by
  rw [hν]
  exact withDensity_absolutelyContinuous _ _ Real.volume_singleton

/-- At a median, `ν((-∞, m)) = 1/2`. -/
private lemma measure_Iio_of_median
    (hν : ν = volume.withDensity fun x ↦ ENNReal.ofReal (p x)) {m : ℝ}
    (hm : ν (Iic m) = 2⁻¹) : ν (Iio m) = 2⁻¹ := by
  rw [measure_congr (Iio_ae_eq_Iic' (measure_singleton_eq_zero hν m)), hm]

/-- At a median, `ν([m, ∞)) = 1/2`. -/
private lemma measure_Ici_of_median [IsProbabilityMeasure ν]
    (hν : ν = volume.withDensity fun x ↦ ENNReal.ofReal (p x)) {m : ℝ}
    (hm : ν (Iic m) = 2⁻¹) : ν (Ici m) = 2⁻¹ := by
  rw [← measure_congr (Ioi_ae_eq_Ici' (measure_singleton_eq_zero hν m)), ← compl_Iic,
    prob_compl_eq_one_sub measurableSet_Iic, hm, ENNReal.one_sub_inv_two]

/-! ### Median hazard bounds -/

/-- **Comparison**: if `p(y) A ≤ B p(d + y)` on `(d + ·)⁻¹ T`, then
`A ν((d + ·)⁻¹ T) ≤ B ν(T)`. -/
private lemma ofReal_mul_measure_preimage_le
    (hν : ν = volume.withDensity fun x ↦ ENNReal.ofReal (p x)) {T : Set ℝ}
    (hT : MeasurableSet T) {A B d : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (h : ∀ y ∈ (fun y ↦ d + y) ⁻¹' T, p y * A ≤ B * p (d + y)) :
    ENNReal.ofReal A * ν ((fun y ↦ d + y) ⁻¹' T) ≤ ENNReal.ofReal B * ν T := by
  have hS : MeasurableSet ((fun y ↦ d + y) ⁻¹' T) := measurable_const_add d hT
  have e := (measurePreserving_add_left volume d).setLIntegral_comp_preimage_emb
    (MeasurableEquiv.addLeft d).measurableEmbedding (fun x ↦ ENNReal.ofReal (p x)) T
  rw [hν, withDensity_apply _ hS, withDensity_apply _ hT, ← e,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_mono' hS fun y hy ↦ ?_
  rw [← ENNReal.ofReal_mul hA, ← ENNReal.ofReal_mul hB, mul_comm A]
  exact ENNReal.ofReal_le_ofReal (h y hy)

/-- `p(m) ν([t, ∞)) ≤ p(t) ν([m, ∞))` for `m ≤ t`. -/
private lemma ofReal_mul_measure_Ici_le (hp : IsLogConcave p)
    (hν : ν = volume.withDensity fun x ↦ ENNReal.ofReal (p x)) {m t : ℝ} (ht : m ≤ t) :
    ENNReal.ofReal (p m) * ν (Ici t) ≤ ENNReal.ofReal (p t) * ν (Ici m) := by
  have e : (fun y ↦ m - t + y) ⁻¹' Ici m = Ici t := by
    ext y
    simp only [mem_preimage, mem_Ici]
    constructor <;> intro <;> linarith
  rw [← e]
  refine ofReal_mul_measure_preimage_le hν measurableSet_Ici (hp.nonneg _) (hp.nonneg _)
    fun y hy ↦ ?_
  rw [e, mem_Ici] at hy
  have h := hp.apply_add_add_mul_le m (t := t - m) (w := y - t) (by linarith) (by linarith)
  rwa [show m + (t - m) + (y - t) = y by ring, show m + (t - m) = t by ring,
    show m + (y - t) = m - t + y by ring] at h

/-- `p(m) ν((-∞, t)) ≤ p(t) ν((-∞, m))` for `t ≤ m`. -/
private lemma ofReal_mul_measure_Iio_le (hp : IsLogConcave p)
    (hν : ν = volume.withDensity fun x ↦ ENNReal.ofReal (p x)) {m t : ℝ} (ht : t ≤ m) :
    ENNReal.ofReal (p m) * ν (Iio t) ≤ ENNReal.ofReal (p t) * ν (Iio m) := by
  have e : (fun y ↦ m - t + y) ⁻¹' Iio m = Iio t := by
    ext y
    simp only [mem_preimage, mem_Iio]
    constructor <;> intro <;> linarith
  rw [← e]
  refine ofReal_mul_measure_preimage_le hν measurableSet_Iio (hp.nonneg _) (hp.nonneg _)
    fun y hy ↦ ?_
  rw [e, mem_Iio] at hy
  have h := hp.apply_add_add_mul_le y (t := t - y) (w := m - t) (by linarith) (by linarith)
  rw [show y + (t - y) + (m - t) = m by ring, show y + (t - y) = t by ring,
    show y + (m - t) = m - t + y by ring] at h
  linarith

/-- `2 (a/2) = a` in `[0, ∞]`. -/
private lemma two_mul_mul_inv_two (a : ℝ≥0∞) : 2 * (a * 2⁻¹) = a := by
  rw [mul_comm a, ← mul_assoc, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]

/-- `a ≤ b/2` gives `2 a ≤ b` in `[0, ∞]`. -/
private lemma two_mul_le_of_le_mul_inv_two {a b : ℝ≥0∞} (h : a ≤ b * 2⁻¹) : 2 * a ≤ b :=
  calc 2 * a ≤ 2 * (b * 2⁻¹) := by gcongr
    _ = b := two_mul_mul_inv_two b

/-- `ENNReal.ofReal (2 a) = 2 ENNReal.ofReal a`. -/
private lemma ofReal_two_mul (a : ℝ) : ENNReal.ofReal (2 * a) = 2 * ENNReal.ofReal a := by
  rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]

/-- **Median hazard bound**, the cap: `p ≤ 2 p(m)` at a median `m`. -/
theorem le_two_mul_of_median [IsProbabilityMeasure ν] (hp : IsLogConcave p)
    (hν : ν = volume.withDensity fun x ↦ ENNReal.ofReal (p x)) {m : ℝ}
    (hm : ν (Iic m) = 2⁻¹) (x : ℝ) : p x ≤ 2 * p m := by
  have key : ENNReal.ofReal (p x) * 2⁻¹ ≤ ENNReal.ofReal (p m) := by
    rcases le_total x m with h | h
    · calc ENNReal.ofReal (p x) * 2⁻¹ = ENNReal.ofReal (p x) * ν (Ici m) := by
            rw [measure_Ici_of_median hν hm]
        _ ≤ ENNReal.ofReal (p m) * ν (Ici x) := ofReal_mul_measure_Ici_le hp hν h
        _ ≤ ENNReal.ofReal (p m) * 1 := by gcongr; exact prob_le_one
        _ = _ := mul_one _
    · calc ENNReal.ofReal (p x) * 2⁻¹ = ENNReal.ofReal (p x) * ν (Iio m) := by
            rw [measure_Iio_of_median hν hm]
        _ ≤ ENNReal.ofReal (p m) * ν (Iio x) := ofReal_mul_measure_Iio_le hp hν h
        _ ≤ ENNReal.ofReal (p m) * 1 := by gcongr; exact prob_le_one
        _ = _ := mul_one _
  have h2 : ENNReal.ofReal (p x) ≤ ENNReal.ofReal (2 * p m) := by
    rw [ofReal_two_mul, ← two_mul_mul_inv_two (ENNReal.ofReal (p x))]
    gcongr
  exact (ENNReal.ofReal_le_ofReal_iff (by linarith [hp.nonneg m])).1 h2

/-- **Median hazard bound**, right tail: `2 p(m) ν([t, ∞)) ≤ p(t)` for `t ≥ m`. -/
theorem ofReal_mul_measure_Ici_le_of_median [IsProbabilityMeasure ν] (hp : IsLogConcave p)
    (hν : ν = volume.withDensity fun x ↦ ENNReal.ofReal (p x)) {m : ℝ}
    (hm : ν (Iic m) = 2⁻¹) {t : ℝ} (ht : m ≤ t) :
    ENNReal.ofReal (2 * p m) * ν (Ici t) ≤ ENNReal.ofReal (p t) := by
  rw [ofReal_two_mul, mul_assoc]
  refine two_mul_le_of_le_mul_inv_two ?_
  rw [← measure_Ici_of_median hν hm]
  exact ofReal_mul_measure_Ici_le hp hν ht

/-- `2 p(m) ν((-∞, t)) ≤ p(t)` for `t ≤ m`. -/
private lemma ofReal_mul_measure_Iio_le_of_median (hp : IsLogConcave p)
    (hν : ν = volume.withDensity fun x ↦ ENNReal.ofReal (p x)) {m : ℝ}
    (hm : ν (Iic m) = 2⁻¹) {t : ℝ} (ht : t ≤ m) :
    ENNReal.ofReal (2 * p m) * ν (Iio t) ≤ ENNReal.ofReal (p t) := by
  rw [ofReal_two_mul, mul_assoc]
  refine two_mul_le_of_le_mul_inv_two ?_
  rw [← measure_Iio_of_median hν hm]
  exact ofReal_mul_measure_Iio_le hp hν ht

/-- **Median hazard bound**, the peak: `p(m) ≥ 3/32` at a median `m` of a law of mean zero and
variance one. -/
theorem three_div_thirtyTwo_le_of_median [IsProbabilityMeasure ν] (hp : IsLogConcave p)
    (hν : ν = volume.withDensity fun x ↦ ENNReal.ofReal (p x)) (hmean : ∫ x, x ∂ν = 0)
    (hvar : variance id ν = 1) {m : ℝ} (hm : ν (Iic m) = 2⁻¹) : 3 / 32 ≤ p m := by
  have := three_div_sixteen_le_of_forall_le hν hmean hvar fun x _ ↦ le_two_mul_of_median hp hν hm x
  linarith

/-! ### The Poincaré inequality from hazard bounds -/

/-- `{x | t ∈ Ι m x} = [t, ∞)` for `m < t`. -/
private lemma setOf_mem_uIoc_of_lt {m t : ℝ} (h : m < t) : {x | t ∈ uIoc m x} = Ici t := by
  ext x
  simp only [mem_ofPred_eq, mem_uIoc, mem_Ici]
  constructor
  · rintro (⟨-, h2⟩ | ⟨-, h2⟩)
    · exact h2
    · linarith
  · exact fun hx ↦ Or.inl ⟨h, hx⟩

/-- `{x | t ∈ Ι m x} = (-∞, t)` for `t ≤ m`. -/
private lemma setOf_mem_uIoc_of_le {m t : ℝ} (h : t ≤ m) : {x | t ∈ uIoc m x} = Iio t := by
  ext x
  simp only [mem_ofPred_eq, mem_uIoc, mem_Iio]
  constructor
  · rintro (⟨h1, -⟩ | ⟨h1, -⟩)
    · linarith
    · exact h1
  · exact fun hx ↦ Or.inr ⟨hx, h⟩

/-- `{x | t ∈ Ι m x}` is measurable. -/
private lemma measurableSet_setOf_mem_uIoc (m t : ℝ) : MeasurableSet {x | t ∈ uIoc m x} := by
  rcases lt_or_ge m t with h | h
  · rw [setOf_mem_uIoc_of_lt h]
    exact measurableSet_Ici
  · rw [setOf_mem_uIoc_of_le h]
    exact measurableSet_Iio

/-- `{(x, t) | t ∈ Ι m x}` is measurable. -/
private lemma measurableSet_mem_uIoc (m : ℝ) : MeasurableSet {z : ℝ × ℝ | z.2 ∈ uIoc m z.1} := by
  have e : {z : ℝ × ℝ | z.2 ∈ uIoc m z.1} = ({z : ℝ × ℝ | m < z.2} ∩ {z | z.2 ≤ z.1}) ∪
      ({z : ℝ × ℝ | z.1 < z.2} ∩ {z | z.2 ≤ m}) := by
    ext z
    simp only [mem_ofPred_eq, mem_uIoc, mem_union, mem_inter_iff]
  rw [e]
  exact ((measurableSet_lt measurable_const measurable_snd).inter
    (measurableSet_le measurable_snd measurable_fst)).union
    ((measurableSet_lt measurable_fst measurable_snd).inter
      (measurableSet_le measurable_snd measurable_const))

/-- The fundamental theorem of calculus: `(g(x) - g(m))² ≤ ∫_{Ι m x} 2 |g - g(m)| |g'|`. -/
private lemma ofReal_sq_sub_le {g g' : ℝ → ℝ} (hg : ∀ x, HasDerivAt g (g' x) x)
    (hg' : Continuous g') (m x : ℝ) :
    ENNReal.ofReal ((g x - g m) ^ 2) ≤
      ∫⁻ t in uIoc m x, ENNReal.ofReal (2 * |g t - g m| * |g' t|) := by
  have hc : Continuous g := continuous_iff_continuousAt.2 fun x ↦ (hg x).continuousAt
  have hd : ∀ t ∈ uIcc m x,
      HasDerivAt (fun t ↦ (g t - g m) ^ 2) (2 * (g t - g m) * g' t) t := fun t _ ↦ by
    convert ((hg t).sub_const (g m)).pow 2 using 1
    ring
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((by fun_prop : Continuous fun t ↦ 2 * (g t - g m) * g' t).intervalIntegrable m x)
  simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    sub_zero] at hftc
  have hint : IntegrableOn (fun t ↦ 2 * |g t - g m| * |g' t|) (uIoc m x) :=
    intervalIntegrable_iff.1
      ((by fun_prop : Continuous fun t ↦ 2 * |g t - g m| * |g' t|).intervalIntegrable m x)
  rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun t ↦ by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  calc (g x - g m) ^ 2 = ‖∫ t in m..x, 2 * (g t - g m) * g' t‖ := by
        rw [hftc, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    _ ≤ ∫ t in uIoc m x, ‖2 * (g t - g m) * g' t‖ :=
        intervalIntegral.norm_integral_le_integral_norm_uIoc
    _ = ∫ t in uIoc m x, 2 * |g t - g m| * |g' t| := by
        congr 1
        funext t
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_two]

/-- Tonelli: `∫_T (∫_{Ι m x} φ) p(x) dx ≤ ∫_T φ(t) c p(t) dt` for `T = [m - R, m + R]`, if
`∫_{{x | t ∈ Ι m x}} p ≤ c p(t)` for every `t`. -/
private lemma lintegral_uIoc_mul_le (hpm : Measurable p) {m c R : ℝ} (hR : 0 ≤ R)
    (hhaz : ∀ t, ∫⁻ x in {x | t ∈ uIoc m x}, ENNReal.ofReal (p x) ≤ ENNReal.ofReal (c * p t))
    {φ : ℝ → ℝ≥0∞} (hφ : Measurable φ) :
    ∫⁻ x in Icc (m - R) (m + R), (∫⁻ t in uIoc m x, φ t) * ENNReal.ofReal (p x) ≤
      ∫⁻ t in Icc (m - R) (m + R), φ t * ENNReal.ofReal (c * p t) := by
  set T := Icc (m - R) (m + R)
  set K : ℝ × ℝ → ℝ≥0∞ := {z : ℝ × ℝ | z.2 ∈ uIoc m z.1}.indicator
    fun z ↦ φ z.2 * ENNReal.ofReal (p z.1)
  have hK : Measurable K := ((hφ.comp measurable_snd).mul
    (hpm.ennreal_ofReal.comp measurable_fst)).indicator (measurableSet_mem_uIoc m)
  have hmT : m ∈ T := ⟨by linarith, by linarith⟩
  have hin : ∀ t, ∫⁻ x in T, K (x, t) ≤ T.indicator (fun t ↦ φ t * ENNReal.ofReal (c * p t)) t := by
    intro t
    have e : ∀ x, K (x, t) = {x | t ∈ uIoc m x}.indicator
        (fun x ↦ φ t * ENNReal.ofReal (p x)) x := fun x ↦ by
      by_cases hx : t ∈ uIoc m x <;> simp [K, hx]
    simp_rw [e]
    rw [setLIntegral_indicator (measurableSet_setOf_mem_uIoc m t)]
    by_cases htT : t ∈ T
    · rw [indicator_of_mem htT]
      calc ∫⁻ x in {x | t ∈ uIoc m x} ∩ T, φ t * ENNReal.ofReal (p x)
          ≤ ∫⁻ x in {x | t ∈ uIoc m x}, φ t * ENNReal.ofReal (p x) :=
            lintegral_mono_set inter_subset_left
        _ = φ t * ∫⁻ x in {x | t ∈ uIoc m x}, ENNReal.ofReal (p x) :=
            lintegral_const_mul _ hpm.ennreal_ofReal
        _ ≤ φ t * ENNReal.ofReal (c * p t) := by gcongr; exact hhaz t
    · have : {x | t ∈ uIoc m x} ∩ T = ∅ := eq_empty_of_forall_notMem fun x ⟨hx, hxT⟩ ↦
        htT (uIcc_subset_Icc hmT hxT (uIoc_subset_uIcc hx))
      rw [this, Measure.restrict_empty, lintegral_zero_measure]
      exact zero_le
  calc ∫⁻ x in T, (∫⁻ t in uIoc m x, φ t) * ENNReal.ofReal (p x)
      = ∫⁻ x in T, ∫⁻ t, K (x, t) := by
        refine lintegral_congr fun x ↦ ?_
        rw [← lintegral_indicator measurableSet_uIoc,
          ← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
        refine lintegral_congr fun t ↦ ?_
        by_cases ht : t ∈ uIoc m x <;> simp [K, ht]
    _ = ∫⁻ t, ∫⁻ x in T, K (x, t) := lintegral_lintegral_swap hK.aemeasurable
    _ ≤ ∫⁻ t, T.indicator (fun t ↦ φ t * ENNReal.ofReal (c * p t)) t := lintegral_mono hin
    _ = _ := lintegral_indicator measurableSet_Icc _

/-- `2⁻¹ ENNReal.ofReal a = ENNReal.ofReal (a/2)`. -/
private lemma inv_two_mul_ofReal (a : ℝ) : 2⁻¹ * ENNReal.ofReal a = ENNReal.ofReal (a / 2) := by
  rw [ENNReal.ofReal_div_of_pos two_pos, ENNReal.ofReal_ofNat, ENNReal.div_eq_inv_mul]

/-- `2 |u| |v| c q ≤ u² q/2 + 2 c² v² q` for `q ≥ 0`. -/
private lemma ofReal_mul_ofReal_le {u v c q : ℝ} (hq : 0 ≤ q) :
    ENNReal.ofReal (2 * |u| * |v|) * ENNReal.ofReal (c * q) ≤
      2⁻¹ * ENNReal.ofReal (u ^ 2 * q) +
        ENNReal.ofReal (2 * c ^ 2) * ENNReal.ofReal (v ^ 2 * q) := by
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    inv_two_mul_ofReal, ← ENNReal.ofReal_add (div_nonneg (mul_nonneg (sq_nonneg u) hq)
      zero_le_two) (mul_nonneg (by positivity) (mul_nonneg (sq_nonneg v) hq))]
  refine ENNReal.ofReal_le_ofReal ?_
  have e : (|u| - 2 * c * |v|) ^ 2 = u ^ 2 - 4 * c * |u| * |v| + 4 * c ^ 2 * v ^ 2 := by
    rw [sub_sq, mul_pow, mul_pow, sq_abs, sq_abs]
    ring
  have h := mul_nonneg (sq_nonneg (|u| - 2 * c * |v|)) hq
  rw [e] at h
  nlinarith

/-- The Poincaré inequality on `T = [m - R, m + R]` from the hazard bound
`∫_{{x | t ∈ Ι m x}} p ≤ c p(t)`. -/
private lemma lintegral_Icc_sq_sub_mul_le (hp0 : ∀ x, 0 ≤ p x) (hpm : Measurable p)
    (hfin : ∫⁻ x, ENNReal.ofReal (p x) ≠ ∞) {m c : ℝ}
    (hhaz : ∀ t, ∫⁻ x in {x | t ∈ uIoc m x}, ENNReal.ofReal (p x) ≤ ENNReal.ofReal (c * p t))
    {g g' : ℝ → ℝ} (hg : ∀ x, HasDerivAt g (g' x) x) (hg' : Continuous g') {R : ℝ}
    (hR : 0 ≤ R) :
    ∫⁻ x in Icc (m - R) (m + R), ENNReal.ofReal ((g x - g m) ^ 2 * p x) ≤
      ENNReal.ofReal (4 * c ^ 2) * ∫⁻ x, ENNReal.ofReal (g' x ^ 2 * p x) := by
  have hc : Continuous g := continuous_iff_continuousAt.2 fun x ↦ (hg x).continuousAt
  set T := Icc (m - R) (m + R)
  set I := ∫⁻ x in T, ENNReal.ofReal ((g x - g m) ^ 2 * p x)
  set E := ∫⁻ x, ENNReal.ofReal (g' x ^ 2 * p x)
  have hφ : Measurable fun t ↦ ENNReal.ofReal (2 * |g t - g m| * |g' t|) :=
    (by fun_prop : Continuous fun t ↦ 2 * |g t - g m| * |g' t|).measurable.ennreal_ofReal
  have hm1 : Measurable fun t ↦ ENNReal.ofReal ((g t - g m) ^ 2 * p t) :=
    (((hc.sub continuous_const).pow 2).measurable.mul hpm).ennreal_ofReal
  have hm2 : Measurable fun t ↦ ENNReal.ofReal (g' t ^ 2 * p t) :=
    ((hg'.pow 2).measurable.mul hpm).ennreal_ofReal
  have h1 : I ≤ 2⁻¹ * I + ENNReal.ofReal (2 * c ^ 2) * E := by
    calc I ≤ ∫⁻ x in T, (∫⁻ t in uIoc m x, ENNReal.ofReal (2 * |g t - g m| * |g' t|)) *
          ENNReal.ofReal (p x) := by
          refine setLIntegral_mono' measurableSet_Icc fun x _ ↦ ?_
          rw [ENNReal.ofReal_mul (sq_nonneg _)]
          gcongr
          exact ofReal_sq_sub_le hg hg' m x
      _ ≤ ∫⁻ t in T, ENNReal.ofReal (2 * |g t - g m| * |g' t|) * ENNReal.ofReal (c * p t) :=
          lintegral_uIoc_mul_le hpm hR hhaz hφ
      _ ≤ ∫⁻ t in T, (2⁻¹ * ENNReal.ofReal ((g t - g m) ^ 2 * p t) +
          ENNReal.ofReal (2 * c ^ 2) * ENNReal.ofReal (g' t ^ 2 * p t)) :=
          setLIntegral_mono' measurableSet_Icc fun t _ ↦ ofReal_mul_ofReal_le (hp0 t)
      _ = 2⁻¹ * I + ENNReal.ofReal (2 * c ^ 2) * ∫⁻ t in T, ENNReal.ofReal (g' t ^ 2 * p t) := by
          rw [lintegral_add_left (hm1.const_mul _), lintegral_const_mul _ hm1,
            lintegral_const_mul _ hm2]
      _ ≤ 2⁻¹ * I + ENNReal.ofReal (2 * c ^ 2) * E := by
          gcongr
          exact setLIntegral_le_lintegral _ _
  have hI : I ≠ ∞ := by
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := T)
      (f := fun x ↦ (g x - g m) ^ 2) (by fun_prop)
    refine ne_top_of_le_ne_top (b := ENNReal.ofReal C * ∫⁻ x, ENNReal.ofReal (p x))
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin) ?_
    calc I ≤ ∫⁻ x in T, ENNReal.ofReal C * ENNReal.ofReal (p x) :=
          setLIntegral_mono' measurableSet_Icc fun x hx ↦ by
            rw [← ENNReal.ofReal_mul' (hp0 x)]
            refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ (hp0 x))
            have h := hC x hx
            rwa [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)] at h
      _ = ENNReal.ofReal C * ∫⁻ x in T, ENNReal.ofReal (p x) :=
          lintegral_const_mul _ hpm.ennreal_ofReal
      _ ≤ ENNReal.ofReal C * ∫⁻ x, ENNReal.ofReal (p x) :=
          mul_le_mul_right (setLIntegral_le_lintegral _ _) _
  have h2 : 2⁻¹ * I ≤ ENNReal.ofReal (2 * c ^ 2) * E := by
    refine ENNReal.le_of_add_le_add_left
      (ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 two_ne_zero) hI) ?_
    calc 2⁻¹ * I + 2⁻¹ * I = I := by rw [← add_mul, ENNReal.inv_two_add_inv_two, one_mul]
      _ ≤ _ := h1
  calc I = 2 * (2⁻¹ * I) := by rw [mul_comm 2⁻¹, two_mul_mul_inv_two]
    _ ≤ 2 * (ENNReal.ofReal (2 * c ^ 2) * E) := by gcongr
    _ = _ := by rw [← mul_assoc, ← ofReal_two_mul, show 2 * (2 * c ^ 2) = 4 * c ^ 2 by ring]

/-- The Poincaré inequality from the hazard bound `∫_{{x | t ∈ Ι m x}} p ≤ c p(t)`:
`∫ (g - g(m))² p ≤ 4 c² ∫ g'² p`. -/
private lemma lintegral_sq_sub_mul_le (hp0 : ∀ x, 0 ≤ p x) (hpm : Measurable p)
    (hfin : ∫⁻ x, ENNReal.ofReal (p x) ≠ ∞) {m c : ℝ}
    (hhaz : ∀ t, ∫⁻ x in {x | t ∈ uIoc m x}, ENNReal.ofReal (p x) ≤ ENNReal.ofReal (c * p t))
    {g g' : ℝ → ℝ} (hg : ∀ x, HasDerivAt g (g' x) x) (hg' : Continuous g') :
    ∫⁻ x, ENNReal.ofReal ((g x - g m) ^ 2 * p x) ≤
      ENNReal.ofReal (4 * c ^ 2) * ∫⁻ x, ENNReal.ofReal (g' x ^ 2 * p x) := by
  set F : ℝ → ℝ≥0∞ := fun x ↦ ENNReal.ofReal ((g x - g m) ^ 2 * p x)
  have hU : (⋃ n : ℕ, Icc (m - n) (m + n)) = univ := by
    refine eq_univ_of_forall fun x ↦ mem_iUnion.2 ?_
    obtain ⟨n, hn⟩ := exists_nat_ge |x - m|
    have h := abs_le.1 hn
    exact ⟨n, by linarith [h.1], by linarith [h.2]⟩
  have hmono : Monotone fun n : ℕ ↦ Icc (m - n) (m + n) := fun a b hab ↦ by
    have : (a : ℝ) ≤ b := Nat.cast_le.2 hab
    exact Icc_subset_Icc (by linarith) (by linarith)
  calc ∫⁻ x, F x = volume.withDensity F univ := by
        rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    _ = ⨆ n : ℕ, volume.withDensity F (Icc (m - n) (m + n)) := by
        rw [← hU, hmono.measure_iUnion]
    _ ≤ _ := iSup_le fun n ↦ by
        rw [withDensity_apply _ measurableSet_Icc]
        exact lintegral_Icc_sq_sub_mul_le hp0 hpm hfin hhaz hg hg' (Nat.cast_nonneg n)

/-! ### The Poincaré inequality -/

/-- **The Poincaré inequality about the median**: for a log-concave law `ν` of mean zero and
variance one with median `m` and `g` with a continuous derivative `g'` on `ℝ`,
`∫ (g - g(m))² dν ≤ (1024/9) ∫ g'² dν`. -/
theorem lintegral_sq_sub_le_of_median [IsProbabilityMeasure ν] (hp : IsLogConcave p)
    (hν : ν = volume.withDensity fun x ↦ ENNReal.ofReal (p x)) (hmean : ∫ x, x ∂ν = 0)
    (hvar : variance id ν = 1) {m : ℝ} (hm : ν (Iic m) = 2⁻¹) {g g' : ℝ → ℝ}
    (hg : ∀ x, HasDerivAt g (g' x) x) (hg' : Continuous g') :
    ∫⁻ x, ENNReal.ofReal ((g x - g m) ^ 2) ∂ν ≤
      ENNReal.ofReal (1024 / 9) * ∫⁻ x, ENNReal.ofReal (g' x ^ 2) ∂ν := by
  have hc : Continuous g := continuous_iff_continuousAt.2 fun x ↦ (hg x).continuousAt
  have hpm := hp.measurable
  have hpos := three_div_thirtyTwo_le_of_median hp hν hmean hvar hm
  have h2 : 0 < 2 * p m := by linarith
  have key : ∀ t, ∀ S : Set ℝ, MeasurableSet S →
      ENNReal.ofReal (2 * p m) * ν S ≤ ENNReal.ofReal (p t) →
      ∫⁻ x in S, ENNReal.ofReal (p x) ≤ ENNReal.ofReal (1 / (2 * p m) * p t) := by
    intro t S hS h
    rw [← withDensity_apply _ hS, ← hν, one_div_mul_eq_div, ENNReal.ofReal_div_of_pos h2,
      ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.2 h2).ne')
        (Or.inl ENNReal.ofReal_ne_top), mul_comm]
    exact h
  have hhaz : ∀ t, ∫⁻ x in {x | t ∈ uIoc m x}, ENNReal.ofReal (p x) ≤
      ENNReal.ofReal (1 / (2 * p m) * p t) := fun t ↦ by
    rcases lt_or_ge m t with h | h
    · rw [setOf_mem_uIoc_of_lt h]
      exact key t _ measurableSet_Ici (ofReal_mul_measure_Ici_le_of_median hp hν hm h.le)
    · rw [setOf_mem_uIoc_of_le h]
      exact key t _ measurableSet_Iio (ofReal_mul_measure_Iio_le_of_median hp hν hm h)
  have hfin : ∫⁻ x, ENNReal.ofReal (p x) ≠ ∞ := by
    rw [lintegral_eq_one_of_eq_withDensity hν]
    exact ENNReal.one_ne_top
  have h := lintegral_sq_sub_mul_le hp.nonneg hpm hfin hhaz hg hg'
  have hcst : 4 * (1 / (2 * p m)) ^ 2 ≤ 1024 / 9 := by
    have e : 4 * (1 / (2 * p m)) ^ 2 = 1 / p m ^ 2 := by
      field_simp
      ring
    rw [e, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have hm1 : Measurable fun x ↦ ENNReal.ofReal ((g x - g m) ^ 2) := by fun_prop
  have hm2 : Measurable fun x ↦ ENNReal.ofReal (g' x ^ 2) := by fun_prop
  rw [hν, lintegral_withDensity_eq_lintegral_mul _ hpm.ennreal_ofReal hm1,
    lintegral_withDensity_eq_lintegral_mul _ hpm.ennreal_ofReal hm2]
  simp only [Pi.mul_apply, ← ENNReal.ofReal_mul (hp.nonneg _), mul_comm (p _)]
  exact h.trans (by gcongr)

/-- The energy `∫ g'² dν` as a finite lintegral. -/
private lemma lintegral_ofReal_sq_ne_top {g' : ℝ → ℝ}
    (henergy : Integrable (fun x ↦ g' x ^ 2) ν) :
    ∫⁻ x, ENNReal.ofReal (g' x ^ 2) ∂ν ≠ ∞ :=
  ((hasFiniteIntegral_iff_ofReal (ae_of_all _ fun x ↦ sq_nonneg (g' x))).1 henergy.2).ne

/-- **The Poincaré inequality**: for a log-concave law `ν` of mean zero and variance one and `g`
with a continuous derivative `g'` on `ℝ` of finite energy `∫ g'² dν < ∞`,
`Var_ν g ≤ (1024/9) ∫ g'² dν`. -/
theorem variance_le_of_hasDerivAt [IsProbabilityMeasure ν] (hp : IsLogConcave p)
    (hν : ν = volume.withDensity fun x ↦ ENNReal.ofReal (p x)) (hmean : ∫ x, x ∂ν = 0)
    (hvar : variance id ν = 1) {g g' : ℝ → ℝ} (hg : ∀ x, HasDerivAt g (g' x) x)
    (hg' : Continuous g') (henergy : Integrable (fun x ↦ g' x ^ 2) ν) :
    variance g ν ≤ 1024 / 9 * ∫ x, g' x ^ 2 ∂ν := by
  have : NullSingletonClass ν := ⟨measure_singleton_eq_zero hν⟩
  obtain ⟨m, hm⟩ := exists_measure_Iic_eq_inv_two (ν := ν)
  have hc : Continuous g := continuous_iff_continuousAt.2 fun x ↦ (hg x).continuousAt
  have h := lintegral_sq_sub_le_of_median hp hν hmean hvar hm hg hg'
  calc variance g ν = variance (fun x ↦ g x - g m) ν :=
        (variance_sub_const hc.aestronglyMeasurable _).symm
    _ ≤ ∫ x, (g x - g m) ^ 2 ∂ν :=
        (variance_le_expectation_sq (by fun_prop)).trans_eq (by simp only [Pi.pow_apply])
    _ = (∫⁻ x, ENNReal.ofReal ((g x - g m) ^ 2) ∂ν).toReal :=
        integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ sq_nonneg _) (by fun_prop)
    _ ≤ (ENNReal.ofReal (1024 / 9) * ∫⁻ x, ENNReal.ofReal (g' x ^ 2) ∂ν).toReal :=
        ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
          (lintegral_ofReal_sq_ne_top henergy)) h
    _ = 1024 / 9 * ∫ x, g' x ^ 2 ∂ν := by
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num),
          integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ sq_nonneg _)
            (hg'.pow 2).aestronglyMeasurable]

end IsLogConcave
