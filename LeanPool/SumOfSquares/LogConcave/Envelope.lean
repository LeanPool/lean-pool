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

public import LeanPool.SumOfSquares.LogConcave.Marginal

/-!
# An exponential envelope for log-concave densities

* **The envelope** (`IsLogConcave.le_three_mul_exp`): a log-concave probability density `p` on `ℝ`
  with mean zero and variance one has `p(t) ≤ 3 e^{-|t|/32}` for every `t`. So its law is at most
  `3` times the measure `e^{-|t|/32} dt` (`IsLogConcave.withDensity_le_three_smul_withDensity_exp`).
* **Projections**
  (`ProbabilityTheory.IsSmoothLogConcave.map_le_three_smul_withDensity_exp`): for an isotropic
  smooth log-concave law `μ` on `ℝ^ι`, a standard Gaussian `G` independent of `X ∼ μ`, and
  `‖θ‖ ≤ 1`, the law of `⟨θ, X⟩ + √(1 - ‖θ‖²) G` is at most `3` times `e^{-|t|/32} dt`.

On the way, by Chebyshev: a density `p` of a law of mean zero and variance one with `p ≤ c` on
`[-2, 2]` has `c ≥ 3/16` (`ProbabilityTheory.three_div_sixteen_le_of_forall_le`).

**Proof sketch.** Let `X ∼ p`. The peak bound gives `p ≤ √2` (`IsLogConcave.le_sqrt_two`), and
Chebyshev, `P(|X| ≤ 2) ≥ 3/4`, gives a point `|b| ≤ 2` with `p(b) ≥ 1/6`. Since `∫ p = 1`, `p`
cannot exceed `p(b)/2 ≥ 1/12` on all of `(b, b + 13]`, so `p(b + u) ≤ p(b)/2` for some
`u ∈ (0, 13]`. Log-concavity gives `p(b + u + w) p(b) ≤ p(b + u) p(b + w)` for `w ≥ 0`, hence
`p(b + w + u) ≤ p(b + w)/2` and by induction `p(b + n u + s) ≤ 2^{-n} √2` for `s ≥ 0`. For `t ≥ b`
take `n = ⌊(t - b)/u⌋`: then `t ≤ 13 n + 15` and, as `e^{-13/32} ≥ 1/2`,
`p(t) ≤ 2^{-n} √2 ≤ 3 e^{-(13 n + 15)/32} ≤ 3 e^{-t/32}`; for `t < b ≤ 2`,
`p(t) ≤ √2 ≤ 3 e^{-t/32}`. The same argument for `x ↦ p(-x)` bounds the left tail. Projections:
the law has a log-concave density (`ProbabilityTheory.IsSmoothLogConcave.exists_isLogConcave_map`),
mean `⟨θ, E X⟩ + √(1 - ‖θ‖²) E G = 0`, and variance `‖θ‖² + (1 - ‖θ‖²) = 1` by isotropy and
independence.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped RealInnerProductSpace ENNReal

namespace ProbabilityTheory

/-- **Chebyshev on `[-2, 2]`**: if a law `ν = p(x) dx` of mean zero and variance one has `p ≤ c`
on `[-2, 2]`, then `c ≥ 3/16`. -/
theorem three_div_sixteen_le_of_forall_le {p : ℝ → ℝ} {ν : Measure ℝ}
    (hν : ν = volume.withDensity fun x ↦ ENNReal.ofReal (p x)) [IsProbabilityMeasure ν]
    (hmean : ∫ x, x ∂ν = 0) (hvar : variance id ν = 1) {c : ℝ}
    (hc : ∀ x ∈ Icc (-2) 2, p x ≤ c) : 3 / 16 ≤ c := by
  have hL : MemLp id 2 ν :=
    memLp_two_of_variance_ne_zero aestronglyMeasurable_id (by rw [hvar]; exact one_ne_zero)
  have h1 : ν (Icc (-2) 2)ᶜ ≤ ENNReal.ofReal (1 / 4) := by
    refine (measure_mono fun x hx ↦ ?_).trans
      ((meas_ge_le_variance_div_sq hL (c := 2) (by norm_num)).trans_eq ?_)
    · have : ¬ |x| ≤ 2 := fun h' ↦ hx (abs_le.1 h')
      simp only [mem_ofPred_eq, id_eq]
      change 2 ≤ |x - ∫ x, x ∂ν|
      rw [hmean, sub_zero]
      linarith
    · rw [hvar]
      norm_num
  have h2 : ν (Icc (-2) 2) ≤ ENNReal.ofReal c * ENNReal.ofReal 4 := by
    rw [hν, withDensity_apply _ measurableSet_Icc]
    calc ∫⁻ x in Icc (-2) 2, ENNReal.ofReal (p x)
        ≤ ∫⁻ _ in Icc (-2 : ℝ) 2, ENNReal.ofReal c :=
          setLIntegral_mono measurable_const fun x hx ↦ ENNReal.ofReal_le_ofReal (hc x hx)
      _ = _ := by
          rw [setLIntegral_const, Real.volume_Icc]
          norm_num
  have h3 := measure_add_measure_compl (μ := ν) (measurableSet_Icc (a := (-2 : ℝ)) (b := 2))
  rw [measure_univ] at h3
  have h4 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal c * ENNReal.ofReal 4 + ENNReal.ofReal (1 / 4) := by
    rw [← h3]
    exact add_le_add h2 h1
  rcases lt_or_ge c 0 with hc0 | hc0
  · rw [ENNReal.ofReal_of_nonpos hc0.le, zero_mul, zero_add, ENNReal.one_le_ofReal] at h4
    norm_num at h4
  · rw [← ENNReal.ofReal_mul hc0, ← ENNReal.ofReal_add (by positivity) (by norm_num),
      ENNReal.one_le_ofReal] at h4
    linarith

end ProbabilityTheory

namespace IsLogConcave

variable {p : ℝ → ℝ} {ν : Measure ℝ}

/-! ### One-sided exponential decay -/

/-- If `p(b) ≥ 1/6` and `∫ p ≤ 1`, then `p(b + u) ≤ p(b)/2` for some `u ∈ (0, 13]`. -/
private lemma exists_le_half (hmass : ∫⁻ x, ENNReal.ofReal (p x) ≤ 1) {b : ℝ}
    (hb : 1 / 6 ≤ p b) : ∃ u, 0 < u ∧ u ≤ 13 ∧ p (b + u) ≤ p b / 2 := by
  by_contra! h
  have h1 : ENNReal.ofReal (1 / 12) * ENNReal.ofReal 13 ≤ ∫⁻ x, ENNReal.ofReal (p x) := by
    calc ENNReal.ofReal (1 / 12) * ENNReal.ofReal 13
        = ∫⁻ _ in Ioc b (b + 13), ENNReal.ofReal (1 / 12) := by
          rw [setLIntegral_const, Real.volume_Ioc, add_sub_cancel_left]
      _ ≤ ∫⁻ x in Ioc b (b + 13), ENNReal.ofReal (p x) := by
          refine setLIntegral_mono' measurableSet_Ioc fun x hx ↦ ENNReal.ofReal_le_ofReal ?_
          have := h (x - b) (by linarith [hx.1]) (by linarith [hx.2])
          rw [add_sub_cancel] at this
          linarith
      _ ≤ _ := setLIntegral_le_lintegral _ _
  rw [← ENNReal.ofReal_mul (by norm_num)] at h1
  have := h1.trans hmass
  rw [ENNReal.ofReal_le_one] at this
  norm_num at this

/-- Halving: if `p(b + u) ≤ p(b)/2`, then `p(b + n u + s) ≤ 2^{-n} √2` for `s ≥ 0`. -/
private lemma le_half_pow (hp : IsLogConcave p) (hpeak : ∀ x, p x ≤ √2) {b u : ℝ}
    (hb : 0 < p b) (hu : 0 ≤ u) (hpu : p (b + u) ≤ p b / 2) (n : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    p (b + n * u + s) ≤ (1 / 2) ^ n * √2 := by
  induction n with
  | zero => simpa using hpeak (b + s)
  | succ n ih =>
    have h := hp.apply_add_add_mul_le b hu (w := n * u + s) (by positivity)
    rw [show b + (n * u + s) = b + n * u + s by ring] at h
    rw [show b + ((n + 1 : ℕ) : ℝ) * u + s = b + u + (n * u + s) by push_cast; ring]
    have h3 : p b * p (b + u + (n * u + s)) ≤ p b * ((1 / 2) ^ (n + 1) * √2) := by
      calc _ = p (b + u + (n * u + s)) * p b := mul_comm _ _
        _ ≤ p (b + u) * p (b + n * u + s) := h
        _ ≤ p b / 2 * ((1 / 2) ^ n * √2) := mul_le_mul hpu ih (hp.nonneg _) (by positivity)
        _ = _ := by ring
    exact le_of_mul_le_mul_left h3 hb

/-- The right-tail envelope `p(t) ≤ 3 e^{-t/32}`, given `∫ p ≤ 1`, `p ≤ √2`, and `p(b) ≥ 1/6` for
some `b ≤ 2`. -/
private lemma le_three_mul_exp_right (hp : IsLogConcave p)
    (hmass : ∫⁻ x, ENNReal.ofReal (p x) ≤ 1) (hpeak : ∀ x, p x ≤ √2) {b : ℝ} (hb : b ≤ 2)
    (hpb : 1 / 6 ≤ p b) (t : ℝ) : p t ≤ 3 * Real.exp (-t / 32) := by
  have hs2 : √2 ≤ 3 / 2 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  rcases lt_or_ge t b with htb | htb
  · have h1 := Real.add_one_le_exp (-t / 32)
    linarith [hpeak t]
  obtain ⟨u, hu, hu13, hpu⟩ := exists_le_half hmass hpb
  set n := ⌊(t - b) / u⌋₊
  have hn1 : (n : ℝ) ≤ (t - b) / u := Nat.floor_le (div_nonneg (by linarith) hu.le)
  have hn2 : (t - b) / u < n + 1 := Nat.lt_floor_add_one _
  rw [le_div_iff₀ hu] at hn1
  rw [div_lt_iff₀ hu] at hn2
  have key := le_half_pow hp hpeak (by linarith) hu.le hpu n (s := t - b - n * u)
    (by linarith)
  rw [show b + n * u + (t - b - n * u) = t by ring] at key
  have ht' : t ≤ 13 * n + 15 := by nlinarith
  have he1 : 1 / 2 ≤ Real.exp (-13 / 32) := by linarith [Real.add_one_le_exp (-13 / 32)]
  have he2 : √2 ≤ 3 * Real.exp (-15 / 32) := by linarith [Real.add_one_le_exp (-15 / 32)]
  calc p t ≤ (1 / 2) ^ n * √2 := key
    _ ≤ Real.exp (-13 / 32) ^ n * (3 * Real.exp (-15 / 32)) := by gcongr
    _ = 3 * Real.exp (-(13 * n + 15) / 32) := by
        rw [← Real.exp_natCast_mul, mul_left_comm, ← Real.exp_add]
        ring_nf
    _ ≤ 3 * Real.exp (-t / 32) := by gcongr

/-- A density of mean zero and variance one is at least `1/6` somewhere on `[-2, 2]`. -/
private lemma exists_abs_le_two (hν : ν = volume.withDensity fun x ↦ ENNReal.ofReal (p x))
    [IsProbabilityMeasure ν] (hmean : ∫ x, x ∂ν = 0) (hvar : variance id ν = 1) :
    ∃ b, |b| ≤ 2 ∧ 1 / 6 ≤ p b := by
  by_contra! h
  have := three_div_sixteen_le_of_forall_le hν hmean hvar fun x hx ↦ (h x (abs_le.2 hx)).le
  norm_num at this

/-! ### The envelope -/

/-- **The envelope**: a log-concave probability density of mean zero and variance one on `ℝ` is
at most `3 e^{-|t|/32}`. -/
theorem le_three_mul_exp (hp : IsLogConcave p)
    (hν : ν = volume.withDensity fun x ↦ ENNReal.ofReal (p x)) [IsProbabilityMeasure ν]
    (hmean : ∫ x, x ∂ν = 0) (hvar : variance id ν = 1) (t : ℝ) :
    p t ≤ 3 * Real.exp (-|t| / 32) := by
  have hpeak := le_sqrt_two hp hν hvar
  have hmass : ∫⁻ x, ENNReal.ofReal (p x) ≤ 1 := (lintegral_eq_one_of_eq_withDensity hν).le
  obtain ⟨b, hb, hpb⟩ := exists_abs_le_two hν hmean hvar
  rcases le_total 0 t with ht | ht
  · rw [abs_of_nonneg ht]
    exact le_three_mul_exp_right hp hmass hpeak (abs_le.1 hb).2 hpb t
  · have hqmass : ∫⁻ x, ENNReal.ofReal (p (-x)) ≤ 1 := by
      rwa [lintegral_neg_eq_self (fun x ↦ ENNReal.ofReal (p x))]
    have hneg : IsLogConcave fun x ↦ p (-x) := by
      simpa [Function.comp_def] using
        hp.comp_affineMap (-LinearMap.id (R := ℝ) (M := ℝ)).toAffineMap
    have := le_three_mul_exp_right hneg hqmass (fun x ↦ hpeak _) (b := -b)
      (by linarith [(abs_le.1 hb).1]) (by simpa using hpb) (-t)
    rw [abs_of_nonpos ht]
    simpa using this

/-- A log-concave law of mean zero and variance one on `ℝ` is at most `3` times the measure
`e^{-|t|/32} dt`. -/
theorem withDensity_le_three_smul_withDensity_exp (hp : IsLogConcave p)
    (hν : ν = volume.withDensity fun x ↦ ENNReal.ofReal (p x)) [IsProbabilityMeasure ν]
    (hmean : ∫ x, x ∂ν = 0) (hvar : variance id ν = 1) :
    ν ≤ ENNReal.ofReal 3 • volume.withDensity fun t ↦ ENNReal.ofReal (Real.exp (-|t| / 32)) := by
  have h := le_three_mul_exp hp hν hmean hvar
  rw [hν, ← withDensity_smul _ (by fun_prop)]
  refine withDensity_mono (ae_of_all _ fun x ↦ ?_)
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [← ENNReal.ofReal_mul (by norm_num)]
  exact ENNReal.ofReal_le_ofReal (h x)

end IsLogConcave

namespace ProbabilityTheory.IsSmoothLogConcave

variable {ι : Type*} [Fintype ι] {μ : Measure (EuclideanSpace ℝ ι)}
  {V : EuclideanSpace ℝ ι → ℝ} {κ Λ : ℝ}

/-- **Projections**: for isotropic `μ` and `‖θ‖ ≤ 1`, the law of `⟨θ, X⟩ + √(1 - ‖θ‖²) G` is at
most `3` times the measure `e^{-|t|/32} dt`. -/
theorem map_le_three_smul_withDensity_exp (hμ : IsSmoothLogConcave μ V κ Λ)
    (hiso : IsIsotropic μ) {θ : EuclideanSpace ℝ ι} (hθ : ‖θ‖ ≤ 1) :
    (μ.prod (gaussianReal 0 1)).map (fun z ↦ ⟪θ, z.1⟫ + √(1 - ‖θ‖ ^ 2) * z.2) ≤
      ENNReal.ofReal 3 • volume.withDensity fun t ↦ ENNReal.ofReal (Real.exp (-|t| / 32)) := by
  have := hμ.isProbabilityMeasure
  have hθc : θ ≠ 0 ∨ √(1 - ‖θ‖ ^ 2) ≠ 0 := by
    by_cases h : θ = 0
    · exact Or.inr (by simp [h])
    · exact Or.inl h
  obtain ⟨p, hp, hlaw⟩ := exists_isLogConcave_map hμ θ _ hθc
  have : IsProbabilityMeasure ((μ.prod (gaussianReal 0 1)).map
      (fun z ↦ ⟪θ, z.1⟫ + √(1 - ‖θ‖ ^ 2) * z.2)) := inferInstance
  refine hp.withDensity_le_three_smul_withDensity_exp hlaw ?_ (variance_map_eq_one hμ hiso hθ)
  rw [integral_id_map_prod_gaussianReal (hiso.integrable_inner θ)]
  exact hiso.integral_inner_eq_zero θ

end ProbabilityTheory.IsSmoothLogConcave
