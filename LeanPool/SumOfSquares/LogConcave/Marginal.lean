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

public import LeanPool.SumOfSquares.LogConcave
public import LeanPool.SumOfSquares.LogConcave.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Projections of log-concave laws and their density cap

Let `G` be a standard Gaussian independent of `X ∼ μ`.

* **Log-concave projections** (`IsLogConcave.exists_isLogConcave_map_prod_gaussianReal`): if a
  probability measure `μ` on a finite-dimensional space `E` has a measurable log-concave density
  with respect to an additive Haar measure, then for a linear form `ℓ` and `c` with `(ℓ, c) ≠ 0`
  the law of `ℓ(X) + c G` has a log-concave density on `ℝ`. In particular, for a smooth
  log-concave law `μ` on `ℝ^ι` and `(θ, c) ≠ 0`, the law of `⟨θ, X⟩ + c G` has a log-concave
  density (`ProbabilityTheory.IsSmoothLogConcave.exists_isLogConcave_map`).
* **Mean and variance** (`ProbabilityTheory.integral_id_map_prod_gaussianReal`,
  `ProbabilityTheory.variance_id_map_prod_gaussianReal`): `f(X) + c G` has mean `E f(X)` and
  variance `Var f(X) + c²`. For isotropic smooth log-concave `μ` and `‖θ‖ ≤ 1`,
  `Z_θ = ⟨θ, X⟩ + √(1 - ‖θ‖²) G` has variance one
  (`ProbabilityTheory.IsSmoothLogConcave.variance_map_eq_one`).
* **The density cap** (`ProbabilityTheory.IsSmoothLogConcave.map_le_sqrt_two_smul_volume`): for
  such `μ` and `θ`, the law of `Z_θ` is at most `√2` times Lebesgue measure.

**Proof sketch.** `(X, G)` has the log-concave density `Φ(x, g) = ρ(x) φ(g)` on `E × ℝ`. Pick `u`
with `ℓ(u) ≠ c` (`u = 0` if `c ≠ 0`); then `P(x, g) = (x + (g - L) u, L)` with `L = ℓ(x) + c g`
is a linear automorphism of `E × ℝ`, so by a linear change of variables and Tonelli the law of
`L` has the density `M(s) = |det P|⁻¹ ∫ Φ(P⁻¹(w, s)) dw`. Prékopa–Leindler on `E`
(`IsLogConcave.lintegral_rpow_mul_lintegral_rpow_le`), applied to slices of the log-concave
`Φ ∘ P⁻¹`, gives `M((1 - b) s₁ + b s₂) ≥ M(s₁)^{1-b} M(s₂)^b`; since `∫ M = 1`, `M` is finite
everywhere (an infinite value would spread over a segment), hence a log-concave density. A smooth
log-concave law has the log-concave density `e^{-V}/∫ e^{-V}`, and `ℓ = ⟨θ, ·⟩`. The mean and
variance are those of a sum of independent terms; by isotropy `Var ⟨θ, X⟩ = ‖θ‖²`, so `Z_θ` has
variance `‖θ‖² + (1 - ‖θ‖²) = 1`, and the peak bound
(`IsLogConcave.withDensity_le_sqrt_two_smul_volume`) gives the cap.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace ENNReal

/-! ### Log-concave projections -/

namespace IsLogConcave

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ₀ : Measure E} [μ₀.IsAddHaarMeasure]

/-- A log-concave function on `ℝ` with values in `[0, ∞]` and positive finite integral is
finite. -/
private lemma ne_top_of_lintegral {M : ℝ → ℝ≥0∞}
    (hM : ∀ s₁ s₂ b : ℝ, 0 ≤ b → b ≤ 1 → M s₁ ^ (1 - b) * M s₂ ^ b ≤ M ((1 - b) * s₁ + b * s₂))
    (h0 : ∫⁻ s, M s ≠ 0) (htop : ∫⁻ s, M s ≠ ∞) (s₀ : ℝ) : M s₀ ≠ ∞ := by
  intro hs₀
  obtain ⟨s₁, hne, hs₁⟩ : ∃ s₁, s₁ ≠ s₀ ∧ M s₁ ≠ 0 := by
    by_contra! h
    refine h0 ((lintegral_congr_ae ?_).trans lintegral_zero)
    rw [Filter.EventuallyEq, ae_iff]
    refine measure_mono_null (fun s hs ↦ ?_) (measure_singleton s₀)
    by_contra hs'
    exact hs (h s hs')
  have hI : ∀ s ∈ Set.Ioo (min s₀ s₁) (max s₀ s₁), M s = ∞ := by
    intro s ⟨hs, hs'⟩
    have hd : s₁ - s₀ ≠ 0 := sub_ne_zero.2 hne
    set b := (s - s₀) / (s₁ - s₀)
    have hb : 0 < b ∧ b < 1 := by
      rcases lt_or_gt_of_ne hne with h | h
      · rw [min_eq_right h.le] at hs
        rw [max_eq_left h.le] at hs'
        exact ⟨div_pos_of_neg_of_neg (by linarith) (by linarith),
          (div_lt_one_of_neg (by linarith)).2 (by linarith)⟩
      · rw [min_eq_left h.le] at hs
        rw [max_eq_right h.le] at hs'
        exact ⟨div_pos (by linarith) (by linarith), (div_lt_one (by linarith)).2 (by linarith)⟩
    have hs_eq : (1 - b) * s₀ + b * s₁ = s := by
      simp only [b]
      field_simp
      ring
    have := hM s₀ s₁ b hb.1.le hb.2.le
    rw [hs_eq, hs₀, ENNReal.top_rpow_of_pos (by linarith), ENNReal.top_mul] at this
    · exact top_le_iff.1 this
    · exact (ENNReal.rpow_pos_of_nonneg (pos_iff_ne_zero.2 hs₁) hb.1.le).ne'
  have hlt : min s₀ s₁ < max s₀ s₁ := min_lt_max.2 hne.symm
  refine htop (top_le_iff.1 ?_)
  calc ∞ = ∫⁻ _ in Set.Ioo (min s₀ s₁) (max s₀ s₁), ∞ := by
        rw [setLIntegral_const, Real.volume_Ioo, ENNReal.top_mul]
        exact (ENNReal.ofReal_pos.2 (sub_pos.2 hlt)).ne'
    _ = ∫⁻ s in Set.Ioo (min s₀ s₁) (max s₀ s₁), M s :=
        (setLIntegral_congr_fun measurableSet_Ioo fun s hs ↦ (hI s hs).symm)
    _ ≤ ∫⁻ s, M s := setLIntegral_le_lintegral _ _

/-- The real part of a log-concave function with values in `[0, ∞)` is log-concave. -/
private lemma isLogConcave_toReal {M : ℝ → ℝ≥0∞}
    (hM : ∀ s₁ s₂ b : ℝ, 0 ≤ b → b ≤ 1 → M s₁ ^ (1 - b) * M s₂ ^ b ≤ M ((1 - b) * s₁ + b * s₂))
    (hfin : ∀ s, M s ≠ ∞) : IsLogConcave fun s ↦ (M s).toReal where
  nonneg _ := ENNReal.toReal_nonneg
  rpow_mul_rpow_le x y a b ha hb hab := by
    obtain rfl : a = 1 - b := by linarith
    rw [ENNReal.toReal_rpow, ENNReal.toReal_rpow, ← ENNReal.toReal_mul, smul_eq_mul,
      smul_eq_mul]
    exact ENNReal.toReal_mono (hfin _) (hM x y b hb (by linarith))

/-- **Marginals**: integrating a measurable log-concave function on `E × ℝ` over `E` gives a
log-concave function with values in `[0, ∞]`. -/
private lemma lintegral_slice_rpow_le {Ψ : E × ℝ → ℝ} (hΨ : IsLogConcave Ψ)
    (hΨm : Measurable Ψ) (s₁ s₂ b : ℝ) (hb₀ : 0 ≤ b) (hb₁ : b ≤ 1) :
    (∫⁻ w, ENNReal.ofReal (Ψ (w, s₁)) ∂μ₀) ^ (1 - b) *
        (∫⁻ w, ENNReal.ofReal (Ψ (w, s₂)) ∂μ₀) ^ b ≤
      ∫⁻ w, ENNReal.ofReal (Ψ (w, (1 - b) * s₁ + b * s₂)) ∂μ₀ := by
  refine IsLogConcave.lintegral_rpow_mul_lintegral_rpow_le μ₀ (by fun_prop) (by fun_prop)
    (by fun_prop) hb₀ hb₁ fun x y ↦ ?_
  rw [ENNReal.ofReal_rpow_of_nonneg (hΨ.nonneg _) (by linarith),
    ENNReal.ofReal_rpow_of_nonneg (hΨ.nonneg _) hb₀,
    ← ENNReal.ofReal_mul (Real.rpow_nonneg (hΨ.nonneg _) _)]
  refine ENNReal.ofReal_le_ofReal ?_
  have := hΨ.rpow_mul_rpow_le (x, s₁) (y, s₂) (1 - b) b (by linarith) hb₀ (by ring)
  simpa [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] using this

/-- The standard Gaussian density is log-concave. -/
private lemma isLogConcave_gaussianPDFReal : IsLogConcave (gaussianPDFReal 0 1) := by
  have hq : ConvexOn ℝ Set.univ fun x : ℝ ↦ (1 / 2 : ℝ) • x ^ 2 :=
    (Even.convexOn_pow even_two).smul (by norm_num)
  have h := (IsLogConcave.const (E := ℝ) (by positivity : (0 : ℝ) ≤ (√(2 * Real.pi))⁻¹)).mul
    (IsLogConcave.exp_neg hq)
  convert h using 1
  funext x
  simp only [gaussianPDFReal, smul_eq_mul, NNReal.coe_one, mul_one, sub_zero]
  ring_nf

omit [MeasurableSpace E] [BorelSpace E] in
/-- A linear automorphism `P` of `E × ℝ` with last coordinate `ℓ(x) + c g`. -/
private lemma exists_linearEquiv (ℓ : E →ₗ[ℝ] ℝ) (c : ℝ) (hℓc : ℓ ≠ 0 ∨ c ≠ 0) :
    ∃ P : (E × ℝ) ≃ₗ[ℝ] (E × ℝ), ∀ z, (P z).2 = ℓ z.1 + c * z.2 := by
  obtain ⟨u, hu⟩ : ∃ u : E, c - ℓ u ≠ 0 := by
    by_cases hc : c = 0
    · obtain ⟨u, hu⟩ := DFunLike.ne_iff.1 (hℓc.resolve_right (not_not.2 hc))
      exact ⟨u, by simpa [hc] using hu⟩
    · exact ⟨0, by simpa using hc⟩
  set L : (E × ℝ) →ₗ[ℝ] ℝ := ℓ.comp (LinearMap.fst ℝ E ℝ) + c • LinearMap.snd ℝ E ℝ
  have hL : ∀ z, L z = ℓ z.1 + c * z.2 := fun z ↦ by simp [L]
  set P₀ : (E × ℝ) →ₗ[ℝ] (E × ℝ) :=
    (LinearMap.fst ℝ E ℝ + (LinearMap.snd ℝ E ℝ - L).smulRight u).prod L
  have hP₀ : ∀ z, P₀ z = (z.1 + (z.2 - (ℓ z.1 + c * z.2)) • u, ℓ z.1 + c * z.2) := fun z ↦ by
    simp [P₀, hL]
  have hinj : Function.Injective P₀ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro z hz
    rw [hP₀] at hz
    have h1 : ℓ z.1 + c * z.2 = 0 := congrArg Prod.snd hz
    have h2 : z.1 + (z.2 - (ℓ z.1 + c * z.2)) • u = 0 := congrArg Prod.fst hz
    rw [h1, sub_zero, add_eq_zero_iff_eq_neg] at h2
    rw [h2, map_neg, map_smul, smul_eq_mul] at h1
    have h3 : z.2 = 0 := by
      have : z.2 * (c - ℓ u) = 0 := by linarith
      exact (mul_eq_zero.1 this).resolve_right hu
    exact Prod.ext (by simp [h2, h3]) h3
  exact ⟨LinearEquiv.ofInjectiveEndo P₀ hinj, fun z ↦ by
    change (P₀ z).2 = _
    rw [hP₀]⟩

/-- **Change of variables**: the image of `ρ(z) dz` under the last coordinate of a linear
automorphism `P` of `E × ℝ` has the density `s ↦ |det P|⁻¹ ∫ ρ(P⁻¹(w, s)) dw`. -/
private lemma map_withDensity_eq {ρ : E × ℝ → ℝ≥0∞} (hρ : Measurable ρ)
    (P : (E × ℝ) ≃ₗ[ℝ] (E × ℝ)) :
    ((μ₀.prod volume).withDensity ρ).map (fun z ↦ (P z).2) = volume.withDensity fun s ↦
      ENNReal.ofReal |(LinearMap.det (P : (E × ℝ) →ₗ[ℝ] (E × ℝ)))⁻¹| *
        ∫⁻ w, ρ (P.symm (w, s)) ∂μ₀ := by
  set d := LinearMap.det (P : (E × ℝ) →ₗ[ℝ] (E × ℝ))
  have hP : Measurable P := P.toContinuousLinearEquiv.continuous.measurable
  have hPs : Measurable P.symm := P.symm.toContinuousLinearEquiv.continuous.measurable
  have hG : Measurable fun y ↦ ρ (P.symm y) := hρ.comp hPs
  have hmap : Measure.map P (μ₀.prod volume) = ENNReal.ofReal |d⁻¹| • μ₀.prod volume :=
    Measure.map_linearMap_addHaar_eq_smul_addHaar (μ₀.prod volume) P.isUnit_det'.ne_zero
  have hL : Measurable fun z ↦ (P z).2 := measurable_snd.comp hP
  ext A hA
  have hGA := hG.indicator (measurable_snd hA)
  rw [Measure.map_apply hL hA, withDensity_apply _ (hL hA), withDensity_apply _ hA,
    ← lintegral_indicator (hL hA), lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  calc ∫⁻ z, ((fun z ↦ (P z).2) ⁻¹' A).indicator ρ z ∂μ₀.prod volume
      = ∫⁻ z, (Prod.snd ⁻¹' A).indicator (fun y ↦ ρ (P.symm y)) (P z) ∂μ₀.prod volume := by
        congr 1
        funext z
        simp only [Set.indicator, LinearEquiv.symm_apply_apply]
        rfl
    _ = ENNReal.ofReal |d⁻¹| *
          ∫⁻ y, (Prod.snd ⁻¹' A).indicator (fun y ↦ ρ (P.symm y)) y ∂μ₀.prod volume := by
        rw [← lintegral_map hGA hP, hmap, lintegral_smul_measure, smul_eq_mul]
    _ = _ := by
        rw [lintegral_prod_symm _ hGA.aemeasurable, ← lintegral_indicator hA]
        congr 2
        funext s
        by_cases hs : s ∈ A <;> simp [hs]

/-- **Log-concave projections**: if `μ` has a measurable log-concave density `ρ` with respect to
an additive Haar measure on `E`, then for a linear form `ℓ` and `c` with `(ℓ, c) ≠ 0` the law of
`ℓ(X) + c G` has a log-concave density, for `X ∼ μ` and an independent standard Gaussian `G`. -/
theorem exists_isLogConcave_map_prod_gaussianReal {ρ : E → ℝ} (hρ : IsLogConcave ρ)
    (hρm : Measurable ρ) {μ : Measure E} (hμ : μ = μ₀.withDensity fun x ↦ ENNReal.ofReal (ρ x))
    [IsProbabilityMeasure μ] (ℓ : E →ₗ[ℝ] ℝ) (c : ℝ) (hℓc : ℓ ≠ 0 ∨ c ≠ 0) :
    ∃ q : ℝ → ℝ, IsLogConcave q ∧
      (μ.prod (gaussianReal 0 1)).map (fun z ↦ ℓ z.1 + c * z.2) =
        volume.withDensity fun t ↦ ENNReal.ofReal (q t) := by
  obtain ⟨P, hP⟩ := exists_linearEquiv ℓ c hℓc
  set Φ : E × ℝ → ℝ := fun z ↦ ρ z.1 * gaussianPDFReal 0 1 z.2
  have hΦ : IsLogConcave Φ :=
    (hρ.comp_affineMap (LinearMap.fst ℝ E ℝ).toAffineMap).mul
      (isLogConcave_gaussianPDFReal.comp_affineMap (LinearMap.snd ℝ E ℝ).toAffineMap)
  have hΦm : Measurable Φ :=
    (hρm.comp measurable_fst).mul ((measurable_gaussianPDFReal 0 1).comp measurable_snd)
  have hprod : μ.prod (gaussianReal 0 1) =
      (μ₀.prod volume).withDensity fun z ↦ ENNReal.ofReal (Φ z) := by
    rw [hμ, gaussianReal_of_var_ne_zero 0 one_ne_zero,
      prod_withDensity hρm.ennreal_ofReal (measurable_gaussianPDF 0 1)]
    congr 1
    funext z
    rw [ENNReal.ofReal_mul (hρ.nonneg _), gaussianPDF]
  have hPs : Measurable P.symm := P.symm.toContinuousLinearEquiv.continuous.measurable
  set C := |(LinearMap.det (P : (E × ℝ) →ₗ[ℝ] (E × ℝ)))⁻¹|
  set Ψ : E × ℝ → ℝ := fun z ↦ C * Φ (P.symm z)
  have hΨ : IsLogConcave Ψ := (IsLogConcave.const (abs_nonneg _)).mul
    (hΦ.comp_affineMap (P.symm : (E × ℝ) →ₗ[ℝ] (E × ℝ)).toAffineMap)
  have hΨm : Measurable Ψ := measurable_const.mul (hΦm.comp hPs)
  set M : ℝ → ℝ≥0∞ := fun s ↦ ∫⁻ w, ENNReal.ofReal (Ψ (w, s)) ∂μ₀
  have hlaw : (μ.prod (gaussianReal 0 1)).map (fun z ↦ ℓ z.1 + c * z.2) =
      volume.withDensity M := by
    rw [hprod, show (fun z : E × ℝ ↦ ℓ z.1 + c * z.2) = fun z ↦ (P z).2 from
      funext fun z ↦ (hP z).symm, map_withDensity_eq hΦm.ennreal_ofReal P]
    congr 1
    funext s
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    congr 1
    funext w
    rw [ENNReal.ofReal_mul (abs_nonneg _)]
  have hM := lintegral_slice_rpow_le (μ₀ := μ₀) hΨ hΨm
  have h1 : ∫⁻ s, M s = 1 := lintegral_eq_one_of_eq_withDensity hlaw
  have hfin := ne_top_of_lintegral hM (by rw [h1]; exact one_ne_zero)
    (by rw [h1]; exact ENNReal.one_ne_top)
  refine ⟨fun s ↦ (M s).toReal, isLogConcave_toReal hM hfin, ?_⟩
  rw [hlaw]
  congr 1
  funext s
  exact (ENNReal.ofReal_toReal (hfin s)).symm

end IsLogConcave

namespace ProbabilityTheory

/-! ### Mean and variance -/

section MeanVariance

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ] {f : α → ℝ}

omit [IsProbabilityMeasure μ] in
private lemma aemeasurable_add_mul_snd (hf : AEMeasurable f μ) (c : ℝ) :
    AEMeasurable (fun z : α × ℝ ↦ f z.1 + c * z.2) (μ.prod (gaussianReal 0 1)) :=
  hf.comp_fst.add (measurable_const.mul measurable_snd).aemeasurable

/-- **The mean** of `f(X) + c G` is `E f(X)`, for `X ∼ μ` and an independent standard Gaussian
`G`. -/
theorem integral_id_map_prod_gaussianReal (hf : Integrable f μ) (c : ℝ) :
    ∫ t, t ∂(μ.prod (gaussianReal 0 1)).map (fun z ↦ f z.1 + c * z.2) = ∫ x, f x ∂μ := by
  have hG : Integrable (fun g : ℝ ↦ g) (gaussianReal 0 1) :=
    (memLp_id_gaussianReal 2).integrable one_le_two
  rw [integral_map (f := fun t : ℝ ↦ t) (aemeasurable_add_mul_snd hf.aemeasurable c)
      aestronglyMeasurable_id,
    integral_add (hf.comp_fst _) ((hG.const_mul c).comp_snd _), integral_fun_fst f,
    integral_fun_snd (fun g ↦ c * g), integral_const_mul, integral_id_gaussianReal]
  simp

/-- **The variance** of `f(X) + c G` is `Var f(X) + c²`, for `X ∼ μ` and an independent standard
Gaussian `G`. -/
theorem variance_id_map_prod_gaussianReal (hf : MemLp f 2 μ) (c : ℝ) :
    variance id ((μ.prod (gaussianReal 0 1)).map (fun z ↦ f z.1 + c * z.2)) =
      variance f μ + c ^ 2 := by
  have hG : MemLp (fun g : ℝ ↦ c * g) 2 (gaussianReal 0 1) :=
    (memLp_id_gaussianReal 2).const_mul c
  have h1 : Var[fun g : ℝ ↦ g; gaussianReal 0 1] = 1 := by simp
  rw [variance_id_map (aemeasurable_add_mul_snd hf.aemeasurable c),
    variance_add_prod hf hG, variance_const_mul, h1, mul_one]

end MeanVariance

namespace IsSmoothLogConcave

variable {ι : Type*} [Fintype ι] {μ : Measure (EuclideanSpace ℝ ι)}
  {V : EuclideanSpace ℝ ι → ℝ} {κ Λ : ℝ}

/-- **Log-concave projections**: for `(θ, c) ≠ 0` the law of `⟨θ, X⟩ + c G` has a log-concave
density. -/
theorem exists_isLogConcave_map (hμ : IsSmoothLogConcave μ V κ Λ) (θ : EuclideanSpace ℝ ι)
    (c : ℝ) (hθc : θ ≠ 0 ∨ c ≠ 0) :
    ∃ p : ℝ → ℝ, IsLogConcave p ∧
      (μ.prod (gaussianReal 0 1)).map (fun z ↦ ⟪θ, z.1⟫ + c * z.2) =
        volume.withDensity fun t ↦ ENNReal.ofReal (p t) := by
  have := hμ.isProbabilityMeasure
  have hZ : 0 ≤ (∫ y, Real.exp (-V y))⁻¹ :=
    inv_nonneg.2 (integral_nonneg fun _ ↦ (Real.exp_pos _).le)
  have hρ : IsLogConcave fun x ↦ Real.exp (-V x) / ∫ y, Real.exp (-V y) := by
    simpa only [div_eq_mul_inv] using
      (IsLogConcave.exp_neg hμ.convexOn).mul (IsLogConcave.const hZ)
  have hρm : Measurable fun x ↦ Real.exp (-V x) / ∫ y, Real.exp (-V y) :=
    hμ.contDiff.continuous.measurable.neg.exp.div_const _
  have hℓc : innerₗ (EuclideanSpace ℝ ι) θ ≠ 0 ∨ c ≠ 0 :=
    hθc.imp_left fun hθ h ↦ hθ (inner_self_eq_zero.1 (LinearMap.congr_fun h θ))
  exact IsLogConcave.exists_isLogConcave_map_prod_gaussianReal hρ hρm hμ.eq_withDensity
    (innerₗ (EuclideanSpace ℝ ι) θ) c hℓc

/-- The variance of `⟨θ, X⟩ + √(1 - ‖θ‖²) G` is one for isotropic `μ` and `‖θ‖ ≤ 1`. -/
theorem variance_map_eq_one (hμ : IsSmoothLogConcave μ V κ Λ) (hiso : IsIsotropic μ)
    {θ : EuclideanSpace ℝ ι} (hθ : ‖θ‖ ≤ 1) :
    variance id ((μ.prod (gaussianReal 0 1)).map
      (fun z ↦ ⟪θ, z.1⟫ + √(1 - ‖θ‖ ^ 2) * z.2)) = 1 := by
  have := hμ.isProbabilityMeasure
  have hX : MemLp (fun x ↦ ⟪θ, x⟫) 2 μ :=
    ((memLp_two_iff_integrable_sq_norm aestronglyMeasurable_id).2
      hiso.integrable_norm_sq).const_inner θ
  rw [variance_id_map_prod_gaussianReal hX, variance_eq_sub hX]
  simp only [Pi.pow_apply]
  rw [hiso.integral_inner_sq, hiso.integral_inner_eq_zero,
    Real.sq_sqrt (by nlinarith [norm_nonneg θ])]
  ring

/-- **The density cap**: for isotropic `μ` and `‖θ‖ ≤ 1`, the law of
`⟨θ, X⟩ + √(1 - ‖θ‖²) G` is at most `√2` times Lebesgue measure. -/
theorem map_le_sqrt_two_smul_volume (hμ : IsSmoothLogConcave μ V κ Λ) (hiso : IsIsotropic μ)
    {θ : EuclideanSpace ℝ ι} (hθ : ‖θ‖ ≤ 1) :
    (μ.prod (gaussianReal 0 1)).map (fun z ↦ ⟪θ, z.1⟫ + √(1 - ‖θ‖ ^ 2) * z.2) ≤
      ENNReal.ofReal √2 • volume := by
  have := hμ.isProbabilityMeasure
  have hθc : θ ≠ 0 ∨ √(1 - ‖θ‖ ^ 2) ≠ 0 := by
    by_cases h : θ = 0
    · exact Or.inr (by simp [h])
    · exact Or.inl h
  obtain ⟨p, hp, hlaw⟩ := exists_isLogConcave_map hμ θ _ hθc
  have : IsProbabilityMeasure ((μ.prod (gaussianReal 0 1)).map
      (fun z ↦ ⟪θ, z.1⟫ + √(1 - ‖θ‖ ^ 2) * z.2)) := inferInstance
  exact hp.withDensity_le_sqrt_two_smul_volume hlaw (variance_map_eq_one hμ hiso hθ)

end IsSmoothLogConcave

end ProbabilityTheory
