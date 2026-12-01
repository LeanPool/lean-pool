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

public import LeanPool.SumOfSquares.LogConcave.OneDimensional
public import LeanPool.SumOfSquares.LogConcave.Smoothing
public import LeanPool.SumOfSquares.LogConcave.Tensorization
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.SpecificCodomains.Pi

/-!
# Products of log-concave laws

Let `X = (Xᵢ)_{i ∈ ι}` have independent coordinates whose laws `νᵢ = pᵢ(x) dx` on `ℝ` have
log-concave densities `pᵢ`, and write `μ = ∏ᵢ νᵢ` for the law of `X` on `ℝ^ι`
(`EuclideanSpace ℝ ι`).

* **Product densities** (`MeasureTheory.Measure.pi_eq_withDensity_prod`): `∏ᵢ νᵢ` is
  `∏ᵢ pᵢ(xᵢ) dx`; so `μ` is a log-concave law (`ProbabilityTheory.isLogConcaveLaw_pi`).
* **Isotropy** (`ProbabilityTheory.isIsotropic_pi`): if every `Xᵢ` has mean zero and variance one,
  `μ` is isotropic.
* **The Poincaré constant** (`ProbabilityTheory.hasPoincareConst_pi_of_isLogConcave`): if every
  `Xᵢ` has mean zero and variance one, `μ` has Poincaré constant `1024/9`, from the
  one-dimensional bound (`IsLogConcave.hasPoincareConst`) and tensorization
  (`ProbabilityTheory.hasPoincareConst_pi`).

**Proof sketch.** *Product densities*: both sides give a box `∏ᵢ sᵢ` the mass
`∏ᵢ ∫_{sᵢ} pᵢ`, by Fubini; `∏ᵢ pᵢ(xᵢ)` is log-concave as a product of log-concave functions of
the coordinates, and `x ↦ (xᵢ)ᵢ` preserves volume. *Isotropy*: by independence,
`E ⟨c, X⟩² = Var ⟨c, X⟩ = ∑ᵢ cᵢ² = ‖c‖²`, and polarization gives `E ⟨a, X⟩ ⟨b, X⟩ = ⟨a, b⟩`.
*Poincaré*: a compactly supported `C¹` function on `ℝ` has a continuous, bounded derivative, so
`IsLogConcave.variance_le_of_hasDerivAt` applies.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal RealInnerProductSpace

/-! ### Product densities -/

namespace MeasureTheory.Measure

variable {ι : Type*} [Fintype ι] {p : ι → ℝ → ℝ} {ν : ι → Measure ℝ}
  [∀ i, IsProbabilityMeasure (ν i)]

/-- **Product densities**: the product of probability measures `νᵢ = pᵢ(x) dx` on `ℝ`, `pᵢ ≥ 0`
measurable, is `∏ᵢ pᵢ(xᵢ) dx`. -/
theorem pi_eq_withDensity_prod (hp0 : ∀ i x, 0 ≤ p i x) (hpm : ∀ i, Measurable (p i))
    (hν : ∀ i, ν i = volume.withDensity fun x ↦ ENNReal.ofReal (p i x)) :
    Measure.pi ν = volume.withDensity fun x ↦ ENNReal.ofReal (∏ i, p i (x i)) := by
  have hint : ∀ i, Integrable (p i) := fun i ↦ by
    have h := integrable_toReal_of_lintegral_ne_top (μ := volume)
      (hpm i).ennreal_ofReal.aemeasurable
      (by rw [lintegral_eq_one_of_eq_withDensity (hν i)]; exact ENNReal.one_ne_top)
    simpa [ENNReal.toReal_ofReal (hp0 i _)] using h
  refine Measure.pi_eq fun s hs ↦ ?_
  set f : ι → ℝ → ℝ := fun i ↦ (s i).indicator (p i)
  have hf0 : ∀ i x, 0 ≤ f i x := fun i x ↦ indicator_nonneg (fun y _ ↦ hp0 i y) x
  have hfi : ∀ i, Integrable (f i) := fun i ↦ (hint i).indicator (hs i)
  have e : ∀ x : ι → ℝ, (univ.pi s).indicator (fun x ↦ ENNReal.ofReal (∏ i, p i (x i))) x =
      ENNReal.ofReal (∏ i, f i (x i)) := fun x ↦ by
    by_cases hx : x ∈ univ.pi s
    · rw [indicator_of_mem hx]
      congr 1
      exact Finset.prod_congr rfl fun i _ ↦ (indicator_of_mem (hx i (mem_univ i)) _).symm
    · rw [indicator_of_notMem hx]
      obtain ⟨i, hi⟩ : ∃ i, x i ∉ s i := by
        by_contra! h
        exact hx fun i _ ↦ h i
      rw [Finset.prod_eq_zero (Finset.mem_univ i) (indicator_of_notMem hi _),
        ENNReal.ofReal_zero]
  have hI : Integrable (fun x : ι → ℝ ↦ ∏ i, f i (x i)) := by
    rw [volume_pi]
    exact Integrable.fintype_prod hfi
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs), ← lintegral_indicator
    (MeasurableSet.univ_pi hs), lintegral_congr fun x ↦ e x,
    ← ofReal_integral_eq_lintegral_ofReal hI
      (ae_of_all _ fun x ↦ Finset.prod_nonneg fun i _ ↦ hf0 i _),
    integral_fintype_prod_volume_eq_prod,
    ENNReal.ofReal_prod_of_nonneg fun i _ ↦ integral_nonneg (hf0 i)]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [hν i, withDensity_apply _ (hs i), ofReal_integral_eq_lintegral_ofReal (hfi i)
    (ae_of_all _ (hf0 i)), ← lintegral_indicator (hs i)]
  refine lintegral_congr fun x ↦ ?_
  by_cases hx : x ∈ s i <;> simp [f, hx]

end MeasureTheory.Measure

/-! ### The one-dimensional Poincaré constant -/

namespace IsLogConcave

/-- **The Poincaré constant of a one-dimensional log-concave law**: a log-concave law `ν` on `ℝ`
of mean zero and variance one has Poincaré constant `1024/9`. -/
theorem hasPoincareConst {p : ℝ → ℝ} {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hp : IsLogConcave p) (hν : ν = volume.withDensity fun x ↦ ENNReal.ofReal (p x))
    (hmean : ∫ x, x ∂ν = 0) (hvar : variance id ν = 1) : HasPoincareConst ν (1024 / 9) := by
  intro g hg hc
  have hd : ∀ x, HasDerivAt g (deriv g x) x := fun x ↦
    ((hg.differentiable (by simp)) x).hasDerivAt
  have hdc : Continuous (deriv g) := hg.continuous_deriv le_rfl
  obtain ⟨L, hL⟩ := hc.deriv.exists_bound_of_continuous hdc
  have hE : Integrable (fun x ↦ deriv g x ^ 2) ν :=
    Integrable.of_bound (hdc.pow 2).aestronglyMeasurable (L ^ 2) (ae_of_all _ fun x ↦ by
      rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hL x) 2)
  refine (hp.variance_le_of_hasDerivAt hν hmean hvar hd hdc hE).trans_eq ?_
  congr 2
  funext x
  rw [gradient_eq_deriv', Real.norm_eq_abs, sq_abs]

end IsLogConcave

/-! ### Products of log-concave laws -/

namespace ProbabilityTheory

variable {ι : Type*} [Fintype ι] {p : ι → ℝ → ℝ} {ν : ι → Measure ℝ}
  [∀ i, IsProbabilityMeasure (ν i)]

/-- A product of log-concave functions of the coordinates is log-concave. -/
private lemma isLogConcave_prod (hp : ∀ i, IsLogConcave (p i)) :
    IsLogConcave fun x : ι → ℝ ↦ ∏ i, p i (x i) := by
  classical
  have key : ∀ s : Finset ι, IsLogConcave fun x : ι → ℝ ↦ ∏ i ∈ s, p i (x i) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using IsLogConcave.const (E := ι → ℝ) zero_le_one
    | insert i s hi ih =>
      simp_rw [Finset.prod_insert hi]
      exact ((hp i).comp_affineMap (LinearMap.proj i : (ι → ℝ) →ₗ[ℝ] ℝ).toAffineMap).mul ih
  exact key Finset.univ

/-- The product law on `ℝ^ι` has the density `∏ᵢ pᵢ(xᵢ)`. -/
private lemma map_toLp_pi_eq_withDensity (hp0 : ∀ i x, 0 ≤ p i x) (hpm : ∀ i, Measurable (p i))
    (hν : ∀ i, ν i = volume.withDensity fun x ↦ ENNReal.ofReal (p i x)) :
    ((Measure.pi ν).map (WithLp.toLp 2) : Measure (EuclideanSpace ℝ ι)) =
      volume.withDensity fun x ↦ ENNReal.ofReal (∏ i, p i (x i)) := by
  have hT := PiLp.volume_preserving_toLp ι
  ext s hs
  rw [Measure.map_apply hT.measurable hs, Measure.pi_eq_withDensity_prod hp0 hpm hν,
    withDensity_apply _ (hT.measurable hs), withDensity_apply _ hs]
  exact hT.setLIntegral_comp_preimage_emb (MeasurableEquiv.toLp 2 (ι → ℝ)).measurableEmbedding
    (fun x : EuclideanSpace ℝ ι ↦ ENNReal.ofReal (∏ i, p i (x i))) s

/-- **Products of log-concave laws are log-concave**: for probability measures `νᵢ = pᵢ(x) dx`
on `ℝ` with log-concave densities, the product `∏ᵢ νᵢ` on `ℝ^ι` is a log-concave law with
density `∏ᵢ pᵢ(xᵢ)`. -/
theorem isLogConcaveLaw_pi (hp : ∀ i, IsLogConcave (p i))
    (hν : ∀ i, ν i = volume.withDensity fun x ↦ ENNReal.ofReal (p i x)) :
    IsLogConcaveLaw ((Measure.pi ν).map (WithLp.toLp 2) : Measure (EuclideanSpace ℝ ι))
      fun x ↦ ∏ i, p i (x i) where
  measurable := Finset.measurable_prod _ fun i _ ↦
    (hp i).measurable.comp ((measurable_pi_apply i).comp (PiLp.volume_preserving_ofLp ι).measurable)
  isLogConcave := (isLogConcave_prod hp).comp_affineMap
    (WithLp.linearEquiv 2 ℝ (ι → ℝ)).toLinearMap.toAffineMap
  eq_withDensity := map_toLp_pi_eq_withDensity (fun i ↦ (hp i).nonneg)
    (fun i ↦ (hp i).measurable) hν
  isProbabilityMeasure := inferInstance

/-- A law of variance one has a finite second moment. -/
private lemma memLp_id {ν₀ : Measure ℝ} [IsProbabilityMeasure ν₀] (hvar : variance id ν₀ = 1) :
    MemLp id 2 ν₀ :=
  memLp_two_of_variance_ne_zero aestronglyMeasurable_id (by rw [hvar]; exact one_ne_zero)

omit [Fintype ι] in
/-- `x ↦ cᵢ x ∈ L²(νᵢ)` for laws of variance one. -/
private lemma memLp_const_mul (hvar : ∀ i, variance id (ν i) = 1) (c : ι → ℝ) (i : ι) :
    MemLp (fun x : ℝ ↦ c i * x) 2 (ν i) :=
  (memLp_id (hvar i)).const_mul (c i)

/-- `⟨c, X⟩ ∈ L²` for coordinates of variance one. -/
private lemma memLp_sum_mul (hvar : ∀ i, variance id (ν i) = 1) (c : ι → ℝ) :
    MemLp (fun x : ι → ℝ ↦ ∑ i, c i * x i) 2 (Measure.pi ν) :=
  memLp_finsetSum _ fun i _ ↦ (memLp_const_mul hvar c i).comp_measurePreserving
    (measurePreserving_eval ν i)

/-- `E ⟨c, X⟩ = 0` for centered coordinates of variance one. -/
private lemma integral_sum_mul (hmean : ∀ i, ∫ x, x ∂ν i = 0)
    (hvar : ∀ i, variance id (ν i) = 1) (c : ι → ℝ) :
    ∫ x, ∑ i, c i * x i ∂Measure.pi ν = 0 := by
  have hint : ∀ i, Integrable id (ν i) := fun i ↦ (memLp_id (hvar i)).integrable one_le_two
  rw [integral_finsetSum _ fun i _ ↦ (integrable_eval (hint i)).const_mul (c i)]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [integral_const_mul, integral_eval, hmean i, mul_zero]

/-- `E ⟨c, X⟩² = ∑ᵢ cᵢ²` for independent centered coordinates of variance one. -/
private lemma integral_sum_mul_sq (hmean : ∀ i, ∫ x, x ∂ν i = 0)
    (hvar : ∀ i, variance id (ν i) = 1) (c : ι → ℝ) :
    ∫ x, (∑ i, c i * x i) ^ 2 ∂Measure.pi ν = ∑ i, c i ^ 2 := by
  have h : ∀ i, Var[fun x : ℝ ↦ c i * x; ν i] = c i ^ 2 := fun i ↦ by
    have h := variance_const_mul (c i) id (ν i)
    rw [hvar i, mul_one] at h
    exact h
  have hS : Var[fun x : ι → ℝ ↦ ∑ i, c i * x i; Measure.pi ν] = ∑ i, c i ^ 2 := by
    rw [show (fun x : ι → ℝ ↦ ∑ i, c i * x i) = ∑ i, fun x : ι → ℝ ↦ c i * x i from
      (Finset.sum_fn _ _).symm, variance_sum_pi (memLp_const_mul hvar c)]
    exact Finset.sum_congr rfl fun i _ ↦ h i
  have hV := variance_eq_sub (memLp_sum_mul hvar c)
  rw [hS, integral_sum_mul hmean hvar c] at hV
  simp only [Pi.pow_apply] at hV
  linarith

/-- **Products of centered laws of variance one are isotropic**. -/
theorem isIsotropic_pi (hmean : ∀ i, ∫ x, x ∂ν i = 0) (hvar : ∀ i, variance id (ν i) = 1) :
    IsIsotropic ((Measure.pi ν).map (WithLp.toLp 2) : Measure (EuclideanSpace ℝ ι)) := by
  have hT := (PiLp.volume_preserving_toLp ι).measurable
  have hint : ∀ i, Integrable (fun x : ι → ℝ ↦ x i) (Measure.pi ν) := fun i ↦
    integrable_eval ((memLp_id (hvar i)).integrable one_le_two)
  have hinner : ∀ (a : EuclideanSpace ℝ ι) (x : ι → ℝ),
      ⟪a, WithLp.toLp 2 x⟫ = ∑ i, a i * x i := fun a x ↦ by
    simp [PiLp.inner_apply, mul_comm]
  refine ⟨?_, fun a b ↦ ?_⟩
  · rw [integral_map hT.aemeasurable (f := fun x ↦ x) continuous_id.aestronglyMeasurable]
    have e : ∀ x : ι → ℝ, WithLp.toLp 2 x =
        (PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι ↦ ℝ)).symm x := fun x ↦ rfl
    simp_rw [e]
    rw [ContinuousLinearEquiv.integral_comp_comm]
    have h0 : ∫ x : ι → ℝ, x ∂Measure.pi ν = 0 := by
      funext i
      rw [eval_integral hint, Pi.zero_apply, integral_eval, hmean i]
    rw [h0, map_zero]
  · rw [integral_map hT.aemeasurable (by fun_prop)]
    simp_rw [hinner]
    have hpol : ∀ x : ι → ℝ, (∑ i, a i * x i) * ∑ i, b i * x i =
        ((∑ i, (a i + b i) * x i) ^ 2 - (∑ i, (a i - b i) * x i) ^ 2) / 4 := fun x ↦ by
      simp only [add_mul, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      ring
    simp_rw [hpol]
    rw [integral_div, integral_sub (memLp_sum_mul hvar fun i ↦ a i + b i).integrable_sq
      (memLp_sum_mul hvar fun i ↦ a i - b i).integrable_sq,
      integral_sum_mul_sq hmean hvar, integral_sum_mul_sq hmean hvar, ← Finset.sum_sub_distrib,
      Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- **The Poincaré constant of products of log-concave laws**: for probability measures
`νᵢ = pᵢ(x) dx` on `ℝ` with log-concave densities, mean zero, and variance one, the product
`∏ᵢ νᵢ` on `ℝ^ι` has Poincaré constant `1024/9`. -/
theorem hasPoincareConst_pi_of_isLogConcave (hp : ∀ i, IsLogConcave (p i))
    (hν : ∀ i, ν i = volume.withDensity fun x ↦ ENNReal.ofReal (p i x))
    (hmean : ∀ i, ∫ x, x ∂ν i = 0) (hvar : ∀ i, variance id (ν i) = 1) :
    HasPoincareConst ((Measure.pi ν).map (WithLp.toLp 2) : Measure (EuclideanSpace ℝ ι))
      (1024 / 9) :=
  hasPoincareConst_pi fun i ↦ (hp i).hasPoincareConst (hν i) (hmean i) (hvar i)

end ProbabilityTheory
