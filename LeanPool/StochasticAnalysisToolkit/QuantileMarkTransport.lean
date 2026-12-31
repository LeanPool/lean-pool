/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import TauCeti.Probability.Quantile
public import TauCeti.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.Constructions.Polish.EmbeddingReal

/-!
# Transporting a reweighted measure back to itself by a quantile map

Let `ν` be a finite atomless measure and `φ(a, ·) ≥ 0` a measurable family of densities with the
mass condition `∫ φ(a, z) ν(dz) = ν(E)`. Then `φ(a, ·) ν` and `ν` have the same mass, and for
real marks the monotone rearrangement

`g(a, z) = Q_{ν'}(F_a(z))`,  `F_a(z) = ν(E)⁻¹ ∫_{(-∞, z]} φ(a, x) ν(dx)`,

where `Q_{ν'}` is the quantile function of the normalised law `ν' = ν / ν(E)`, sends `φ(a, ·) ν` to
`ν` (`map_withDensity_quantileTransport`). This is the probability integral transform followed by
inverse transform sampling (both in Tau Ceti, `TauCeti.Probability.Quantile`). The map is jointly
measurable in `(a, z)` (`measurable_quantileTransport`). If moreover `φ > 0`, `φ < ∞` and the
cumulative distribution function of `ν` is strictly increasing, then `g(a, ·)` has the explicit
inverse `g*(a, w) = Q_{μ'_a}(F_{ν'}(w))`, where `μ'_a = ν(E)⁻¹ φ(a, ·) ν`
(`quantileTransportInv_quantileTransport`), measurable in `(a, w)`
(`measurable_quantileTransportInv`).

On a standard Borel mark space the same construction is carried out through a measurable
embedding into `ℝ` (`markTransport`, `map_withDensity_markTransport`).

Finally `map_prod_withDensity_eq_prod`: if, for `ρ`-almost every `a`, the map `g(a, ·)` sends
`φ(a, ·) ν` to `ν`, then `(a, b) ↦ (a, g(a, b))` sends `φ · (ρ ⊗ ν)` to `ρ ⊗ ν`.

## Main results

* `map_prod_withDensity_eq_prod`: fibrewise transport gives transport of the product.
* `quantileTransport`, `measurable_quantileTransport`, `map_withDensity_quantileTransport`.
* `quantileTransportInv`, `measurable_quantileTransportInv`,
  `quantileTransportInv_quantileTransport`.
* `markTransport`, `measurable_markTransport`, `map_withDensity_markTransport`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace ProbabilityTheory.MarkedPointProcess

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

/-- **Fibrewise transport.** If for `ρ`-almost every `a` the map `g(a, ·)` sends `φ(a, ·) ν` to
`ν`, then `(a, b) ↦ (a, g(a, b))` sends `φ · (ρ ⊗ ν)` to `ρ ⊗ ν`. -/
theorem map_prod_withDensity_eq_prod {ρ : Measure α} {ν : Measure β} [SFinite ν]
    {φ : α × β → ℝ≥0∞} (hφ : Measurable φ) {g : α × β → β} (hg : Measurable g)
    (h : ∀ᵐ a ∂ρ, (ν.withDensity fun b => φ (a, b)).map (fun b => g (a, b)) = ν) :
    ((ρ.prod ν).withDensity φ).map (fun p => (p.1, g p)) = ρ.prod ν := by
  have hγ : Measurable fun p : α × β => (p.1, g p) := measurable_fst.prodMk hg
  ext C hC
  rw [Measure.map_apply hγ hC, withDensity_apply _ (hγ hC), Measure.prod_apply hC,
    ← lintegral_indicator (hγ hC), lintegral_prod _ (hφ.indicator (hγ hC)).aemeasurable]
  refine lintegral_congr_ae (h.mono fun a ha => ?_)
  have hga : Measurable fun b => g (a, b) := hg.comp measurable_prodMk_left
  have hCa : MeasurableSet (Prod.mk a ⁻¹' C) := measurable_prodMk_left hC
  beta_reduce
  conv_rhs => rw [← ha]
  rw [Measure.map_apply hga hCa, withDensity_apply _ (hga hCa), ← lintegral_indicator (hga hCa)]
  rfl

/-! ### Real marks -/

section Real

variable {ν : Measure ℝ} {φ : α × ℝ → ℝ≥0∞}

variable (ν φ) in
/-- The normalised cumulative distribution function of `φ(a, ·) ν`:
`F_a(z) = ν(ℝ)⁻¹ ∫_{(-∞, z]} φ(a, x) ν(dx)`. -/
noncomputable def reweightedCdf (p : α × ℝ) : ℝ :=
  ((ν univ)⁻¹ * ∫⁻ x in Iic p.2, φ (p.1, x) ∂ν).toReal

variable (ν φ) in
/-- **The quantile transport** `g(a, z) = Q_{ν'}(F_a(z))`, with `ν' = ν / ν(ℝ)`. -/
noncomputable def quantileTransport (p : α × ℝ) : ℝ :=
  ((ν univ)⁻¹ • ν).quantile (reweightedCdf ν φ p)

theorem measurable_reweightedCdf [SFinite ν] (hφ : Measurable φ) :
    Measurable (reweightedCdf ν φ) := by
  set S : Set ((α × ℝ) × ℝ) := {q | q.2 ≤ q.1.2}
  have hS : MeasurableSet S := measurableSet_le measurable_snd (measurable_snd.comp measurable_fst)
  have hf : Measurable fun q : (α × ℝ) × ℝ => S.indicator (fun q => φ (q.1.1, q.2)) q :=
    (hφ.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).indicator hS
  have heq : (fun p : α × ℝ => ∫⁻ x in Iic p.2, φ (p.1, x) ∂ν) =
      fun p => ∫⁻ x, S.indicator (fun q => φ (q.1.1, q.2)) (p, x) ∂ν := by
    funext p
    rw [← lintegral_indicator measurableSet_Iic]
    rfl
  have hm : Measurable fun p : α × ℝ => ∫⁻ x in Iic p.2, φ (p.1, x) ∂ν := by
    rw [heq]
    exact hf.lintegral_prod_right'
  exact (hm.const_mul _).ennreal_toReal

theorem measurable_quantileTransport [SFinite ν] (hφ : Measurable φ) :
    Measurable (quantileTransport ν φ) :=
  (Measure.measurable_quantile _).comp (measurable_reweightedCdf hφ)

omit [MeasurableSpace α] in
/-- The normalised measure `ν(ℝ)⁻¹ φ(a, ·) ν`. -/
private theorem isProbabilityMeasure_smul_withDensity [IsFiniteMeasure ν] (hν : ν ≠ 0) {a : α}
    (hmass : ∫⁻ x, φ (a, x) ∂ν = ν univ) :
    IsProbabilityMeasure ((ν univ)⁻¹ • ν.withDensity fun x => φ (a, x)) := by
  refine ⟨?_⟩
  rw [smul_apply, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, hmass,
    smul_eq_mul, ENNReal.inv_mul_cancel (Measure.measure_univ_ne_zero.2 hν)
      (measure_ne_top ν univ)]

private theorem isProbabilityMeasure_smul [IsFiniteMeasure ν] (hν : ν ≠ 0) :
    IsProbabilityMeasure ((ν univ)⁻¹ • ν) := by
  refine ⟨?_⟩
  rw [smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel
    (Measure.measure_univ_ne_zero.2 hν) (measure_ne_top ν univ)]

omit [MeasurableSpace α] in
/-- Under the mass condition, `F_a` is the cumulative distribution function of the normalised
measure `ν(ℝ)⁻¹ φ(a, ·) ν`. -/
theorem reweightedCdf_eq_cdf [IsFiniteMeasure ν] (hν : ν ≠ 0) {a : α}
    (hmass : ∫⁻ x, φ (a, x) ∂ν = ν univ) (z : ℝ) :
    reweightedCdf ν φ (a, z) = cdf ((ν univ)⁻¹ • ν.withDensity fun x => φ (a, x)) z := by
  have := isProbabilityMeasure_smul_withDensity hν hmass
  rw [cdf_eq_real, measureReal_def, smul_apply, withDensity_apply _ measurableSet_Iic,
    smul_eq_mul, reweightedCdf]

omit [MeasurableSpace α] in
/-- **The quantile transport sends `φ(a, ·) ν` to `ν`** (construction `r⁻¹ ∘ γ^ρ_φ`, with the
mass condition): for a finite atomless
`ν` on `ℝ` and `∫ φ(a, z) ν(dz) = ν(ℝ)`. -/
theorem map_withDensity_quantileTransport [IsFiniteMeasure ν] [NullSingletonClass ν] {a : α}
    (hmass : ∫⁻ x, φ (a, x) ∂ν = ν univ) :
    (ν.withDensity fun x => φ (a, x)).map (fun x => quantileTransport ν φ (a, x)) = ν := by
  rcases eq_or_ne ν 0 with rfl | hν
  · simp
  set m := ν univ with hm
  have hm0 : m ≠ 0 := Measure.measure_univ_ne_zero.2 hν
  have hmt : m ≠ ⊤ := measure_ne_top ν univ
  set μ := ν.withDensity fun x => φ (a, x) with hμdef
  have := isProbabilityMeasure_smul_withDensity hν hmass
  have := isProbabilityMeasure_smul (ν := ν) hν
  have : NullSingletonClass (m⁻¹ • μ) := ⟨fun x => by
    rw [smul_apply, hμdef, withDensity_apply _ (measurableSet_singleton x),
      setLIntegral_measure_zero _ _ (measure_singleton x), smul_zero]⟩
  have hF : (fun x => quantileTransport ν φ (a, x)) = (m⁻¹ • ν).quantile ∘ cdf (m⁻¹ • μ) := by
    funext x
    simp only [quantileTransport, Function.comp_apply, reweightedCdf_eq_cdf hν hmass]
    rfl
  have key : (m⁻¹ • μ).map ((m⁻¹ • ν).quantile ∘ cdf (m⁻¹ • μ)) = m⁻¹ • ν := by
    rw [← Measure.map_map (Measure.measurable_quantile _) (cdf _).mono.measurable,
      Measure.cdf_map_eq_volume_restrict, ← restrict_Ioo_eq_restrict_Icc,
      Measure.map_quantile_volume_Ioo]
  have hμ : μ = m • (m⁻¹ • μ) := by rw [smul_smul, ENNReal.mul_inv_cancel hm0 hmt, one_smul]
  calc μ.map (fun x => quantileTransport ν φ (a, x))
      = (m • (m⁻¹ • μ)).map ((m⁻¹ • ν).quantile ∘ cdf (m⁻¹ • μ)) := by rw [hF, ← hμ]
    _ = ν := by
      rw [Measure.map_smul, key, smul_smul, ENNReal.mul_inv_cancel hm0 hmt, one_smul]
      exact ((Measure.measurable_quantile _).comp (cdf _).mono.measurable).aemeasurable

variable (ν φ) in
/-- **The inverse quantile transport** `g*(a, w) = Q_{μ'_a}(F_{ν'}(w))`, with
`μ'_a = ν(ℝ)⁻¹ φ(a, ·) ν` and `ν' = ν / ν(ℝ)`. -/
noncomputable def quantileTransportInv (p : α × ℝ) : ℝ :=
  ((ν univ)⁻¹ • ν.withDensity fun x => φ (p.1, x)).quantile (cdf ((ν univ)⁻¹ • ν) p.2)

/-- A strictly increasing cumulative distribution function takes its values in `(0, 1)`. -/
theorem cdf_mem_Ioo_of_strictMono {μ : Measure ℝ} (hmono : StrictMono (cdf μ)) (x : ℝ) :
    cdf μ x ∈ Ioo 0 1 :=
  ⟨(cdf_nonneg μ (x - 1)).trans_lt (hmono (by linarith)),
    (hmono (by linarith : x < x + 1)).trans_le (cdf_le_one μ (x + 1))⟩

/-- If `φ > 0` and the cumulative distribution function of `ν` is strictly increasing, so is the
one of the normalised measure `ν(ℝ)⁻¹ φ(a, ·) ν`. -/
theorem strictMono_cdf_smul_withDensity [IsFiniteMeasure ν] (hφ : Measurable φ) (hν : ν ≠ 0)
    (hmono : StrictMono (cdf ((ν univ)⁻¹ • ν))) {a : α} (hmass : ∫⁻ x, φ (a, x) ∂ν = ν univ)
    (hpos : ∀ x, φ (a, x) ≠ 0) :
    StrictMono (cdf ((ν univ)⁻¹ • ν.withDensity fun x => φ (a, x))) := by
  have := isProbabilityMeasure_smul_withDensity hν hmass
  have := isProbabilityMeasure_smul (ν := ν) hν
  have hm0 : (ν univ)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.2 (measure_ne_top ν univ)
  intro x y hxy
  have h := hmono hxy
  rw [← Measure.measure_Ioc_pos_iff_cdf_lt] at h ⊢
  rw [smul_apply, smul_eq_mul] at h ⊢
  refine ENNReal.mul_pos hm0 ?_
  rw [Ne, withDensity_apply_eq_zero (f := fun x => φ (a, x)) (hφ.comp measurable_prodMk_left)]
  have : {x | φ (a, x) ≠ 0} = univ := eq_univ_of_forall hpos
  rw [this, univ_inter]
  exact (pos_of_mul_pos_right h zero_le).ne'

/-- **The inverse quantile transport is a left inverse** when `φ > 0` and the cumulative
distribution function of `ν` is strictly increasing. -/
theorem quantileTransportInv_quantileTransport [IsFiniteMeasure ν] [NullSingletonClass ν]
    (hφ : Measurable φ) (hν : ν ≠ 0) (hmono : StrictMono (cdf ((ν univ)⁻¹ • ν))) {a : α}
    (hmass : ∫⁻ x, φ (a, x) ∂ν = ν univ) (hpos : ∀ x, φ (a, x) ≠ 0) (z : ℝ) :
    quantileTransportInv ν φ (a, quantileTransport ν φ (a, z)) = z := by
  have := isProbabilityMeasure_smul (ν := ν) hν
  have : NullSingletonClass ((ν univ)⁻¹ • ν) := ⟨fun x => by
    rw [smul_apply, measure_singleton, smul_zero]⟩
  have hmono' := strictMono_cdf_smul_withDensity hφ hν hmono hmass hpos
  have hu := cdf_mem_Ioo_of_strictMono hmono' z
  rw [quantileTransportInv, quantileTransport, reweightedCdf_eq_cdf hν hmass,
    Measure.cdf_quantile _ (Measure.continuous_cdf_of_noAtoms _) hu.1 hu.2,
    Measure.quantile_cdf _ (hmono'.strictMonoOn _) hu]

/-- The inverse quantile transport is jointly measurable. -/
theorem measurable_quantileTransportInv [IsFiniteMeasure ν] (hφ : Measurable φ) (hν : ν ≠ 0)
    (hmono : StrictMono (cdf ((ν univ)⁻¹ • ν))) (hmass : ∀ a, ∫⁻ x, φ (a, x) ∂ν = ν univ) :
    Measurable (quantileTransportInv ν φ) := by
  refine measurable_of_Iic fun x => ?_
  have heq : quantileTransportInv ν φ ⁻¹' Iic x =
      {p | cdf ((ν univ)⁻¹ • ν) p.2 ≤ reweightedCdf ν φ (p.1, x)} := by
    ext p
    have hu := cdf_mem_Ioo_of_strictMono hmono p.2
    simp only [mem_preimage, mem_Iic, mem_ofPred_eq, quantileTransportInv,
      Measure.quantile_le_iff _ hu.1 hu.2, reweightedCdf_eq_cdf hν (hmass p.1)]
  rw [heq]
  exact measurableSet_le ((cdf _).mono.measurable.comp measurable_snd)
    ((measurable_reweightedCdf hφ).comp (measurable_fst.prodMk measurable_const))

end Real

/-! ### Standard Borel marks -/

section StandardBorel

variable (E : Type*) [MeasurableSpace E] [StandardBorelSpace E]

/-- A chosen measurable embedding of a standard Borel space into `ℝ`. -/
noncomputable def markEmbedding : E → ℝ :=
  (exists_measurableEmbedding_real (α := E)).choose

theorem measurableEmbedding_markEmbedding : MeasurableEmbedding (markEmbedding E) :=
  (exists_measurableEmbedding_real (α := E)).choose_spec

variable [Nonempty E]

/-- A measurable retraction `ℝ → E` of `markEmbedding`. -/
noncomputable def markRetraction : ℝ → E :=
  ((measurableEmbedding_markEmbedding E).exists_measurable_extend measurable_id
    fun _ => inferInstance).choose

theorem measurable_markRetraction : Measurable (markRetraction E) :=
  ((measurableEmbedding_markEmbedding E).exists_measurable_extend measurable_id
    fun _ => inferInstance).choose_spec.1

theorem markRetraction_markEmbedding (z : E) : markRetraction E (markEmbedding E z) = z :=
  congrFun ((measurableEmbedding_markEmbedding E).exists_measurable_extend measurable_id
    fun _ => inferInstance).choose_spec.2 z

variable {E}

variable (ν : Measure E) (φ : α × E → ℝ≥0∞) in
/-- **The transport of marks** on a standard Borel space: the quantile transport of the image
of `ν` and `φ` in `ℝ`, read back in `E`. -/
noncomputable def markTransport (p : α × E) : E :=
  markRetraction E (quantileTransport (ν.map (markEmbedding E))
    (fun q => φ (q.1, markRetraction E q.2)) (p.1, markEmbedding E p.2))

theorem measurable_markTransport {ν : Measure E} [IsFiniteMeasure ν] {φ : α × E → ℝ≥0∞}
    (hφ : Measurable φ) : Measurable (markTransport ν φ) :=
  (measurable_markRetraction E).comp ((measurable_quantileTransport
    (hφ.comp (measurable_fst.prodMk ((measurable_markRetraction E).comp measurable_snd)))).comp
    (measurable_fst.prodMk
      ((measurableEmbedding_markEmbedding E).measurable.comp measurable_snd)))

/-- **The transport of marks sends `φ(a, ·) ν` to `ν`** on a standard Borel space, for a finite
atomless `ν` and `∫ φ(a, z) ν(dz) = ν(E)`. -/
theorem map_withDensity_markTransport {ν : Measure E} [IsFiniteMeasure ν] [NullSingletonClass ν]
    {φ : α × E → ℝ≥0∞} (hφ : Measurable φ) {a : α} (hmass : ∫⁻ z, φ (a, z) ∂ν = ν univ) :
    (ν.withDensity fun z => φ (a, z)).map (fun z => markTransport ν φ (a, z)) = ν := by
  set e := markEmbedding E
  set r := markRetraction E
  have he := measurableEmbedding_markEmbedding E
  have hr := measurable_markRetraction E
  have hre : ∀ z, r (e z) = z := markRetraction_markEmbedding E
  set ν' := ν.map e
  set φ' : α × ℝ → ℝ≥0∞ := fun q => φ (q.1, r q.2)
  have hφa : Measurable fun x => φ' (a, x) := hφ.comp (measurable_const.prodMk hr)
  have : NullSingletonClass ν' := ⟨fun x => by
    rw [Measure.map_apply he.measurable (measurableSet_singleton x)]
    have hs : (e ⁻¹' {x}).Subsingleton := fun u hu v hv =>
      he.injective ((mem_singleton_iff.1 hu).trans (mem_singleton_iff.1 hv).symm)
    exact hs.measure_zero ν⟩
  have hmass' : ∫⁻ x, φ' (a, x) ∂ν' = ν' univ := by
    rw [lintegral_map hφa he.measurable, Measure.map_apply he.measurable MeasurableSet.univ,
      preimage_univ, ← hmass]
    simp only [φ', r, markRetraction_markEmbedding]
  have hT : Measurable fun x => quantileTransport ν' φ' (a, x) :=
    (measurable_quantileTransport (hφ.comp (measurable_fst.prodMk (hr.comp measurable_snd)))).comp
      measurable_prodMk_left
  have hden : (ν.withDensity fun z => φ (a, z)) = ν.withDensity ((fun x => φ' (a, x)) ∘ e) := by
    congr 1
    funext z
    simp only [Function.comp_apply, φ', hre]
  have hcomp : (fun z => markTransport ν φ (a, z)) =
      r ∘ (fun x => quantileTransport ν' φ' (a, x)) ∘ e := rfl
  rw [hcomp, hden, ← Measure.map_map hr (hT.comp he.measurable),
    ← Measure.map_map hT he.measurable,
    Measure.map_withDensity_comp he.measurable.aemeasurable hφa.aemeasurable,
    map_withDensity_quantileTransport hmass', Measure.map_map hr he.measurable]
  have : r ∘ e = id := funext hre
  rw [this, Measure.map_id]

end StandardBorel

end ProbabilityTheory.MarkedPointProcess
