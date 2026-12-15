/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C187.C187PhysicalCutoff
public import LeanPool.C187.C187WindowFourierKernel
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Topology.UniformSpace.HeineCantor

/-! Compactness of the fixed configuration and frequency windows in Pass B. -/

@[expose] public section

open MeasureTheory Set FourierTransform
open scoped FourierTransform ENNReal

namespace C187.PassB

variable {N M : ℕ}

local notation "X" => Configuration N M
local notation "L²" => WindowConfigurationL2 N M

private abbrev window (N M : ℕ) (R : ℝ) : Set (Configuration N M) :=
  {x | ‖x‖ ≤ R}

private theorem isCompact_window (R : ℝ) : IsCompact (window N M R) := by
  simpa [window, Metric.closedBall, dist_zero_right] using
    (isCompact_closedBall (0 : X) R)

private theorem volume_window_ne_top (R : ℝ) :
    volume (window N M R) ≠ ∞ :=
  (isCompact_window R).measure_lt_top.ne

private noncomputable def windowScale (N M : ℕ) (R : ℝ) : ℝ :=
  ((volume (window N M R)) ^ (1 / 2 : ℝ)).toReal

private theorem integrableOn_window (R : ℝ) (u : L²) :
    IntegrableOn u (window N M R) volume := by
  let : IsFiniteMeasure (volume.restrict (window N M R)) :=
    isFiniteMeasure_restrict.2 (volume_window_ne_top R)
  exact memLp_one_iff_integrable.mp
    ((Lp.memLp u).restrict (s := window N M R) |>.mono_exponent (by norm_num))

private theorem integral_norm_window_le (R : ℝ) (u : L²) :
    (∫ x in window N M R, ‖u x‖) ≤ ‖u‖ * windowScale N M R := by
  have hm := (Lp.aestronglyMeasurable u).restrict (s := window N M R)
  have h := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (p := 1) (q := 2) (by norm_num) hm
  have hexp : 1 / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal = 1 / 2 := by norm_num
  rw [hexp, Measure.restrict_apply_univ, eLpNorm_one_eq_lintegral_eNorm hm] at h
  have hnorm : eLpNorm u 2 (volume.restrict (window N M R)) ≤ ‖u‖ₑ := by
    rw [Lp.eNorm_def]
    exact eLpNorm_restrict_le _ _ _ _
  have h' : (∫⁻ x in window N M R, ‖u x‖ₑ) ≤
      ‖u‖ₑ * volume (window N M R) ^ (1 / 2 : ℝ) := h.trans (by gcongr)
  have hfinite : ‖u‖ₑ * volume (window N M R) ^ (1 / 2 : ℝ) ≠ ∞ :=
    ENNReal.mul_ne_top (by finiteness : ‖u‖ₑ ≠ ∞)
    ((ENNReal.rpow_lt_top_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (volume_window_ne_top R)).ne)
  have hreal := ENNReal.toReal_mono hfinite h'
  rw [integral_norm_eq_lintegral_eNorm hm, windowScale]
  simpa only [ENNReal.toReal_mul, toReal_eNorm] using hreal

private noncomputable def bandlimited (S : ℝ) (u : L²) : L² :=
  configurationCutoff (measurableSet_configurationWindow S) u

private theorem integrable_bandlimited (S : ℝ) (u : L²) :
    Integrable (bandlimited S u) volume :=
  ((integrableOn_window S u).integrable_indicator (measurableSet_configurationWindow S)).congr
    (configurationCutoff_ae (measurableSet_configurationWindow S) u).symm

private noncomputable def windowPhase (ξ x : X) : ℂ :=
  (Real.fourierChar (inner ℝ ξ x) : Circle)

private theorem continuous_windowPhase :
    Continuous (fun p : X × X ↦ windowPhase p.1 p.2) :=
  continuous_subtype_val.comp (Real.continuous_fourierChar.comp continuous_inner)

private theorem norm_windowPhase (ξ x : X) : ‖windowPhase ξ x‖ = 1 := by
  exact Circle.norm_coe _

private noncomputable def inverseWindow (R S : ℝ) (u : L²) : BoundedContinuousFunction (window
    N M R) ℂ :=
  (Real.Lp.fourierTransformInv ((memLp_one_iff_integrable.mpr
      (integrable_bandlimited S u)).toLp _)).compContinuous
    ⟨Subtype.val, continuous_subtype_val⟩

private theorem inverseWindow_apply (R S : ℝ) (u : L²) (x : window N M R) :
    inverseWindow R S u x = ∫ ξ in window N M S, windowPhase ξ x * u ξ := by
  have h1 := memLp_one_iff_integrable.mpr (integrable_bandlimited S u)
  change Real.Lp.fourierTransformInv h1.toLp (x : X) = _
  have hBc := congrFun (Real.Lp.fourierTransformInv_toLp h1) (x : X)
  rw [hBc, Real.fourierInv_eq, ← integral_indicator (measurableSet_configurationWindow S)]
  apply integral_congr_ae
  filter_upwards [configurationCutoff_ae (measurableSet_configurationWindow S) u] with ξ hξ
  change bandlimited S u ξ = _ at hξ
  rw [hξ]
  by_cases h : ξ ∈ window N M S
  · rw [indicator_of_mem h, indicator_of_mem h]
    rfl
  · rw [indicator_of_notMem h, indicator_of_notMem h, smul_zero]

private theorem integrableOn_windowPhase_mul (S : ℝ) (u : L²) (x : X) :
    IntegrableOn (fun ξ ↦ windowPhase ξ x * u ξ) (window N M S) volume := by
  have hcont : Continuous (fun ξ : X ↦ windowPhase ξ x) :=
    continuous_windowPhase.comp (continuous_id.prodMk (continuous_const (y := x)))
  refine (integrable_norm_iff
    (hcont.aestronglyMeasurable.mul (integrableOn_window S u).aestronglyMeasurable)).mp ?_
  simpa only [Pi.mul_apply, norm_mul, norm_windowPhase, one_mul] using (integrableOn_window
      S u).norm

private theorem norm_inverseWindow_le (R S : ℝ) (u : L²) (x : window N M R) :
    ‖inverseWindow R S u x‖ ≤ ‖u‖ * windowScale N M S := by
  rw [inverseWindow_apply]
  refine (norm_integral_le_integral_norm _).trans ?_
  simpa only [norm_mul, norm_windowPhase, one_mul] using integral_norm_window_le S u

private theorem dist_inverseWindow_le (R S : ℝ) (u : L²) {δ : ℝ} (hδ : 0 ≤ δ)
    (x y : window N M R)
    (h : ∀ ξ ∈ window N M S, dist (windowPhase ξ x) (windowPhase ξ y) ≤ δ) :
    dist (inverseWindow R S u x) (inverseWindow R S u y) ≤
      δ * (‖u‖ * windowScale N M S) := by
  rw [dist_eq_norm, inverseWindow_apply, inverseWindow_apply,
    ← integral_sub (integrableOn_windowPhase_mul S u x) (integrableOn_windowPhase_mul S u y)]
  refine (norm_integral_le_integral_norm _).trans ?_
  calc
    _ ≤ ∫ ξ in window N M S, δ * ‖u ξ‖ := by
      apply integral_mono_ae
        ((integrableOn_windowPhase_mul S u x).sub (integrableOn_windowPhase_mul S u y)).norm
        ((integrableOn_window S u).norm.const_mul δ)
      filter_upwards [ae_restrict_mem (measurableSet_configurationWindow S)] with ξ hξ
      rw [Pi.sub_apply, ← sub_mul, norm_mul, ← dist_eq_norm]
      exact mul_le_mul_of_nonneg_right (h ξ hξ) (norm_nonneg _)
    _ ≤ _ := by
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (integral_norm_window_le S u) hδ

private theorem totallyBounded_inverseWindow (R S B : ℝ) :
    TotallyBounded (inverseWindow (N := N) (M := M) R S '' {u : L² | ‖u‖ ≤ B}) := by
  let : CompactSpace (window N M R) := isCompact_iff_compactSpace.mp (isCompact_window R)
  let : CompactSpace (window N M S) := isCompact_iff_compactSpace.mp (isCompact_window S)
  let A := inverseWindow (N := N) (M := M) R S '' {u : L² | ‖u‖ ≤ B}
  let C := max 0 B * windowScale N M S
  have hscale : 0 ≤ windowScale N M S := ENNReal.toReal_nonneg
  have hC : 0 ≤ C := mul_nonneg (le_max_left _ _) hscale
  change TotallyBounded A
  apply TotallyBounded.subset (s₂ := closure A) subset_closure
  apply IsCompact.totallyBounded
  apply BoundedContinuousFunction.arzela_ascoli (Metric.closedBall (0 : ℂ) C)
      (isCompact_closedBall _ _)
  · rintro _ x ⟨u, hu, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (norm_inverseWindow_le R S u x).trans
      (mul_le_mul_of_nonneg_right (le_trans hu (le_max_right _ _)) hscale)
  · have hcont : UniformContinuous (fun p : window N M S × window N M R ↦
        windowPhase (p.1 : X) (p.2 : X)) :=
      CompactSpace.uniformContinuous_of_continuous
        (continuous_windowPhase.comp ((continuous_subtype_val.comp continuous_fst).prodMk
          (continuous_subtype_val.comp continuous_snd)))
    apply UniformEquicontinuous.equicontinuous
    rw [Metric.uniformEquicontinuous_iff]
    intro ε hε
    let η := ε / (C + 1)
    have hη : 0 < η := div_pos hε (by linarith)
    obtain ⟨δ, hδ, hclose⟩ := Metric.uniformContinuous_iff.mp hcont η hη
    refine ⟨δ, hδ, ?_⟩
    rintro x y hxy ⟨f, u, hu, rfl⟩
    have hkernel (ξ : X) (hξ : ξ ∈ window N M S) :
        dist (windowPhase ξ (x : X)) (windowPhase ξ (y : X)) ≤ η := by
      apply le_of_lt
      apply hclose (a := (⟨ξ, hξ⟩, x)) (b := (⟨ξ, hξ⟩, y))
      simpa only [Prod.dist_eq, dist_self, max_eq_right dist_nonneg] using hxy
    refine (dist_inverseWindow_le R S u hη.le x y hkernel).trans_lt ?_
    calc
      _ ≤ η * C := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (le_trans hu (le_max_right _ _)) hscale) hη.le
      _ < η * (C + 1) := mul_lt_mul_of_pos_left (lt_add_one _) hη
      _ = ε := div_mul_cancel₀ _ (by linarith)

private theorem doubleCutoff_ae (R S : ℝ) (u : L²) :
    ∀ᵐ x ∂volume,
      (∀ hx : x ∈ window N M R,
        configurationDoubleCutoff R S u x = inverseWindow R S (𝓕 u) ⟨x, hx⟩) ∧
      (x ∉ window N M R → configurationDoubleCutoff R S u x = 0) := by
  let v : L² := bandlimited S (𝓕 u)
  have hv := integrable_bandlimited S (𝓕 u)
  filter_upwards [configurationCutoff_ae (measurableSet_configurationWindow R) (𝓕⁻ v),
    fourierInv_l2_ae_eq_integral v hv] with x hc hf
  change configurationDoubleCutoff R S u x = _ at hc
  refine ⟨fun hx ↦ ?_, fun hx ↦ hc.trans (indicator_of_notMem hx _)⟩
  rw [hc, indicator_of_mem hx, hf]
  have h1 := memLp_one_iff_integrable.mpr hv
  exact (congrFun (Real.Lp.fourierTransformInv_toLp h1) x).symm

private theorem dist_doubleCutoff_le (R S : ℝ) (u v : L²) :
    dist (configurationDoubleCutoff R S u) (configurationDoubleCutoff R S v) ≤
      dist (inverseWindow R S (𝓕 u)) (inverseWindow R S (𝓕 v)) * windowScale N M R := by
  let d : L² := configurationDoubleCutoff R S u - configurationDoubleCutoff R S v
  let b := dist (inverseWindow R S (𝓕 u)) (inverseWindow R S (𝓕 v))
  have hR := measurableSet_configurationWindow (N := N) (M := M) R
  have hEq : (window N M R).indicator (fun x ↦ d x) =ᵐ[volume] (fun x ↦ d x) := by
    filter_upwards [doubleCutoff_ae R S u, doubleCutoff_ae R S v,
      Lp.coeFn_sub (configurationDoubleCutoff R S u) (configurationDoubleCutoff R S v)]
      with x hu hv hd
    by_cases hx : x ∈ window N M R
    · exact indicator_of_mem hx _
    · change d x = _ at hd
      rw [indicator_of_notMem hx, hd, Pi.sub_apply, hu.2 hx, hv.2 hx, sub_zero]
  have hpt : ∀ᵐ x ∂(volume.restrict (window N M R)), ‖d x‖ₑ ≤ ENNReal.ofReal b := by
    filter_upwards [ae_restrict_mem hR, ae_restrict_of_ae (doubleCutoff_ae R S u),
      ae_restrict_of_ae (doubleCutoff_ae R S v),
      ae_restrict_of_ae (Lp.coeFn_sub (configurationDoubleCutoff R S u)
        (configurationDoubleCutoff R S v))] with x hx hu hv hd
    change d x = _ at hd
    rw [hd, Pi.sub_apply, hu.1 hx, hv.1 hx, ← ofReal_norm, ← dist_eq_norm]
    exact ENNReal.ofReal_le_ofReal (BoundedContinuousFunction.dist_coe_le_dist
      (f := inverseWindow R S (𝓕 u)) (g := inverseWindow R S (𝓕 v))
      (⟨x, hx⟩ : window N M R))
  have h := eLpNorm_le_of_ae_eNorm_bound (p := 2) (Lp.aestronglyMeasurable d).restrict hpt
  have he : (2 : ℝ≥0∞).toReal⁻¹ = 1 / 2 := by norm_num
  rw [smul_eq_mul, he, Measure.restrict_apply_univ] at h
  have ht : ENNReal.ofReal b * volume (window N M R) ^ (1 / 2 : ℝ) ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    ((ENNReal.rpow_lt_top_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (volume_window_ne_top R)).ne)
  have hreal := ENNReal.toReal_mono ht h
  rw [dist_eq_norm]
  change ‖d‖ ≤ b * windowScale N M R
  rw [Lp.norm_def, ← eLpNorm_congr_ae hEq,
    eLpNorm_indicator_eq_eLpNorm_restrict hR.nullMeasurableSet]
  have hb : 0 ≤ b := dist_nonneg
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal hb, windowScale] using hreal

private theorem totallyBounded_range_of_dist_le
    {ι α β : Type*} [PseudoMetricSpace α] [PseudoMetricSpace β]
    (F : ι → α) (G : ι → β) (hF : TotallyBounded (range F))
    {C : ℝ} (hC : 0 ≤ C) (hle : ∀ i j, dist (G i) (G j) ≤ dist (F i) (F j) * C) :
    TotallyBounded (range G) := by
  refine Metric.totallyBounded_iff.2 fun ε hε ↦ ?_
  let η := ε / (C + 1)
  have hη : 0 < η := div_pos hε (by linarith)
  obtain ⟨t, ht, hfin, hcover⟩ := Metric.finite_approx_of_totallyBounded hF η hη
  let select (a : t) : ι := Classical.choose (ht a.property)
  let := hfin.fintype
  refine ⟨range (G ∘ select), finite_range _, ?_⟩
  rintro _ ⟨i, rfl⟩
  obtain ⟨a, ha, hia⟩ := mem_iUnion₂.mp (hcover (mem_range_self i))
  let j := select ⟨a, ha⟩
  have hj : F j = a := Classical.choose_spec (ht ha)
  refine mem_iUnion₂.mpr ⟨G j, ⟨(⟨a, ha⟩ : t), rfl⟩, ?_⟩
  apply Metric.mem_ball.mpr
  calc
    _ ≤ dist (F i) (F j) * C := hle i j
    _ ≤ η * C := mul_le_mul_of_nonneg_right (by simpa only [hj] using (Metric.mem_ball.mp
        hia).le) hC
    _ < η * (C + 1) := mul_lt_mul_of_pos_left (lt_add_one _) hη
    _ = ε := div_mul_cancel₀ _ (by linarith)

/-- For fixed windows the exact double cutoff sends each L² norm sublevel into
a set with compact closure. -/
theorem isCompact_closure_configurationDoubleCutoff (R S B : ℝ) :
    IsCompact (closure (configurationDoubleCutoff (N := N) (M := M) R S ''
      {u : L² | ‖u‖ ≤ B})) := by
  let U : Set L² := {u | ‖u‖ ≤ B}
  let F : U → BoundedContinuousFunction (window N M R) ℂ :=
    fun u ↦ inverseWindow R S (𝓕 (u : L²))
  let G : U → L² := fun u ↦ configurationDoubleCutoff R S (u : L²)
  have hF : TotallyBounded (range F) := by
    refine (totallyBounded_inverseWindow (N := N) (M := M) R S B).subset ?_
    rintro _ ⟨u, rfl⟩
    refine ⟨𝓕 (u : L²), ?_, rfl⟩
    change ‖𝓕 (u : L²)‖ ≤ B
    rw [Lp.norm_fourier_eq]
    exact u.property
  have hd (u v : U) : dist (G u) (G v) ≤ dist (F u) (F v) * windowScale N M R :=
    dist_doubleCutoff_le R S (u : L²) (v : L²)
  have hG : TotallyBounded (range G) :=
    totallyBounded_range_of_dist_le F G hF ENNReal.toReal_nonneg hd
  have hCompact : IsCompact (closure (range G)) :=
    hG.closure.isCompact_of_isClosed isClosed_closure
  change IsCompact (closure (configurationDoubleCutoff R S '' U))
  rwa [Set.image_eq_range]


end C187.PassB

end
