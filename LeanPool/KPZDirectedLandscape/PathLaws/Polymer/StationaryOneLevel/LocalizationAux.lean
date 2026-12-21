/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KH.StationaryOneLevelLocalization.IsCutoffProfile
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KH.StationaryOneLevelLocalization.CutoffScale
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KH.StationaryOneLevelLocalization.ScaledCutoff
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KH.StationaryOneLevelLocalization.IsTerminalCutoff
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KH.StationaryOneLevelLocalization.SmoothWeight
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KH.StationaryOneLevelLocalization.Velocity
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KH.StationaryOneLevelLocalization.SmoothCutoffDomain
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KH.StationaryOneLevelLocalization.SmoothCutoff
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KH.StationaryOneLevelLocalization.SmoothZ
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KH.StationaryOneLevelLocalization.SmoothF
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KH.StationaryOneLevelLocalization.SmoothDensity
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KH.StationaryOneLevelLocalization.SmoothQ
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KH.StationaryOneLevelLocalization.SmoothEndpoint
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KH.StationaryOneLevelLocalization.SmoothRemainder
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KH.StationaryOneLevelLocalization.SmoothG
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KH.StationaryOneLevelLocalization.HalfTilt
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KH.StationaryOneLevelLocalization.HasSmoothFreeEnergyDerivative
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KH.StationaryOneLevelLocalization.IsProbabilityDensity

public import LeanPool.KPZDirectedLandscape.PathLaws.Polymer.StationaryOneLevel.Basic
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.Calculus.FDeriv.Measurable
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! # Localization aux -/

@[expose] public section

/-!
Smooth absolute-terminal localization for the pinned ZH-E6 proof,
§7.4, §7.9–10, equations (6)–(9), (13)–(14), (26)–(39).
Integral and logarithm definitions are guarded. A local derivative is stated
as a relation between germs.
-/

open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal ContDiff

namespace PathLaws.StationaryOneLevel






































/-- The standard smooth monotone cutoff can be chosen; pinned ZH-E6 §1, before (6). -/
theorem exists_cutoff_profile_provider : ∃ χ : ℝ → ℝ, is_cutoff_profile χ := by
  -- Compose the standard smooth transition with a decreasing even quadratic.
  refine ⟨fun r => Real.smoothTransition ((4 - r ^ 2) / 3), ?_⟩
  refine ⟨Real.smoothTransition.contDiff.comp
    ((contDiff_const.sub (contDiff_id.pow 2)).div_const 3), ?_, ?_, ?_, ?_, ?_⟩
  · intro r
    simp only [neg_sq]
  · intro r
    exact ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  · intro r hr
    apply Real.smoothTransition.one_of_one_le
    have h := abs_le.mp hr
    nlinarith only [h.1, h.2]
  · intro r hr
    apply Real.smoothTransition.zero_of_nonpos
    have h : 4 ≤ r ^ 2 := by nlinarith only [hr, sq_abs r]
    linarith only [h]
  · intro x hx y hy hxy
    apply Real.smoothTransition.monotone
    have h : x ^ 2 ≤ y ^ 2 := pow_le_pow_left₀ hx hxy 2
    linarith only [h]

/-- The absolute scaled profile has the required range, plateau, compact support,
monotonicity in scale, and `C/L` derivative bound; pinned ZH-E6 §7.4. -/
theorem scaled_cutoff_properties_provider (A : ℝ≥0) (χ : ℝ → ℝ) (hχ : is_cutoff_profile χ) :
    (∀ L : CutoffScale A, is_terminal_cutoff A (scaledCutoff χ L)) ∧
    (∀ r : ℝ, Monotone (fun L : CutoffScale A => scaledCutoff χ L r)) ∧
    (∀ r : ℝ, Tendsto (fun L : CutoffScale A => scaledCutoff χ L r)
      (Filter.comap Subtype.val atTop) (𝓝 1)) ∧
    ∃ C : ℝ, ∀ (L : CutoffScale A) (r : ℝ), |deriv (scaledCutoff χ L) r| ≤ C / L.val := by
  have hLpos (L : CutoffScale A) : 0 < L.val :=
    (add_pos_of_nonneg_of_pos A.coe_nonneg zero_lt_one).trans L.property
  -- The fixed profile and its derivative vanish outside a compact interval.
  have hcomp : HasCompactSupport χ := by
    refine HasCompactSupport.intro (isCompact_Icc (a := (-2 : ℝ)) (b := 2)) ?_
    intro r hr
    apply hχ.2.2.2.2.1 r
    have h : ¬ (-2 ≤ r ∧ r ≤ 2) := hr
    rcases lt_or_ge r (-2) with hneg | hneg
    · rw [abs_of_neg (by linarith only [hneg])]
      linarith only [hneg]
    · rw [abs_of_nonneg (by have := not_and.mp h hneg; linarith only [this])]
      have := not_and.mp h hneg
      exact (lt_of_not_ge this).le
  have hdiff : Differentiable ℝ χ := hχ.1.differentiable (by simp)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro L
    refine ⟨hχ.1.comp (contDiff_id.div_const L.val), fun r => hχ.2.2.1 _, ?_, ?_⟩
    · left
      have h := hcomp.comp_homeomorph (Homeomorph.mulRight₀ L.val⁻¹ (inv_ne_zero (hLpos L).ne'))
      change HasCompactSupport (fun r => χ (r / L.val))
      simpa only [Function.comp_def, Homeomorph.coe_mulRight₀, div_eq_mul_inv] using h
    · intro a ha t ht
      apply hχ.2.2.2.1
      rw [abs_div, abs_of_pos (hLpos L), div_le_one (hLpos L)]
      have h := abs_le.mpr ha
      calc
        |a + t| ≤ |a| + |t| := abs_add_le _ _
        _ ≤ (A : ℝ) + 1 := add_le_add h (by rw [abs_of_pos ht.1]; exact ht.2.le)
        _ ≤ L.val := L.property.le
  · intro r L K hLK
    -- Evenness reduces scale monotonicity to the positive half-line.
    have he (s : ℝ) : χ s = χ |s| := by
      rcases le_or_gt 0 s with hs | hs
      · rw [abs_of_nonneg hs]
      · rw [abs_of_neg hs, hχ.2.1 s]
    change χ (r / L.val) ≤ χ (r / K.val)
    rw [he (r / L.val), he (r / K.val), abs_div, abs_div,
      abs_of_pos (hLpos L), abs_of_pos (hLpos K)]
    exact hχ.2.2.2.2.2 (div_nonneg (abs_nonneg r) (hLpos K).le)
      (div_nonneg (abs_nonneg r) (hLpos L).le)
      (div_le_div_of_nonneg_left (abs_nonneg r) (hLpos L) hLK)
  · intro r
    -- For each terminal coordinate the cutoff is eventually exactly one.
    apply tendsto_const_nhds.congr'
    apply Filter.eventually_comap.mpr
    filter_upwards [eventually_ge_atTop |r|] with s hs L hLs
    change (1 : ℝ) = χ (r / L.val)
    symm
    apply hχ.2.2.2.1
    rw [abs_div, abs_of_pos (hLpos L), div_le_one (hLpos L)]
    exact hLs ▸ hs
  · obtain ⟨C, hC⟩ := (hχ.1.continuous_deriv (by simp)).bounded_above_of_compact_support hcomp.deriv
    refine ⟨C, fun L r => ?_⟩
    have hd := (hdiff.differentiableAt.hasDerivAt.comp r ((hasDerivAt_id r).div_const L.val))
    have he : deriv (scaledCutoff χ L) r = deriv χ (r / L.val) / L.val := by
      change deriv (fun r => χ (r / L.val)) r = _
      simpa only [Function.comp_def, id_eq, one_div, div_eq_mul_inv, one_mul] using hd.deriv
    rw [he, abs_div, abs_of_pos (hLpos L)]
    exact div_le_div_of_nonneg_right (by simpa only [Real.norm_eq_abs] using hC (r / L.val)) (hLpos
      L).le

/-- At positive scale the mollified path and its spatial noise are continuous;
pinned ZH-E6 §7.3, (4). -/
theorem continuous_environment_noise {β : PositiveReal} {φ : ℝ → ℝ} (hφ : is_mollifier φ)
    (M : Model β φ) (ε : PositiveReal) (i : Fin 2) :
    Continuous (environment M ⟨ε.val, ε.property.le⟩ i) ∧ Continuous (noise M ε i) := by
  let B : Fin 2 → C(ℝ, ℝ) := originalPath M
  have hp : Continuous (fun t : ℝ => (B, t)) := continuous_const.prodMk continuous_id
  have he := (continuous_apply i).comp ((continuous_mollification_provider φ hφ ε).2.1.comp hp)
  have hn := (continuous_apply i).comp ((continuous_mollification_provider φ hφ ε).2.2.1.comp hp)
  refine ⟨?_, hn⟩
  change Continuous (fun t => environment M ⟨ε.val, ε.property.le⟩ i t)
  simp only [environment, ε.property.ne', ↓reduceDIte, mollifiedEnvironment]
  exact he

/-- The convolution derivative is the pathwise noise insertion;
pinned ZH-E6 §7.3, (4). -/
theorem environment_hasDerivAt {β : PositiveReal} {φ : ℝ → ℝ} (hφ : is_mollifier φ)
    (M : Model β φ) (ε : PositiveReal) (i : Fin 2) (t : ℝ) :
    HasDerivAt (environment M ⟨ε.val, ε.property.le⟩ i) (noise M ε i t) t := by
  have h := (continuous_mollification_provider φ hφ ε).2.2.2 (originalPath M) i t
  change HasDerivAt (fun u => environment M ⟨ε.val, ε.property.le⟩ i u) (noise M ε i t) t
  simpa only [environment, ε.property.ne', ↓reduceDIte, mollifiedEnvironment, noise,
    originalPath, ContinuousMap.coe_mk] using h

/-- Smooth terminal weights are continuous in the endpoint;
pinned ZH-E6 §7.3–4, (5a)–(6). -/
theorem continuous_smoothWeight {β : PositiveReal} {φ : ℝ → ℝ} (hφ : is_mollifier φ)
    (M : Model β φ) (ε : PositiveReal) (χ : ℝ → ℝ) (hχ : Continuous χ) (a : ℝ) (ℓ : Tilt β) :
    Continuous (smoothWeight M ε χ a ℓ) := by
  have he (i : Fin 2) := (continuous_environment_noise hφ M ε i).1
  have hh : Continuous (hamiltonian (environment M ⟨ε.val, ε.property.le⟩) a 0) := by
    change Continuous (fun t => environment M ⟨ε.val, ε.property.le⟩ 1 (a + t) +
      (environment M ⟨ε.val, ε.property.le⟩ 0 (a + t) - environment M ⟨ε.val, ε.property.le⟩ 0 a))
    exact ((he 1).comp (continuous_const.add continuous_id)).add
      (((he 0).comp (continuous_const.add continuous_id)).sub continuous_const)
  exact (hχ.comp (continuous_const.add continuous_id)).mul
    (Real.continuous_exp.comp ((continuous_const.mul continuous_id).add
      (continuous_const.mul (hh.sub continuous_id))))

/-- The spatial Hamiltonian insertion is continuous for a smooth mollifier;
pinned ZH-E6 §7.3, (5). -/
theorem continuous_velocity {β : PositiveReal} {φ : ℝ → ℝ} (hφ : is_mollifier φ)
    (M : Model β φ) (ε : PositiveReal) (a : ℝ) : Continuous (velocity M ε a) := by
  exact (((continuous_environment_noise hφ M ε 0).2.comp
    (continuous_const.add continuous_id)).sub continuous_const).add
      ((continuous_environment_noise hφ M ε 1).2.comp (continuous_const.add continuous_id))

/-- Spatial differentiation of the localized weight retains the derivative
of the absolute cutoff; pinned ZH-E6 (26)–(27). -/
theorem smoothWeight_hasDerivAt {β : PositiveReal} {φ : ℝ → ℝ} (hφ : is_mollifier φ)
    (M : Model β φ) (ε : PositiveReal) (χ : ℝ → ℝ) (hχ : ContDiff ℝ ∞ χ) (a t : ℝ) :
    HasDerivAt (fun u => smoothWeight M ε χ u (zeroTilt β) t)
      (deriv χ (a + t) * smoothWeight M ε (fun _ => 1) a (zeroTilt β) t +
        β.val * smoothWeight M ε χ a (zeroTilt β) t * velocity M ε a t) a := by
  have hshift (i : Fin 2) := (environment_hasDerivAt hφ M ε i (a + t)).comp a
    ((hasDerivAt_id a).add_const t)
  have hH := ((hshift 1).add ((hshift 0).sub (environment_hasDerivAt hφ M ε 0 a))).sub_const t
  have hd := (((hχ.differentiable (by simp)).differentiableAt.hasDerivAt.comp a
    ((hasDerivAt_id a).add_const t))).mul ((hH.const_mul β.val).exp)
  simp only [mul_one] at hd
  simp only [smoothWeight, zeroTilt, zero_mul, zero_add, one_mul]
  convert hd using 1
  · rfl
  · simp only [velocity, hamiltonian, ↓reduceIte, Function.comp_apply, Pi.add_apply, Pi.sub_apply,
    id_eq]
    ring

/-- The physical and reference densities agree after including the reference
exponential factor; pinned ZH-E6 (14). -/
theorem smoothDensity_reference_mul {β : PositiveReal} {φ : ℝ → ℝ} {M : Model β φ}
    {ε : PositiveReal} {A : ℝ≥0} (χ : SmoothCutoff M ε A) (a : Icc (-(A : ℝ)) A) (t : ℝ) :
    β.val * Real.exp (-β.val * t) * smoothDensity χ a t =
      smoothWeight M ε χ.val a (zeroTilt β) t / smoothZ χ a (zeroTilt β) := by
  have he : Real.exp (-β.val * t) *
      Real.exp (β.val * hamiltonian (environment M ⟨ε.val, ε.property.le⟩) a 0 t) =
      Real.exp (β.val * (hamiltonian (environment M ⟨ε.val, ε.property.le⟩) a 0 t - t)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  change β.val * Real.exp (-β.val * t) *
    (χ.val (a + t) * Real.exp (β.val * hamiltonian (environment M ⟨ε.val, ε.property.le⟩) a 0 t) /
      (β.val * smoothZ χ a (zeroTilt β))) = _
  calc
    _ = β.val * (χ.val (a + t) * (Real.exp (-β.val * t) *
        Real.exp (β.val * hamiltonian (environment M ⟨ε.val, ε.property.le⟩) a 0 t))) /
        (β.val * smoothZ χ a (zeroTilt β)) := by ring
    _ = χ.val (a + t) * (Real.exp (-β.val * t) *
        Real.exp (β.val * hamiltonian (environment M ⟨ε.val, ε.property.le⟩) a 0 t)) /
        smoothZ χ a (zeroTilt β) := mul_div_mul_left _ _ β.property.ne'
    _ = _ := by rw [he]; simp only [smoothWeight, zeroTilt, zero_mul, zero_add]

/-- A guarded cutoff has a nonnegative normalized reference density;
pinned ZH-E6 §7.4, (8), (14). -/
theorem smoothDensity_probability {β : PositiveReal} {φ : ℝ → ℝ} {M : Model β φ}
    {ε : PositiveReal} {A : ℝ≥0} (χ : SmoothCutoff M ε A) (a : Icc (-(A : ℝ)) A) :
    is_probability_density (reference β 0) (smoothDensity χ a) := by
  have hZ : 0 < smoothZ χ a (zeroTilt β) := (χ.property.2 a (zeroTilt β)).2.2.2.2
  have hrm : Measurable (fun t : ℝ => ENNReal.ofReal (β.val * Real.exp (-β.val * t))) := by fun_prop
  have hrn (t : ℝ) : 0 ≤ β.val * Real.exp (-β.val * t) := mul_nonneg β.property.le (Real.exp_nonneg
    _)
  have hrfin : ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)),
      ENNReal.ofReal (β.val * Real.exp (-β.val * t)) < (⊤ : ℝ≥0∞) := Eventually.of_forall fun _
        => ENNReal.ofReal_lt_top
  have hdi : Integrable (smoothDensity χ a) (reference β 0) := by
    change Integrable _ ((volume.restrict (Ioi (0 : ℝ))).withDensity _)
    rw [integrable_withDensity_iff hrm hrfin]
    have hw := ((χ.property.2 a (zeroTilt β)).1).div_const (smoothZ χ a (zeroTilt β))
    convert hw using 1
    ext t
    rw [ENNReal.toReal_ofReal (hrn t), mul_comm, smoothDensity_reference_mul]
  refine ⟨fun t => div_nonneg (mul_nonneg (χ.property.1.2.1 _).1 (Real.exp_nonneg _))
    (mul_pos β.property hZ).le, hdi, ?_⟩
  change (∫ t, smoothDensity χ a t ∂(volume.restrict (Ioi (0 : ℝ))).withDensity _) = 1
  rw [integral_withDensity_eq_integral_toReal_smul hrm hrfin]
  simp only [ENNReal.toReal_ofReal (hrn _), smul_eq_mul, smoothDensity_reference_mul]
  rw [integral_div]
  exact div_self hZ.ne'

/-- The positive normalization identifies the exact integrability domain of
localized insertions; pinned ZH-E6 §7.4, (8)–(9). -/
theorem integrable_smoothQ_iff {β : PositiveReal} {φ : ℝ → ℝ} {M : Model β φ}
    {ε : PositiveReal} {A : ℝ≥0} (χ : SmoothCutoff M ε A) (a : Icc (-(A : ℝ)) A) (g : ℝ → ℝ) :
    Integrable g (smoothQ χ a) ↔
      IntegrableOn (fun t => smoothWeight M ε χ.val a (zeroTilt β) t * g t) (Ioi 0) := by
  have hp := smoothDensity_probability χ a
  have hZ : smoothZ χ a (zeroTilt β) ≠ 0 := ((χ.property.2 a (zeroTilt β)).2.2.2.2).ne'
  change Integrable g ((reference β 0).withDensity _) ↔ _
  rw [integrable_withDensity_iff_integrable_smul₀' hp.2.1.aemeasurable.ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (hp.1 _), smul_eq_mul]
  change Integrable _ ((volume.restrict (Ioi (0 : ℝ))).withDensity _) ↔ _
  rw [integrable_withDensity_iff_integrable_smul' (by fun_prop)
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  have hrn (t : ℝ) : 0 ≤ β.val * Real.exp (-β.val * t) := mul_nonneg β.property.le (Real.exp_nonneg
    _)
  simp only [ENNReal.toReal_ofReal (hrn _), smul_eq_mul, ← mul_assoc, smoothDensity_reference_mul,
    div_mul_eq_mul_div, IntegrableOn]
  constructor
  · intro h
    convert h.mul_const (smoothZ χ a (zeroTilt β)) using 1
    ext t
    exact (div_mul_cancel₀ _ hZ).symm
  · exact fun h => h.div_const _

/-- Integrating against the localized law is integrating the normalized
physical weight; pinned ZH-E6 (8), (14). -/
theorem integral_smoothQ {β : PositiveReal} {φ : ℝ → ℝ} {M : Model β φ}
    {ε : PositiveReal} {A : ℝ≥0} (χ : SmoothCutoff M ε A) (a : Icc (-(A : ℝ)) A) (g : ℝ → ℝ)
    (hg : Integrable g (smoothQ χ a)) :
    IntegrableOn (fun t => smoothWeight M ε χ.val a (zeroTilt β) t * g t) (Ioi 0) ∧
    (∫ t, g t ∂smoothQ χ a) = (∫ t in Ioi 0, smoothWeight M ε χ.val a (zeroTilt β) t * g t) /
      smoothZ χ a (zeroTilt β) := by
  refine ⟨(integrable_smoothQ_iff χ a g).mp hg, ?_⟩
  have hp := smoothDensity_probability χ a
  change (∫ t, g t ∂(reference β 0).withDensity _) = _
  rw [integral_withDensity_eq_integral_toReal_smul₀ hp.2.1.aemeasurable.ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (hp.1 _), smul_eq_mul]
  change (∫ t, smoothDensity χ a t * g t ∂(volume.restrict (Ioi (0 : ℝ))).withDensity _) = _
  rw [integral_withDensity_eq_integral_toReal_smul (by fun_prop)
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  have hrn (t : ℝ) : 0 ≤ β.val * Real.exp (-β.val * t) := mul_nonneg β.property.le (Real.exp_nonneg
    _)
  simp only [ENNReal.toReal_ofReal (hrn _), smul_eq_mul, ← mul_assoc, smoothDensity_reference_mul,
    div_mul_eq_mul_div, integral_div]

/-- Localized endpoint laws are probabilities, with all insertions integrable;
pinned ZH-E6 §7.4, (8)–(9). -/
theorem smoothQ_probability_provider {β : PositiveReal} {φ : ℝ → ℝ} {M : Model β φ}
    {ε : PositiveReal} {A : ℝ≥0} (χ : SmoothCutoff M ε A) (a : Icc (-(A : ℝ)) A) :
    (∀ t, 0 ≤ smoothDensity χ a t) ∧ Integrable (smoothDensity χ a) (reference β 0) ∧
    (∫ t, smoothDensity χ a t ∂reference β 0) = 1 ∧ IsProbabilityMeasure (smoothQ χ a) ∧
    Integrable (fun t : ℝ => t) (smoothQ χ a) ∧ Integrable (velocity M ε a) (smoothQ χ a) := by
  obtain ⟨hn, hi, hm⟩ := smoothDensity_probability χ a
  have hprob : IsProbabilityMeasure (smoothQ χ a) := by
    constructor
    change ((reference β 0).withDensity _ Set.univ) = 1
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall hn), hm, ENNReal.ofReal_one]
  refine ⟨hn, hi, hm, hprob, ?_, ?_⟩
  · rw [integrable_smoothQ_iff]
    simpa only [mul_comm] using (χ.property.2 a (zeroTilt β)).2.1
  · -- Even without smoothness of φ, its derivative and hence the noise are measurable.
    have hmnoise (i : Fin 2) : Measurable (noise M ε i) := by
      have hs : Measurable (fun z : ℝ × ℝ => slopeIntegrand φ ε M.val i z.1 z.2) :=
        (measurable_const.mul ((measurable_deriv φ).comp
        ((measurable_fst.sub measurable_snd).div_const ε.val))).mul
        ((M.property.1 i).measurable.comp measurable_snd)
      exact hs.stronglyMeasurable.integral_prod_right'.measurable
    have hmv : Measurable (velocity M ε a) :=
      ((hmnoise 0).comp (measurable_const.add measurable_id)).sub_const _ |>.add
        ((hmnoise 1).comp (measurable_const.add measurable_id))
    rw [integrable_smoothQ_iff]
    apply (integrable_norm_iff
      ((χ.property.2 a (zeroTilt β)).1.aestronglyMeasurable.mul hmv.aestronglyMeasurable)).mp
    have hw (t : ℝ) : 0 ≤ smoothWeight M ε χ.val a (zeroTilt β) t :=
      mul_nonneg (χ.property.1.2.1 _).1 (Real.exp_nonneg _)
    simpa only [IntegrableOn, Pi.mul_apply, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw _),
      mul_comm]
      using (χ.property.2 a (zeroTilt β)).2.2.1

/-- Endpoint integration by parts retains the lower boundary and the inverse ratio;
pinned ZH-E6 §7.9, (29). -/
theorem smooth_endpoint_identity_provider {β : PositiveReal} {φ : ℝ → ℝ} (hφ : is_mollifier φ)
    (M : PolynomialModel β φ) (ε : PositiveReal) (A : ℝ≥0) (χ : SmoothCutoff M.val ε A)
    (a : Icc (-(A : ℝ)) A) :
    Integrable (fun t => noise M.val ε 0 (a + t) + noise M.val ε 1 (a + t)) (smoothQ χ a) ∧
    smoothRemainder χ a = 1 - smoothG χ a / β.val -
      ∫ t, noise M.val ε 0 (a + t) + noise M.val ε 1 (a + t) ∂smoothQ χ a := by
  let W := smoothWeight M.val ε χ.val a (zeroTilt β)
  let E := smoothWeight M.val ε (fun _ => 1) a (zeroTilt β)
  let s (t : ℝ) := noise M.val ε 0 (a + t) + noise M.val ε 1 (a + t)
  let dW (t : ℝ) := deriv χ.val (a + t) * E t + β.val * (W t * (s t - 1))
  have hp := smoothQ_probability_provider χ a
  have : IsProbabilityMeasure (smoothQ χ a) := hp.2.2.2.1
  have hsi : Integrable s (smoothQ χ a) := by
    convert hp.2.2.2.2.2.add (integrable_const (noise M.val ε 0 a)) using 1
    funext t
    dsimp only [s, Pi.add_apply, velocity]
    ring
  have hwi : IntegrableOn W (Ioi 0) := (χ.property.2 a (zeroTilt β)).1
  have hji := (integrable_smoothQ_iff χ a s).mp hsi
  have hri := (χ.property.2 a (zeroTilt β)).2.2.2.1
  have hjr : IntegrableOn (fun t => W t * (s t - 1)) (Ioi 0) := by
    apply (hji.sub hwi).congr_fun _ measurableSet_Ioi
    intro t _
    dsimp only [Pi.sub_apply, W]
    ring
  have hdi : IntegrableOn dW (Ioi 0) := hri.add (hjr.const_mul β.val)
  -- Differentiate in the endpoint, including the deterministic exponential decay.
  have hd (t : ℝ) : HasDerivAt W (dW t) t := by
    have hshift (i : Fin 2) := (environment_hasDerivAt hφ M.val ε i (a + t)).comp t
      ((hasDerivAt_id t).const_add a.val)
    have hH := ((hshift 1).add ((hshift 0).sub_const
      (environment M.val ⟨ε.val, ε.property.le⟩ 0 a))).sub (hasDerivAt_id t)
    have h := ((χ.property.1.1.differentiable (by simp)).differentiableAt.hasDerivAt.comp t
      ((hasDerivAt_id t).const_add a.val)).mul ((hH.const_mul β.val).exp)
    dsimp only [W, dW, E, s]
    simp only [smoothWeight, zeroTilt, zero_mul, zero_add, one_mul]
    convert h using 1
    · funext r
      simp only [smoothWeight, zero_mul, zero_add, hamiltonian, ↓reduceIte,
        Function.comp_apply, Pi.mul_apply, Pi.add_apply, Pi.sub_apply, id_eq]
    · simp only [hamiltonian, ↓reduceIte, Function.comp_apply, Pi.add_apply, Pi.sub_apply, id_eq,
        mul_one]
      ring
  -- Continuity extends the short-interval plateau to its lower endpoint.
  have hχa : χ.val a = 1 := by
    have hc : IsClosed {t : ℝ | χ.val (a + t) = 1} := isClosed_eq
      (χ.property.1.1.continuous.comp (continuous_const.add continuous_id)) continuous_const
    have hs : Ioo (0 : ℝ) 1 ⊆ {t : ℝ | χ.val (a + t) = 1} :=
      fun t ht => χ.property.1.2.2.2 a a.property t ht
    have hzero : (0 : ℝ) ∈ closure (Ioo (0 : ℝ) 1) := by
      rw [closure_Ioo zero_ne_one]
      exact ⟨le_rfl, zero_le_one⟩
    simpa only [mem_ofPred_eq, add_zero] using (closure_minimal hs hc) hzero
  have hW0 : W 0 = Real.exp (β.val * environment M.val ⟨ε.val, ε.property.le⟩ 1 a) := by
    simp only [W, smoothWeight, hamiltonian, zeroTilt, zero_mul, zero_add, add_zero, sub_self,
      ↓reduceIte, sub_zero, hχa, one_mul]
  -- The integrable weight and derivative have zero upper boundary; FTC retains W(0).
  have htop := tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi (fun t _ => hd t) hdi hwi
  have hFTC := integral_Ioi_of_hasDerivAt_of_tendsto' (fun t _ => hd t) hdi htop
  rw [hW0, zero_sub] at hFTC
  dsimp only [dW] at hFTC
  rw [integral_add hri (hjr.const_mul β.val), integral_const_mul] at hFTC
  simp_rw [mul_sub, mul_one] at hFTC
  rw [integral_sub hji hwi] at hFTC
  refine ⟨hsi, ?_⟩
  rw [(integral_smoothQ χ a _ hsi).2]
  change (β.val * smoothZ χ a (zeroTilt β))⁻¹ * _ =
    1 - (Real.exp (β.val * environment M.val ⟨ε.val, ε.property.le⟩ 1 a) /
      smoothZ χ a (zeroTilt β)) / β.val - _ / smoothZ χ a (zeroTilt β)
  have hZ : smoothZ χ a (zeroTilt β) ≠ 0 := ((χ.property.2 a (zeroTilt β)).2.2.2.2).ne'
  change (∫ t in Ioi 0, deriv χ.val (a + t) * E t) + β.val *
    ((∫ t in Ioi 0, W t * s t) - smoothZ χ a (zeroTilt β)) = _ at hFTC
  field_simp [β.property.ne', hZ]
  nlinarith only [hFTC]

/-- Splitting a probability density into retained and discarded mass gives
the full `L¹` mixture bound, including retained mass one; pinned ZH-E6 (36). -/
theorem density_cutoff_tv {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (p q k : X → ℝ) (hp : is_probability_density μ p) (hq : is_probability_density μ q)
    (hk : ∀ x, 0 ≤ k x ∧ k x ≤ 1) (c : ℝ)
    (hret : ∀ x, c * q x = k x * p x) :
    Integrable (fun x => |q x - p x|) μ ∧ (∫ x, |q x - p x| ∂μ) ≤ 2 * (1 - c) := by
  have hretle (x : X) : c * q x ≤ p x := by
    rw [hret]
    exact mul_le_of_le_one_left (hp.1 x) (hk x).2
  have hc1 : c ≤ 1 := by
    have hm := integral_mono (hq.2.1.const_mul c) hp.2.1 hretle
    simpa only [integral_const_mul, hp.2.2, hq.2.2, mul_one] using hm
  have hdiscard : Integrable (fun x => p x - c * q x) μ := hp.2.1.sub (hq.2.1.const_mul c)
  have hmajor := (hq.2.1.const_mul (1 - c)).add hdiscard
  have hd := (hq.2.1.sub hp.2.1).abs
  refine ⟨hd, ?_⟩
  -- Add the retained change and the nonnegative discarded density.
  calc
    _ ≤ ∫ x, (1 - c) * q x + (p x - c * q x) ∂μ := by
      apply integral_mono hd hmajor
      intro x
      change |q x - p x| ≤ (1 - c) * q x + (p x - c * q x)
      calc
        _ = |(1 - c) * q x - (p x - c * q x)| := by congr 1; ring
        _ ≤ |(1 - c) * q x| + |p x - c * q x| := abs_sub _ _
        _ = _ := by rw [abs_of_nonneg (mul_nonneg (sub_nonneg.mpr hc1) (hq.1 x)),
          abs_of_nonneg (sub_nonneg.mpr (hretle x))]
    _ = _ := by
      rw [integral_add (hq.2.1.const_mul _) hdiscard,
        integral_sub hp.2.1 (hq.2.1.const_mul c), integral_const_mul, integral_const_mul,
        hp.2.2, hq.2.2, mul_one, mul_one]
      ring

end PathLaws.StationaryOneLevel
