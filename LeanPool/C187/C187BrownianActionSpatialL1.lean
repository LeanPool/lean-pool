/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C187.C187CoupledPairOccupation
public import LeanPool.C187.C187PathJointMeasurable

/-!
# Spatial continuity of the Brownian pair action in mean

The all-horizon absolute Kato moment makes the native time action
integrable. Coupling at the same Brownian sample transfers the planar shift
estimate to convergence of the mean absolute difference of the real actions.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace C187.PassB

variable {L : ℕ}

local notation "X" => KatoConfiguration L
local notation "Ω" => BrownianConfigurationPaths L
local notation "μB" => configBrownianMeasure L

private theorem integrableOn_pair_path_of_finite_occupation {w : KatoPlane → ℝ}
    (hw : Measurable w) (T : ℝ) (a : X) (ω : Ω)
    (hfin : (∫⁻ s in Icc 0 T, scaledAbsolutePairWeight w 1
      (continuousConfigBrownian a s.toNNReal ω)) ≠ ∞) :
    IntegrableOn (fun s : ℝ => pairPotential w
      (continuousConfigBrownian a s.toNNReal ω)) (Icc 0 T) := by
  let V (s : ℝ) := pairPotential w (continuousConfigBrownian a s.toNNReal ω)
  let ν : Measure ℝ := volume.restrict (Icc 0 T)
  have hB := (continuous_continuousConfigBrownian a ω).comp continuous_real_toNNReal
  have hV : Measurable V := (measurable_pairPotential hw).comp hB.measurable
  change Integrable V ν
  apply (integrable_norm_iff hV.aestronglyMeasurable).1
  apply (lintegral_ofReal_ne_top_iff_integrable hV.norm.aestronglyMeasurable
    (ae_of_all ν fun s => norm_nonneg (V s))).1
  simpa only [scaledAbsolutePairWeight, one_mul, Real.norm_eq_abs, V, ν] using hfin

/-- The signed pair potential is time-integrable along almost every native path. -/
theorem ae_integrableOn_continuousConfigBrownian_pairPotential {w : KatoPlane → ℝ}
    (hw : Measurable w)
    (hKato : Tendsto (planarKato w) (𝓝[>] (0 : ℝ)) (𝓝 0))
    (T : ℝ) (hT : 0 ≤ T) (a : X) :
    ∀ᵐ ω ∂μB, IntegrableOn (fun s : ℝ => pairPotential w
      (continuousConfigBrownian a s.toNNReal ω)) (Icc 0 T) := by
  obtain ⟨_, _, hmass⟩ := continuousConfigBrownian_allHorizon_of_planarKato
    (L := L) hw hKato 1 zero_le_one
  exact (hmass T hT a).1.mono fun ω hω =>
    integrableOn_pair_path_of_finite_occupation hw T a ω hω

private theorem ofReal_abs_integral_le_lintegral {ν : Measure ℝ} {f : ℝ → ℝ}
    (hf : Integrable f ν) :
    ENNReal.ofReal |∫ s, f s ∂ν| ≤ ∫⁻ s, ENNReal.ofReal |f s| ∂ν := by
  have hAbs : Integrable (fun s => |f s|) ν := by
    simpa only [Real.norm_eq_abs] using hf.norm
  rw [← ofReal_integral_eq_lintegral_ofReal hAbs (ae_of_all ν fun _ => abs_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (by
    simpa only [Real.norm_eq_abs] using
      (norm_integral_le_integral_norm (μ := ν) f))

theorem measurable_brownian_action_at {V : X → ℝ} (hV : Measurable V) (a : X) (T : ℝ) :
    Measurable (continuousConfigBrownianAction a T V) := by
  have hB : Measurable (fun p : Ω × ℝ => continuousConfigBrownian a p.2.toNNReal p.1) :=
    (measurable_continuousConfigBrownian a).comp
      (measurable_snd.real_toNNReal.prodMk measurable_fst)
  exact (hV.comp hB).stronglyMeasurable.integral_prod_right'
    (ν := (volume : Measure ℝ).restrict (Icc 0 T)) |>.measurable

private theorem integrable_of_abs_le_occupation {V : Type*} [MeasurableSpace V]
    {μ : Measure V} {A : V → ℝ} {Q : V → ℝ≥0∞}
    (hA : Measurable A) (hQ : ∀ᵐ ω ∂μ, Q ω ≠ ∞)
    (hAbs : ∀ᵐ ω ∂μ, ENNReal.ofReal |A ω| ≤ Q ω)
    (hMass : (∫⁻ ω, ENNReal.ofReal (Real.exp (Q ω).toReal) ∂μ) < ∞) :
    Integrable A μ := by
  apply (integrable_norm_iff hA.aestronglyMeasurable).1
  apply (lintegral_ofReal_ne_top_iff_integrable hA.norm.aestronglyMeasurable
    (ae_of_all μ fun ω => norm_nonneg (A ω))).1
  apply ne_of_lt
  refine (lintegral_mono_ae ?_).trans_lt hMass
  filter_upwards [hQ, hAbs] with ω hω habs
  calc
    ENNReal.ofReal ‖A ω‖ ≤ Q ω := by simpa only [Real.norm_eq_abs] using habs
    _ = ENNReal.ofReal (Q ω).toReal := (ENNReal.ofReal_toReal hω).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal (by linarith [Real.add_one_le_exp (Q ω).toReal])

attribute [local irreducible] continuousConfigBrownian in
/-- The real native pair action is integrable under the configuration path law. -/
theorem integrable_continuousConfigBrownianAction_pairPotential {w : KatoPlane → ℝ}
    (hw : Measurable w)
    (hKato : Tendsto (planarKato w) (𝓝[>] (0 : ℝ)) (𝓝 0))
    (T : ℝ) (hT : 0 ≤ T) (a : X) :
    Integrable (continuousConfigBrownianAction a T (pairPotential w)) μB := by
  let A := continuousConfigBrownianAction a T (pairPotential w)
  let Q (ω : Ω) := ∫⁻ s in Icc 0 T,
    scaledAbsolutePairWeight w 1 (continuousConfigBrownian a s.toNNReal ω)
  have hA : Measurable A := measurable_brownian_action_at (measurable_pairPotential hw) a T
  have hExists := continuousConfigBrownian_allHorizon_of_planarKato (L := L) hw hKato 1 zero_le_one
  rcases hExists with ⟨r, _, hmass⟩
  have hm : (∀ᵐ ω ∂μB, Q ω ≠ ∞) ∧
      (∫⁻ ω, ENNReal.ofReal (Real.exp (Q ω).toReal) ∂μB) ≤
        2 * ENNReal.ofReal (Real.exp (r * T)) := hmass T hT a
  have hR : (2 : ℝ≥0∞) * ENNReal.ofReal (Real.exp (r * T)) < ∞ :=
    (ENNReal.mul_ne_top (by norm_num) ENNReal.ofReal_ne_top).lt_top
  have hFinite := hm.2.trans_lt hR
  have hBound : ∀ᵐ ω ∂μB, ENNReal.ofReal |A ω| ≤ Q ω := by
    filter_upwards [hm.1] with ω hω
    have hi := @integrableOn_pair_path_of_finite_occupation L w hw T a ω hω
    simpa only [A, Q, continuousConfigBrownianAction, scaledAbsolutePairWeight, one_mul] using
      @ofReal_abs_integral_le_lintegral (volume.restrict (Icc 0 T))
        (fun s => pairPotential w (continuousConfigBrownian a s.toNNReal ω)) hi
  exact integrable_of_abs_le_occupation (μ := μB) (A := A) (Q := Q) hA hm.1 hBound hFinite

/-- Exact subtraction of the two Bochner actions is bounded by the common-path
occupation of the absolute potential difference. -/
theorem ae_continuousConfigBrownianAction_pairDifference_le {w : KatoPlane → ℝ}
    (hw : Measurable w)
    (hKato : Tendsto (planarKato w) (𝓝[>] (0 : ℝ)) (𝓝 0))
    (T : ℝ) (hT : 0 ≤ T) (a' a : X) :
    ∀ᵐ ω ∂μB, ENNReal.ofReal
      |continuousConfigBrownianAction a' T (pairPotential w) ω -
        continuousConfigBrownianAction a T (pairPotential w) ω| ≤
      ∫⁻ s in Icc 0 T, ENNReal.ofReal
        |pairPotential w (continuousConfigBrownian a' s.toNNReal ω) -
          pairPotential w (continuousConfigBrownian a s.toNNReal ω)| := by
  filter_upwards [ae_integrableOn_continuousConfigBrownian_pairPotential hw hKato T hT a',
    ae_integrableOn_continuousConfigBrownian_pairPotential hw hKato T hT a] with ω hω' hω
  unfold continuousConfigBrownianAction
  rw [← integral_sub hω' hω]
  exact ofReal_abs_integral_le_lintegral (hω'.sub hω)

/-- At fixed time, the real signed pair actions converge in mean absolute
difference as the starting configuration varies along the native coupling. -/
theorem tendsto_integral_abs_continuousConfigBrownianAction_difference {w : KatoPlane → ℝ}
    (hw : Measurable w)
    (hKato : Tendsto (planarKato w) (𝓝[>] (0 : ℝ)) (𝓝 0))
    (T : ℝ) (hT : 0 ≤ T)
    (hshift : ∀ z : KatoPlane, Tendsto
      (fun h : KatoPlane => ∫⁻ s in Ioc 0 T,
        pairHeatAverage (fun y => w (y + h) - w y) s z) (𝓝 0) (𝓝 0))
    (a : X) :
    Tendsto (fun a' : X => ∫ ω,
      |continuousConfigBrownianAction a' T (pairPotential w) ω -
        continuousConfigBrownianAction a T (pairPotential w) ω| ∂μB) (𝓝 a) (𝓝 0) := by
  let A (b : X) := continuousConfigBrownianAction b T (pairPotential w)
  let E (b : X) := ∫ ω, |A b ω - A a ω| ∂μB
  let B (b : X) :=
    ∫⁻ ω, (∫⁻ s in Icc 0 T, ENNReal.ofReal
      |pairPotential w (continuousConfigBrownian b s.toNNReal ω) -
        pairPotential w (continuousConfigBrownian a s.toNNReal ω)|) ∂μB
  have hA (b : X) : Integrable (A b) μB :=
    integrable_continuousConfigBrownianAction_pairPotential hw hKato T hT b
  have hle (b : X) : ENNReal.ofReal (E b) ≤ B b := by
    have hAbs : Integrable (fun ω => |A b ω - A a ω|) μB := by
      simpa only [Real.norm_eq_abs, Pi.sub_apply] using ((hA b).sub (hA a)).norm
    change ENNReal.ofReal (∫ ω, |A b ω - A a ω| ∂μB) ≤ B b
    rw [ofReal_integral_eq_lintegral_ofReal hAbs (ae_of_all μB fun _ => abs_nonneg _)]
    exact lintegral_mono_ae
      (ae_continuousConfigBrownianAction_pairDifference_le hw hKato T hT b a)
  have hB : Tendsto B (𝓝 a) (𝓝 0) :=
    tendsto_continuousConfigBrownian_potential_difference hw T hshift a
  have hE : Tendsto (fun b => ENNReal.ofReal (E b)) (𝓝 a) (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hB
      (fun _ => bot_le) hle
  have hreal (b : X) : (ENNReal.ofReal (E b)).toReal = E b :=
    ENNReal.toReal_ofReal (integral_nonneg fun _ => abs_nonneg _)
  change Tendsto E (𝓝 a) (𝓝 0)
  simpa only [Function.comp_def, ENNReal.toReal_zero, hreal] using
    ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hE)

end C187.PassB
