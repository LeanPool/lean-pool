/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C187.C187AllHorizonKatoMass
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Tactic

/-! Removing the bounded trap and signed pair cutoffs on the native Brownian path space. -/

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace C187.PassB

/-- The signed cutoff that keeps values of magnitude at most the given threshold. -/
noncomputable def signedTailCutoff (n : ℕ) (v : ℝ) : ℝ :=
  if |v| ≤ (n : ℝ) then v else 0

/-- Joint cutoff of the nonnegative trap and the full signed pair sum. -/
noncomputable def signedTrapPairCutoff {X : Type*} (U V : X → ℝ) (g : ℝ)
    (n : ℕ) (x : X) : ℝ :=
  min (U x) (n : ℝ) + g * signedTailCutoff n (V x)

/-- The bounded total potential has the same measurable arguments as the original potential. -/
theorem measurable_signedTrapPairCutoff {X : Type*} [MeasurableSpace X]
    {U V : X → ℝ} (hU : Measurable U) (hV : Measurable V) (g : ℝ) (n : ℕ) :
    Measurable (signedTrapPairCutoff U V g n) := by
  have hcut : Measurable (fun x => signedTailCutoff n (V x)) := by
    unfold signedTailCutoff
    exact Measurable.ite (measurableSet_le (continuous_abs.measurable.comp hV)
      measurable_const) hV measurable_const
  exact (hU.min measurable_const).add (hcut.const_mul g)

private theorem abs_signedTailCutoff_le (n : ℕ) (v : ℝ) :
    |signedTailCutoff n v| ≤ |v| := by
  unfold signedTailCutoff
  split
  · exact le_rfl
  · simpa only [abs_zero] using abs_nonneg v

private theorem cutoffTrap_nonneg {u : ℝ} (hu : 0 ≤ u) (n : ℕ) :
    0 ≤ min u (n : ℝ) :=
  le_min hu (Nat.cast_nonneg n)

/-- A uniform absolute bound at the cutoff scale. -/
theorem norm_signedTrapPairCutoff_le_index {X : Type*} {U V : X → ℝ} (g : ℝ)
    (hU : ∀ x, 0 ≤ U x) (n : ℕ) (x : X) :
    ‖signedTrapPairCutoff U V g n x‖ ≤ (n : ℝ) + |g| * (n : ℝ) := by
  have hV : |signedTailCutoff n (V x)| ≤ (n : ℝ) := by
    unfold signedTailCutoff
    split
    · assumption
    · simpa only [abs_zero] using (Nat.cast_nonneg n : (0 : ℝ) ≤ (n : ℝ))
  unfold signedTrapPairCutoff
  calc
    _ ≤ ‖min (U x) (n : ℝ)‖ + ‖g * signedTailCutoff n (V x)‖ := norm_add_le _ _
    _ ≤ _ := by
      rw [Real.norm_of_nonneg (cutoffTrap_nonneg (hU x) n), Real.norm_eq_abs, abs_mul]
      exact add_le_add (min_le_right _ _) (mul_le_mul_of_nonneg_left hV (abs_nonneg g))

private theorem norm_signedTrapPairCutoff_le {X : Type*} {U V : X → ℝ} {g : ℝ}
    (hU : ∀ x, 0 ≤ U x) (n : ℕ) (x : X) :
    ‖signedTrapPairCutoff U V g n x‖ ≤ U x + |g| * |V x| := by
  unfold signedTrapPairCutoff
  calc
    _ ≤ ‖min (U x) (n : ℝ)‖ + ‖g * signedTailCutoff n (V x)‖ := norm_add_le _ _
    _ ≤ _ := by
      rw [Real.norm_of_nonneg (cutoffTrap_nonneg (hU x) n), Real.norm_eq_abs, abs_mul]
      exact add_le_add (min_le_left _ _)
        (mul_le_mul_of_nonneg_left (abs_signedTailCutoff_le _ _) (abs_nonneg g))

private theorem neg_signedTrapPairCutoff_le {X : Type*} {U V : X → ℝ} {g : ℝ}
    (hU : ∀ x, 0 ≤ U x) (n : ℕ) (x : X) :
    -signedTrapPairCutoff U V g n x ≤ |g| * |V x| := by
  have h : -(g * signedTailCutoff n (V x)) ≤ |g| * |V x| := by
    calc
      _ ≤ |-(g * signedTailCutoff n (V x))| := le_abs_self _
      _ = |g| * |signedTailCutoff n (V x)| := by rw [abs_neg, abs_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_left (abs_signedTailCutoff_le _ _) (abs_nonneg g)
  unfold signedTrapPairCutoff
  linarith only [h, cutoffTrap_nonneg (hU x) n]

private theorem measurable_continuousConfigBrownian_realTime {L : ℕ}
    (a : KatoConfiguration L) :
    Measurable (fun p : BrownianConfigurationPaths L × ℝ =>
      continuousConfigBrownian a p.2.toNNReal p.1) := by
  let rearrange (p : BrownianConfigurationPaths L × ℝ) :
      ℝ≥0 × BrownianConfigurationPaths L := (p.2.toNNReal, p.1)
  have hr : Measurable rearrange := measurable_snd.real_toNNReal.prodMk measurable_fst
  exact (measurable_continuousConfigBrownian a).comp hr

/-- A real potential integrated over native continuous paths. -/
noncomputable def continuousConfigBrownianAction {L : ℕ} (a : KatoConfiguration L)
    (T : ℝ) (V : KatoConfiguration L → ℝ) (ω : BrownianConfigurationPaths L) : ℝ :=
  ∫ s in Icc 0 T, V (continuousConfigBrownian a s.toNNReal ω)

private theorem measurable_continuousConfigBrownianAction {L : ℕ}
    (a : KatoConfiguration L) (T : ℝ) {V : KatoConfiguration L → ℝ}
    (hV : Measurable V) : Measurable (continuousConfigBrownianAction a T V) := by
  have hm := hV.comp (measurable_continuousConfigBrownian_realTime a)
  exact hm.stronglyMeasurable.integral_prod_right'.measurable

private theorem integrable_pairPotential_alongPath {L : ℕ} {w : KatoPlane → ℝ}
    (hw : Measurable w) (a : KatoConfiguration L) (T : ℝ)
    (ω : BrownianConfigurationPaths L)
    (hfin : (∫⁻ s in Icc 0 T, scaledAbsolutePairWeight w 1
      (continuousConfigBrownian a s.toNNReal ω)) ≠ ∞) :
    IntegrableOn (fun s : ℝ => pairPotential w
      (continuousConfigBrownian a s.toNNReal ω)) (Icc 0 T) := by
  let V (s : ℝ) := pairPotential w (continuousConfigBrownian a s.toNNReal ω)
  let ν : Measure ℝ := volume.restrict (Icc 0 T)
  have hB := (continuous_continuousConfigBrownian a ω).comp continuous_real_toNNReal
  have hm : Measurable V := (measurable_pairPotential hw).comp hB.measurable
  change Integrable V ν
  apply (integrable_norm_iff hm.aestronglyMeasurable).1
  apply (lintegral_ofReal_ne_top_iff_integrable hm.norm.aestronglyMeasurable
    (ae_of_all ν fun s => norm_nonneg (V s))).1
  simpa only [scaledAbsolutePairWeight, one_mul, Real.norm_eq_abs, V, ν] using hfin

/-- The native signed actions converge almost surely under the joint bounded cutoffs. -/
theorem ae_tendsto_continuousConfigBrownianAction_cutoff {L : ℕ}
    {w : KatoPlane → ℝ} (hw : Measurable w)
    (hKato : Tendsto (planarKato w) (𝓝[>] (0 : ℝ)) (𝓝 0))
    {U : KatoConfiguration L → ℝ} (hU : Continuous U) (hU0 : ∀ x, 0 ≤ U x)
    (g : ℝ) (T : ℝ) (hT : 0 ≤ T) (a : KatoConfiguration L) :
    ∀ᵐ ω ∂configBrownianMeasure L,
      Tendsto (fun n => continuousConfigBrownianAction a T
        (signedTrapPairCutoff U (pairPotential w) g n) ω) atTop
        (𝓝 (continuousConfigBrownianAction a T (fun x => U x + g * pairPotential w x) ω)) := by
  obtain ⟨_, _, hmass⟩ := continuousConfigBrownian_allHorizon_of_planarKato
    (L := L) hw hKato 1 (by norm_num)
  filter_upwards [(hmass T hT a).1] with ω hω
  let B (s : ℝ) := continuousConfigBrownian a s.toNNReal ω
  let ν : Measure ℝ := volume.restrict (Icc 0 T)
  have hB : Continuous B :=
    (continuous_continuousConfigBrownian a ω).comp continuous_real_toNNReal
  have hUi : Integrable (fun s => U (B s)) ν := (hU.comp hB).integrableOn_Icc
  have hVi := integrable_pairPotential_alongPath hw a T ω hω
  have hAi : Integrable (fun s => |g| * |pairPotential w (B s)|) ν := by
    simpa only [Real.norm_eq_abs] using hVi.norm.const_mul |g|
  change Tendsto (fun n => ∫ s, signedTrapPairCutoff U (pairPotential w) g n (B s) ∂ν)
    atTop (𝓝 (∫ s, U (B s) + g * pairPotential w (B s) ∂ν))
  apply tendsto_integral_of_dominated_convergence (μ := ν)
    (fun s => U (B s) + |g| * |pairPotential w (B s)|)
  · intro n
    exact ((measurable_signedTrapPairCutoff hU.measurable
      (measurable_pairPotential hw) g n).comp hB.measurable).aestronglyMeasurable
  · exact hUi.add hAi
  · intro n
    exact ae_of_all ν fun s => norm_signedTrapPairCutoff_le hU0 n (B s)
  · refine ae_of_all ν fun s => ?_
    obtain ⟨N, hN⟩ := exists_nat_ge (max (U (B s)) |pairPotential w (B s)|)
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop N] with n hn
    have hs : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hu := (le_max_left (U (B s)) |pairPotential w (B s)|).trans (hN.trans hs)
    have hv := (le_max_right (U (B s)) |pairPotential w (B s)|).trans (hN.trans hs)
    simp [signedTrapPairCutoff, signedTailCutoff, min_eq_left hu, hv]

/-- The Feynman–Kac path integral with a bounded real terminal function. -/
noncomputable def continuousConfigBrownianFeynmanKacValue {L : ℕ}
    (a : KatoConfiguration L) (T : ℝ) (V F : KatoConfiguration L → ℝ) : ℝ :=
  ∫ ω, Real.exp (-continuousConfigBrownianAction a T V ω) *
    F (continuousConfigBrownian a T.toNNReal ω) ∂configBrownianMeasure L

/-- On the literal continuous paths the bounded potential approximants converge to
the untruncated path expectation for either sign of the physical coupling. -/
theorem tendsto_continuousConfigBrownianFeynmanKacValue_cutoff {L : ℕ}
    {w : KatoPlane → ℝ} (hw : Measurable w)
    (hKato : Tendsto (planarKato w) (𝓝[>] (0 : ℝ)) (𝓝 0))
    {U F : KatoConfiguration L → ℝ} (hU : Continuous U) (hU0 : ∀ x, 0 ≤ U x)
    (hF : Measurable F) {M : ℝ} (hM : ∀ x, ‖F x‖ ≤ M)
    (g : ℝ) (T : ℝ) (hT : 0 ≤ T) (a : KatoConfiguration L) :
    Tendsto (fun n => continuousConfigBrownianFeynmanKacValue a T
      (signedTrapPairCutoff U (pairPotential w) g n) F) atTop
      (𝓝 (continuousConfigBrownianFeynmanKacValue a T
        (fun x => U x + g * pairPotential w x) F)) := by
  let ν : Measure ℝ := volume.restrict (Icc 0 T)
  let μ := configBrownianMeasure L
  let B (ω : BrownianConfigurationPaths L) (s : ℝ) :=
    continuousConfigBrownian a s.toNNReal ω
  let A (ω : BrownianConfigurationPaths L) :=
    ∫⁻ s, scaledAbsolutePairWeight w |g| (B ω s) ∂ν
  let G (ω : BrownianConfigurationPaths L) := Real.exp (A ω).toReal
  have hV := measurable_pairPotential (L := L) hw
  have hW : Measurable (scaledAbsolutePairWeight (L := L) w |g|) :=
    ((continuous_abs.measurable.comp hV).const_mul |g|).ennreal_ofReal
  have hA : Measurable A :=
    (hW.comp (measurable_continuousConfigBrownian_realTime a)).lintegral_prod_right'
  have hG : Measurable G := Real.continuous_exp.measurable.comp hA.ennreal_toReal
  obtain ⟨r, _, hmass⟩ := continuousConfigBrownian_allHorizon_of_planarKato
    (L := L) hw hKato |g| (abs_nonneg g)
  have hGi : Integrable G μ := by
    apply (lintegral_ofReal_ne_top_iff_integrable hG.aestronglyMeasurable
      (ae_of_all μ fun _ => Real.exp_nonneg _)).1
    have hb : (2 : ℝ≥0∞) * ENNReal.ofReal (Real.exp (r * T)) ≠ ∞ :=
      ENNReal.mul_ne_top (by norm_num) ENNReal.ofReal_ne_top
    exact ((hmass T hT a).2.trans_lt hb.lt_top).ne
  have hFend : Measurable (fun ω => F (B ω T)) := by
    apply hF.comp
    exact (measurable_continuousConfigBrownian a).comp
      (measurable_const.prodMk measurable_id)
  obtain ⟨_, _, hmass'⟩ := continuousConfigBrownian_allHorizon_of_planarKato
    (L := L) hw hKato 1 (by norm_num)
  unfold continuousConfigBrownianFeynmanKacValue
  apply tendsto_integral_of_dominated_convergence (μ := μ) (fun ω => G ω * M)
  · intro n
    have hm := measurable_continuousConfigBrownianAction a T
      (measurable_signedTrapPairCutoff hU.measurable hV g n)
    exact ((Real.continuous_exp.measurable.comp hm.neg).mul hFend).aestronglyMeasurable
  · exact hGi.mul_const M
  · intro n
    filter_upwards [(hmass' T hT a).1] with ω hω
    have hB : Continuous (B ω) :=
      (continuous_continuousConfigBrownian a ω).comp continuous_real_toNNReal
    have hUi : Integrable (fun s => U (B ω s)) ν := (hU.comp hB).integrableOn_Icc
    have hVi := integrable_pairPotential_alongPath hw a T ω hω
    have hAi : Integrable (fun s => |g| * |pairPotential w (B ω s)|) ν := by
      simpa only [Real.norm_eq_abs] using hVi.norm.const_mul |g|
    have hcuti : Integrable (fun s =>
        signedTrapPairCutoff U (pairPotential w) g n (B ω s)) ν :=
      (hUi.add hAi).mono'
        (((measurable_signedTrapPairCutoff hU.measurable hV g n).comp
          hB.measurable).aestronglyMeasurable)
        (ae_of_all ν fun s => norm_signedTrapPairCutoff_le hU0 n (B ω s))
    have hneg : -continuousConfigBrownianAction a T
        (signedTrapPairCutoff U (pairPotential w) g n) ω ≤ (A ω).toReal := by
      unfold continuousConfigBrownianAction
      rw [← integral_neg]
      calc
        _ ≤ ∫ s, |g| * |pairPotential w (B ω s)| ∂ν :=
          integral_mono hcuti.neg hAi
            (fun s => neg_signedTrapPairCutoff_le hU0 n (B ω s))
        _ = _ := by
          exact integral_eq_lintegral_of_nonneg_ae
            (ae_of_all ν fun _ => mul_nonneg (abs_nonneg _) (abs_nonneg _))
            hAi.aestronglyMeasurable
    rw [norm_mul, Real.norm_of_nonneg (Real.exp_nonneg _)]
    calc
      _ ≤ G ω * ‖F (B ω T)‖ :=
        mul_le_mul_of_nonneg_right (Real.exp_le_exp_of_le hneg) (norm_nonneg _)
      _ ≤ G ω * M := mul_le_mul_of_nonneg_left (hM _) (Real.exp_nonneg _)
  · filter_upwards [ae_tendsto_continuousConfigBrownianAction_cutoff hw hKato hU hU0
        g T hT a] with ω hω
    exact ((Real.continuous_exp.tendsto _).comp hω.neg).mul tendsto_const_nhds

end C187.PassB
