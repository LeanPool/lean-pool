/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C187.C187BrownianContinuousMesh
public import LeanPool.C187.C187BrownianTimeProduct

/-!
# Continuous labeled-configuration Brownian paths

The native free generator is Δ/2, so each scalar coordinate has variance
equal to elapsed time. Taking the continuous scalar processes on the same
product space preserves the native laws and all deterministic path functionals
up to one simultaneous null set.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace C187.PassB

/-- All labeled axes satisfy the scalar mesh-good condition. -/
noncomputable def configBrownianGood (L : ℕ) : Set (BrownianConfigurationPaths L) :=
  ⋂ i : Fin L, ((fun ω => ω.1 i) ⁻¹' brownianMeshGood) ∩
    ((fun ω => ω.2 i) ⁻¹' brownianMeshGood)

/-- The simultaneous configuration good set is measurable. -/
theorem measurableSet_configBrownianGood (L : ℕ) :
    MeasurableSet (configBrownianGood L) := by
  unfold configBrownianGood
  refine MeasurableSet.iInter fun i => ?_
  exact (measurableSet_brownianMeshGood.preimage
    ((measurable_pi_apply i).comp measurable_fst)).inter
      (measurableSet_brownianMeshGood.preimage ((measurable_pi_apply i).comp measurable_snd))

private theorem ae_configBrownianAxes (L : ℕ) {p : BrownianCylinder → Prop}
    (hp : ∀ᵐ ω ∂brownianCylinderMeasure, p ω) :
    ∀ᵐ ω ∂configBrownianMeasure L, (∀ i, p (ω.1 i)) ∧ (∀ i, p (ω.2 i)) := by
  have hfirst : MeasurePreserving Prod.fst (configBrownianMeasure L) (axisBrownianMeasure L) :=
    measurePreserving_fst
  have hsecond : MeasurePreserving Prod.snd (configBrownianMeasure L) (axisBrownianMeasure L) :=
    measurePreserving_snd
  have hx (i : Fin L) : ∀ᵐ ω ∂configBrownianMeasure L, p (ω.1 i) :=
    ((measurePreserving_eval (fun _ : Fin L => brownianCylinderMeasure) i).comp
      hfirst).quasiMeasurePreserving.ae hp
  have hy (i : Fin L) : ∀ᵐ ω ∂configBrownianMeasure L, p (ω.2 i) :=
    ((measurePreserving_eval (fun _ : Fin L => brownianCylinderMeasure) i).comp
      hsecond).quasiMeasurePreserving.ae hp
  filter_upwards [ae_all_iff.2 hx, ae_all_iff.2 hy] with ω hωx hωy
  exact ⟨hωx, hωy⟩

/-- Both axes of every label belong to the good set with full product probability. -/
theorem ae_mem_configBrownianGood (L : ℕ) :
    ∀ᵐ ω ∂configBrownianMeasure L, ω ∈ configBrownianGood L := by
  filter_upwards [ae_configBrownianAxes L ae_mem_brownianMeshGood] with ω hω
  simpa only [configBrownianGood, mem_iInter, mem_inter_iff, mem_preimage] using
    (fun i : Fin L => And.intro (hω.1 i) (hω.2 i))

/-- The physical configuration process with independent continuous labeled coordinates. -/
noncomputable def continuousConfigBrownian {L : ℕ} (a : KatoConfiguration L)
    (t : ℝ≥0) (ω : BrownianConfigurationPaths L) : KatoConfiguration L :=
  fun i => ((a i).1 + continuousBrownian t (ω.1 i), (a i).2 + continuousBrownian t (ω.2 i))

/-- The product path agrees with the occupation process simultaneously in start and time. -/
theorem continuousConfigBrownian_eq_on_good {L : ℕ} (ω : BrownianConfigurationPaths L)
    (hω : ω ∈ configBrownianGood L) (a : KatoConfiguration L) (t : ℝ≥0) :
    continuousConfigBrownian a t ω = configBrownian a t ω := by
  funext i
  have h : ∀ i : Fin L, ω.1 i ∈ brownianMeshGood ∧ ω.2 i ∈ brownianMeshGood := by
    simpa only [configBrownianGood, mem_iInter, mem_inter_iff, mem_preimage] using hω
  simp only [continuousConfigBrownian, configBrownian, continuousBrownian,
    ite_eq_left (h i).1, ite_eq_left (h i).2]

/-- One almost-sure event suffices for every starting point and every time. -/
theorem ae_continuousConfigBrownian_eq {L : ℕ} :
    ∀ᵐ ω ∂configBrownianMeasure L, ∀ a : KatoConfiguration L, ∀ t : ℝ≥0,
      continuousConfigBrownian a t ω = configBrownian a t ω :=
  (ae_mem_configBrownianGood L).mono fun ω hω => continuousConfigBrownian_eq_on_good ω hω

/-- Joint measurability on the same time and path space as the occupation process. -/
theorem measurable_continuousConfigBrownian {L : ℕ} (a : KatoConfiguration L) :
    Measurable (Function.uncurry (continuousConfigBrownian a)) := by
  apply measurable_pi_iff.2
  intro i
  let S := ℝ≥0 × BrownianConfigurationPaths L
  let pullX (p : S) : ℝ≥0 × BrownianCylinder := (p.1, p.2.1 i)
  let pullY (p : S) : ℝ≥0 × BrownianCylinder := (p.1, p.2.2 i)
  have hx : Measurable pullX :=
    measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd.fst)
  have hy : Measurable pullY :=
    measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd.snd)
  have mx : Measurable (Function.uncurry continuousBrownian ∘ pullX) :=
    measurable_continuousBrownian.comp hx
  have my : Measurable (Function.uncurry continuousBrownian ∘ pullY) :=
    measurable_continuousBrownian.comp hy
  exact (mx.const_add (a i).1).prodMk (my.const_add (a i).2)

/-- Every sample path is continuous in the finite configuration topology. -/
theorem continuous_continuousConfigBrownian {L : ℕ} (a : KatoConfiguration L)
    (ω : BrownianConfigurationPaths L) : Continuous (fun t => continuousConfigBrownian a t ω) := by
  apply continuous_pi_iff.2
  intro i
  exact (continuous_const.add (continuous_continuousBrownian (ω.1 i))).prodMk
    (continuous_const.add (continuous_continuousBrownian (ω.2 i)))

/-- At time zero the continuous path starts at the specified configuration almost surely. -/
theorem continuousConfigBrownian_zero_ae {L : ℕ} (a : KatoConfiguration L) :
    ∀ᵐ ω ∂configBrownianMeasure L, continuousConfigBrownian a 0 ω = a := by
  have hzero := continuousBrownian_isBrownianReal.toIsPreBrownianReal.eval_zero_ae_eq_zero
  filter_upwards [ae_configBrownianAxes L hzero] with ω hω
  funext i
  apply Prod.ext <;> simp only [continuousConfigBrownian, hω.1 i, hω.2 i, add_zero]

/-- The continuous process at a deterministic time has the exact native free law. -/
theorem continuousConfigBrownian_hasLaw {L : ℕ} (a : KatoConfiguration L) (t : ℝ≥0) :
    HasLaw (continuousConfigBrownian a t) (configFreeLaw a t) (configBrownianMeasure L) :=
  (configBrownian_hasLaw a t).congr (ae_continuousConfigBrownian_eq.mono fun _ h => h a t)

/-- For positive elapsed time the fixed-time law has the native free heat density. -/
theorem continuousConfigBrownian_hasDensity {L : ℕ} (a : KatoConfiguration L)
    {t : ℝ} (ht : 0 < t) :
    HasLaw (continuousConfigBrownian a t.toNNReal)
      (volume.withDensity (configFreeDensity t a)) (configBrownianMeasure L) := by
  rw [← configFreeLaw_eq_density a ht]
  exact continuousConfigBrownian_hasLaw a t.toNNReal

/-- Every finite ordered mesh of times retains the exact product law of increments. -/
theorem continuousConfigClockIncrements_hasLaw {L n : ℕ} (a : KatoConfiguration L)
    (clock : Fin (n + 1) → ℝ≥0) (hclock : Monotone clock) :
    HasLaw (fun (ω : BrownianConfigurationPaths L) (j : Fin n) =>
      continuousConfigBrownian a (clock j.succ) ω - continuousConfigBrownian a (clock j.castSucc) ω)
      (Measure.pi fun j => configFreeLaw 0 (brownianClockGap clock j))
      (configBrownianMeasure L) := by
  refine (configClockIncrements_hasLaw clock hclock).congr ?_
  filter_upwards [ae_continuousConfigBrownian_eq (L := L)] with ω hω
  funext j
  rw [hω a (clock j.succ), hω a (clock j.castSucc), configClockIncrements_eq_sub a]

/-- The occupation functional along a continuous path agrees almost surely
with the prior version. -/
theorem ae_continuousConfigBrownianOccupation_eq {L : ℕ} (a : KatoConfiguration L)
    (T : ℝ) (V : KatoConfiguration L → ℝ≥0∞) :
    (fun ω => ∫⁻ t in Icc 0 T, V (continuousConfigBrownian a t.toNNReal ω))
        =ᵐ[configBrownianMeasure L]
      (fun ω => ∫⁻ t in Icc 0 T, V (configBrownian a t.toNNReal ω)) := by
  filter_upwards [ae_continuousConfigBrownian_eq (L := L)] with ω hω
  exact lintegral_congr fun t => congrArg V (hω a t.toNNReal)

end C187.PassB
