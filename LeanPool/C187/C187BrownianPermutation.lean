/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C187.C187BrownianCutoffLimit

/-! Permutation covariance of the actual labeled continuous paths. -/

@[expose] public section

open Filter MeasureTheory Set ProbabilityTheory
open scoped NNReal

namespace C187.PassB

private def permutePaths {L : ℕ} (p : Equiv.Perm (Fin L)) :
    BrownianConfigurationPaths L ≃ᵐ BrownianConfigurationPaths L :=
  (MeasurableEquiv.piCongrLeft (fun _ => BrownianCylinder) p.symm).prodCongr
    (MeasurableEquiv.piCongrLeft (fun _ => BrownianCylinder) p.symm)

private theorem permutePaths_preserves {L : ℕ} (p : Equiv.Perm (Fin L)) :
    MeasurePreserving (permutePaths p) (configBrownianMeasure L) (configBrownianMeasure L) := by
  have hp : MeasurePreserving
      (MeasurableEquiv.piCongrLeft (fun _ => BrownianCylinder) p.symm)
      (axisBrownianMeasure L) (axisBrownianMeasure L) :=
    measurePreserving_piCongrLeft (fun _ => brownianCylinderMeasure) p.symm
  exact hp.prod hp

private theorem continuousConfigBrownian_permute {L : ℕ} (p : Equiv.Perm (Fin L))
    (a : KatoConfiguration L) (t : ℝ≥0) (ω : BrownianConfigurationPaths L) :
    continuousConfigBrownian (a ∘ p) t (permutePaths p ω) = continuousConfigBrownian a t ω ∘ p := by
  funext i
  let e := MeasurableEquiv.piCongrLeft (fun _ => BrownianCylinder) p.symm
  have h₁ : e ω.1 i = ω.1 (p i) := by
    have h := MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : Fin L => BrownianCylinder)
        p.symm ω.1 (p i)
    simpa only [Equiv.symm_apply_apply] using h
  have h₂ : e ω.2 i = ω.2 (p i) := by
    have h := MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : Fin L => BrownianCylinder)
        p.symm ω.2 (p i)
    simpa only [Equiv.symm_apply_apply] using h
  change (((a (p i)).1 + continuousBrownian t (e ω.1 i)),
    (a (p i)).2 + continuousBrownian t (e ω.2 i)) = _
  rw [h₁, h₂]
  rfl

/-- Changing variables on the native whole-path product measure gives joint
permutation covariance of the signed weighted expectation. -/
theorem continuousConfigBrownianFeynmanKacValue_permute {L : ℕ}
    (p : Equiv.Perm (Fin L)) (a : KatoConfiguration L) (T : ℝ)
    (W F : KatoConfiguration L → ℝ) :
    continuousConfigBrownianFeynmanKacValue (a ∘ p) T W F =
      continuousConfigBrownianFeynmanKacValue a T
        (fun x => W (x ∘ p)) (fun x => F (x ∘ p)) := by
  unfold continuousConfigBrownianFeynmanKacValue
  let H (ω : BrownianConfigurationPaths L) :=
    Real.exp (-continuousConfigBrownianAction (a ∘ p) T W ω) *
      F (continuousConfigBrownian (a ∘ p) T.toNNReal ω)
  change (∫ ω, H ω ∂configBrownianMeasure L) = _
  rw [← (permutePaths_preserves p).integral_comp' (f := permutePaths p) H]
  dsimp only [H]
  apply integral_congr_ae
  exact ae_of_all _ fun ω => by
    simp only [continuousConfigBrownianAction, continuousConfigBrownian_permute]

/-- Almost-everywhere changes of a measurable potential leave the native
continuous path action equal almost surely at each finite horizon. -/
theorem ae_continuousConfigBrownianAction_congr {L : ℕ}
    (a : KatoConfiguration L) (T : ℝ) {V W : KatoConfiguration L → ℝ}
    (hV : Measurable V) (hW : Measurable W) (hVW : V =ᵐ[volume] W) :
    continuousConfigBrownianAction a T V =ᵐ[configBrownianMeasure L]
      continuousConfigBrownianAction a T W := by
  let ν := (volume : Measure ℝ).restrict (Ioc 0 T)
  let μ := configBrownianMeasure L
  let path (z : ℝ × BrownianConfigurationPaths L) :=
    continuousConfigBrownian a z.1.toNNReal z.2
  have hp : Measurable path :=
    (measurable_continuousConfigBrownian a).comp
      (measurable_fst.real_toNNReal.prodMk measurable_snd)
  have hEq : MeasurableSet {z : ℝ × BrownianConfigurationPaths L | V (path z) = W (path z)} :=
    measurableSet_eq_fun (hV.comp hp) (hW.comp hp)
  have hT : ∀ᵐ t ∂ν, t ∈ Ioc (0 : ℝ) T := ae_restrict_mem measurableSet_Ioc
  have hpairs : ∀ᵐ z ∂ν.prod μ, V (path z) = W (path z) := by
    apply (Measure.ae_prod_iff_ae_ae hEq).mpr
    filter_upwards [hT] with t ht
    have h := continuousConfigBrownian_hasDensity a ht.1
    have hm : Measurable (fun x : KatoConfiguration L => V x = W x) :=
      measurableSet_setOfPred.1 (measurableSet_eq_fun hV hW)
    exact (h.ae_iff hm).mpr (withDensity_absolutelyContinuous _ _ |>.ae_eq hVW)
  have hpairs' : ∀ᵐ z ∂μ.prod ν, V (path z.swap) = W (path z.swap) :=
    ((Measure.measurePreserving_swap (μ := μ) (ν := ν)).quasiMeasurePreserving.ae hpairs)
  filter_upwards [Measure.ae_ae_of_ae_prod hpairs'] with ω hω
  change (∫ t in Icc 0 T, V (continuousConfigBrownian a t.toNNReal ω)) =
    ∫ t in Icc 0 T, W (continuousConfigBrownian a t.toNNReal ω)
  rw [← restrict_Ioc_eq_restrict_Icc]
  exact integral_congr_ae hω

/-- The weighted path expectation preserves the terminal permutation sign
under the actual almost-everywhere invariance of the potential. -/
theorem continuousConfigBrownianFeynmanKacValue_permutation_sign {L : ℕ}
    (p : Equiv.Perm (Fin L)) (a : KatoConfiguration L) (T : ℝ)
    (W F : KatoConfiguration L → ℝ) (χ : ℝ)
    (hW : Measurable W) (hWp : (fun x => W (x ∘ p)) =ᵐ[volume] W)
    (hF : ∀ x, F (x ∘ p) = χ * F x) :
    continuousConfigBrownianFeynmanKacValue (a ∘ p) T W F =
      χ * continuousConfigBrownianFeynmanKacValue a T W F := by
  rw [continuousConfigBrownianFeynmanKacValue_permute]
  have hp : Measurable (fun x : KatoConfiguration L => x ∘ p) :=
    measurable_pi_iff.mpr fun i => measurable_pi_apply (p i)
  have hAct := ae_continuousConfigBrownianAction_congr a T (hW.comp hp) hW hWp
  unfold continuousConfigBrownianFeynmanKacValue
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [hAct] with ω hω
  change continuousConfigBrownianAction a T (fun x => W (x ∘ p)) ω =
    continuousConfigBrownianAction a T W ω at hω
  rw [hω, hF]
  ring

end C187.PassB
