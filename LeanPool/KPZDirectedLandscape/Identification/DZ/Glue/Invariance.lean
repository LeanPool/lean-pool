/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.Identification.DZ.Assembly.Inputs
public import LeanPool.KPZDirectedLandscape.Identification.StationaryHorizon.Statements
public import LeanPool.KPZDirectedLandscape.Identification.DZ.Glue.HorizonAgree
import LeanPool.KPZDirectedLandscape.Identification.Basic.Measurable
import all LeanPool.KPZDirectedLandscape.Identification.StationaryHorizon.Statements

/-!
# DZ Theorem 2.9 (invariance) in the assembly's form, from SH15

`StationaryHorizonInvarianceStatement P` (assembly form: `DZ.horizonLaw`, fields, `leftComp`,
random functions `ℝ → ℝ`) follows from `StationaryHorizon.DZStationarityStatement` (SH15: DZ's
literal tuple `dzHorizon`, DOV landscapes, `supConvCentered` with junk value `0`).

* `horizon = dzHorizon` almost surely (`ae_horizon_eq_dzHorizon`);
* the slab of `dovToField g` is DOV's slab of `g`, and `leftComp = supConv`, definitionally;
* the junk branch of `supConvCentered` is null: SH15 forces measurability (the pushforward
  by a map that is not a.e. measurable is a Dirac mass, while a Brownian increment has no atoms),
  and by SH6(a) each coordinate of the image is Brownian with
  diffusion coefficient `2`, so its increment over `[0, 1]` is a.s. nonzero, while the junk
  path `0` has zero increment.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace KPZIdentification.DZ

open StationaryHorizon KPZIdentification.Transport PathLaws.DL.Draft
open KPZDirectedLandscape.Brownian (brownianLaw is_two_sided_brownian_brownianLaw)

/-- A Brownian path with diffusion coefficient `2` has a.s. increment over `[0, 1]` different
from any given value. -/
theorem glueH_ae_increment_ne (m x : ℝ) :
    ∀ᵐ f ∂(brownianLaw 2 m : Measure C(ℝ, ℝ)), f 1 - f 0 ≠ x := by
  have hW := (is_two_sided_brownian_brownianLaw 2 m).2.1 0 1 one_pos
  have hmeas : Measurable fun f : C(ℝ, ℝ) => f 1 - f 0 :=
    (continuous_eval_const 1).measurable.sub (continuous_eval_const 0).measurable
  refine ae_of_ae_map (p := fun y : ℝ => y ≠ x) hmeas.aemeasurable ?_
  rw [hW]
  have hv : (2 : ℝ≥0) * Real.toNNReal (1 - 0) ≠ 0 := by norm_num
  have := nullSingletonClass_gaussianReal (μ := m * (1 - 0)) hv
  rw [ae_iff]
  simpa using measure_singleton (μ := gaussianReal (m * (1 - 0)) (2 * Real.toNNReal (1 - 0))) x

/-- A Brownian law with diffusion coefficient `2` is not a point mass. -/
theorem glueH_dirac_ne_brownianLaw (c : C(ℝ, ℝ)) (m : ℝ) :
    Measure.dirac c ≠ (brownianLaw 2 m : Measure C(ℝ, ℝ)) := by
  intro h
  have h0 := ae_iff.1 (glueH_ae_increment_ne m (c 1 - c 0))
  rw [← h, Measure.dirac_apply_of_mem (by simp)] at h0
  exact one_ne_zero h0

/-- **DZ Theorem 2.9 (invariance), assembly form, from SH15.** -/
theorem stationaryHorizonInvariance_of_dzStationarity
    (hSH : StationaryHorizon.DZStationarityStatement)
    (P : ProbabilityMeasure C(DirectedLandscapeDomain, ℝ)) (hP : IsDirectedLandscapeLaw P) :
    StationaryHorizonInvarianceStatement P := by
  unfold DZStationarityStatement at hSH
  intro k a ha s t hst
  have hv : (0 : ℝ≥0) < 2 := by norm_num
  have hSH' := hSH P hP k a ha s t hst
  set μ : Measure (Fin k → C(ℝ, ℝ)) := dzInputLaw a
  set ν : Measure C(DirectedLandscapeDomain, ℝ) := (P : Measure C(DirectedLandscapeDomain, ℝ))
  set G : (Fin k → C(ℝ, ℝ)) × C(DirectedLandscapeDomain, ℝ) → Fin k → C(ℝ, ℝ) :=
    fun q i => supConvCentered (dzHorizon q.1 i) (PathLaws.DL.continuumLandscapeSlab s t hst q.2)
    with hGdef
  have hdz : AEMeasurable (dzHorizon (k := k)) μ := aemeasurable_dzHorizon hv ha
  have hG : AEMeasurable G (μ.prod ν) := by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · exact (measurable_of_subsingleton_codomain G).aemeasurable
    by_contra h
    have h0 := Measure.map_of_not_aemeasurable_of_ne_zero h (IsProbabilityMeasure.ne_zero _)
    rw [hSH'] at h0
    have h1 := congrArg (Measure.map fun R : Fin k → C(ℝ, ℝ) => R ⟨0, hk⟩) h0
    rw [AEMeasurable.map_map_of_aemeasurable (measurable_pi_apply _).aemeasurable hdz,
      Measure.map_dirac' (measurable_pi_apply _)] at h1
    exact glueH_dirac_ne_brownianLaw _ _ ((dzHorizon_marginal a ha _).symm.trans h1).symm
  have hmarg (i : Fin k) : (μ.prod ν).map (fun q => G q i) = bmLaw 2 (a i) := by
    have h := congrArg (Measure.map fun R : Fin k → C(ℝ, ℝ) => R i) hSH'
    rw [AEMeasurable.map_map_of_aemeasurable (measurable_pi_apply i).aemeasurable hG,
      AEMeasurable.map_map_of_aemeasurable (measurable_pi_apply i).aemeasurable hdz] at h
    exact h.trans (dzHorizon_marginal a ha i)
  have hcont : ∀ᵐ q ∂(μ.prod ν), ∀ i, Continuous fun y =>
      supConv (dzHorizon q.1 i) (PathLaws.DL.continuumLandscapeSlab s t hst q.2) y -
        supConv (dzHorizon q.1 i) (PathLaws.DL.continuumLandscapeSlab s t hst q.2) 0 := by
    refine ae_all_iff.2 fun i => ?_
    have hnz : ∀ᵐ q ∂(μ.prod ν), G q i 1 - G q i 0 ≠ 0 := by
      refine ae_of_ae_map (p := fun f : C(ℝ, ℝ) => f 1 - f 0 ≠ 0) (f := fun q => G q i)
        ((measurable_pi_apply i).comp_aemeasurable hG) ?_
      rw [hmarg i]
      exact glueH_ae_increment_ne (a i) 0
    filter_upwards [hnz] with q hq
    by_contra hc
    apply hq
    simp only [hGdef, supConvCentered, dite_eq_right hc]
    simp
  have hae : horizonEvolve s t hst ∘ Prod.map horizon dovToField =ᵐ[μ.prod ν]
      (fun (R : Fin k → C(ℝ, ℝ)) (i : Fin k) (y : ℝ) => R i y) ∘ G := by
    filter_upwards [hcont, Measure.quasiMeasurePreserving_fst.ae (ae_horizon_eq_dzHorizon ha)]
      with q hq hq1
    funext i y
    change horizonEvolve s t hst (horizon q.1, dovToField q.2) i y = G q i y
    simp only [hGdef, supConvCentered, dite_eq_left (hq i)]
    rw [hq1]
    rfl
  have hL : (dovFieldLaw P : Measure KPZDirectedLandscape.Field) = ν.map dovToField := rfl
  have hR : horizonLaw a = μ.map horizon := rfl
  calc ((horizonLaw a).prod (dovFieldLaw P : Measure KPZDirectedLandscape.Field)).map (horizonEvolve
    s t hst)
      = (μ.prod ν).map (horizonEvolve s t hst ∘ Prod.map horizon dovToField) := by
        rw [hL, hR, Measure.map_prod_map _ _ (measurable_horizon k) measurable_dovToField,
          Measure.map_map (measurable_horizonEvolve s t hst)
            ((measurable_horizon k).prodMap measurable_dovToField)]
    _ = (μ.prod ν).map ((fun (R : Fin k → C(ℝ, ℝ)) (i : Fin k) (y : ℝ) => R i y) ∘ G) :=
        Measure.map_congr hae
    _ = ((μ.prod ν).map G).map fun (R : Fin k → C(ℝ, ℝ)) (i : Fin k) (y : ℝ) => R i y :=
        (AEMeasurable.map_map_of_aemeasurable (measurable_horizon_coe k).aemeasurable hG).symm
    _ = (horizonLaw a).map fun R i y => R i y := by
        rw [hSH', horizonLaw_eq_dzHorizonLaw ha]

end KPZIdentification.DZ

end
