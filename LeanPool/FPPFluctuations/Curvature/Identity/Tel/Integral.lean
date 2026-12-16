/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import LeanPool.FPPFluctuations.Curvature.Identity.Defs.Sites
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.TimeConstant.IsTimeConstant
import LeanPool.FPPFluctuations.Curvature.Found.Sample.Laws
import LeanPool.FPPFluctuations.Curvature.Identity.Tel.Bounds
import LeanPool.FPPFluctuations.Curvature.Identity.Tel.LayerLaw
import LeanPool.FPPFluctuations.Curvature.Identity.Tel.Measurable
import LeanPool.FPPFluctuations.Curvature.Brownian.Crude.Group
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Model
import Mathlib.Tactic.NormNum

/-! The expectation of the modified minimum, and the moment estimates used to
integrate the telescoping sum (pl:3385, 3435–3438). -/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace FPPCurvature

open CurvatureVariance FPPLattice CurvatureVariance.Infra.FPP

theorem tel_measurable_dispMin_at_lag (μ : PtNorm 1) (t : ℝ) (L d : ℕ)
    (pr : LayerProblem) (i : ℕ) (b : ℝ) :
    Measurable (fun ω : Config 1 => (dispMin μ t L d pr ω i b).toReal) :=
  ((tel_measurable_dispMin μ t L d pr i).comp
    (measurable_id.prodMk measurable_const)).ereal_toReal

theorem tel_ae_vMinus_eq_dispMin_mod (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (t : ℝ) (L d n : ℕ) (pr : LayerProblem) {i : ℕ} (hi : i < pr.m)
    (b : ℝ) (hcont : ∀ᵐ ω ∂P, ∀ y, continuation μ t L pr ω i y ≠ ⊥) :
    ∀ᵐ ω ∂sampleLaw F, vMinus μ t L d n pr ω i b =
      dispMin μ t L d pr (lagModField μ t L d n pr ω i b) i b := by
  have hh := tel_measurePreserving_lagModField F hP μ t L d n pr i b
  filter_upwards [hh.quasiMeasurePreserving.ae hcont] with ω hω
  exact tel_vMinus_eq_dispMin_mod μ t L d n pr ω hi b hω

theorem tel_integral_vMinus_eq_integral_dispMin (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (t : ℝ) (L d n : ℕ) (pr : LayerProblem) {i : ℕ} (hi : i < pr.m)
    (b : ℝ) (hcont : ∀ᵐ ω ∂P, ∀ y, continuation μ t L pr ω i y ≠ ⊥)
    (hd : Integrable (fun ω => (dispMin μ t L d pr ω i b).toReal) P) :
    Integrable (fun ω => (vMinus μ t L d n pr ω i b).toReal) (sampleLaw F) ∧
    Integrable (fun ω => (dispMin μ t L d pr (primaryField ω) i b).toReal) (sampleLaw F) ∧
    ∫ ω, (vMinus μ t L d n pr ω i b).toReal ∂sampleLaw F =
      ∫ ω, (dispMin μ t L d pr (primaryField ω) i b).toReal ∂sampleLaw F := by
  have hh := tel_measurePreserving_lagModField F hP μ t L d n pr i b
  have hp := measurePreserving_primaryField F hP
  have hEq := tel_ae_vMinus_eq_dispMin_mod F P hP μ t L d n pr hi b hcont
  have hreal : (fun ω => (vMinus μ t L d n pr ω i b).toReal) =ᵐ[sampleLaw F]
      (fun ω => (dispMin μ t L d pr (lagModField μ t L d n pr ω i b) i b).toReal) :=
    hEq.mono fun _ h => congrArg EReal.toReal h
  refine ⟨(hh.integrable_comp_of_integrable hd).congr hreal.symm,
    hp.integrable_comp_of_integrable hd, ?_⟩
  rw [integral_congr_ae hreal]
  have hm := tel_measurable_dispMin_at_lag μ t L d pr i b
  rw [← integral_map hh.measurable.aemeasurable hm.aestronglyMeasurable, hh.map_eq,
    ← integral_map hp.measurable.aemeasurable hm.aestronglyMeasurable, hp.map_eq]

theorem tel_integrable_levelMin {P : Measure (Config 1)} [IsProbabilityMeasure P]
    (μ : PtNorm 1) (t : ℝ) (L : ℕ) (pr : LayerProblem)
    (hgrp : ∀ J, (pr.grp J).Nonempty)
    (hlevel : ∀ᵐ ω ∂P, ∀ J, levelMin μ t L pr J ω =
      ((groupValue L pr.m pr.q (pr.grp J) (pr.price J) 0 ω -
        pr.m * L * dualSlopeCost μ (deriv (slopeCost μ) t) : ℝ) : EReal))
    (hprof : ∀ y : ℤ, Integrable (fun ω => (layeredProfile L pr.m pr.q ω y).toReal ^ 2) P)
    (J : Cls) : Integrable (fun ω => (levelMin μ t L pr J ω).toReal) P := by
  have hi := crude_integrable_groupValue_sq (hgrp J) (pr.price J) 0 hprof
  have hv := crude_integrable_of_rpow
    (measurable_groupValue L pr.m pr.q (pr.grp J) (pr.price J) 0) (by norm_num : (1 : ℝ) ≤ 2)
    (by simpa only [Real.rpow_two, sq_abs] using hi)
  refine (hv.sub (integrable_const (pr.m * L * dualSlopeCost μ (deriv (slopeCost μ) t)))).congr ?_
  filter_upwards [hlevel] with ω hω
  rw [hω J, EReal.toReal_coe]
  rfl

/-- The modified minimum and the displaced minimum are integrable and have equal expectations. -/
theorem integral_vMinus_eq_integral_dispMin_of_inputs
    (h_ae_levelMin_eq : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
    (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
    ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 1 → ∀ x : ℝ, |x| ≤ 1 → ∀ pr : LayerProblem,
      pr.q = respTilt μ k t x → 1 ≤ pr.m → (∀ J, (pr.grp J).Nonempty) →
      ∀ᵐ ω ∂P, (∀ (J : Cls) (i : ℕ), 1 ≤ i → i ≤ pr.m → ∀ y : ℤ,
          arrival μ t ((k ^ 19)) pr J ω i y ≠ ⊥ ∧ arrival μ t ((k ^ 19)) pr J ω i y ≠ ⊤) ∧
        (∀ i : ℕ, i ≤ pr.m → ∀ y : ℤ,
          continuation μ t ((k ^ 19)) pr ω i y ≠ ⊥ ∧ continuation μ t ((k ^ 19)) pr ω i y ≠ ⊤) ∧
        (∀ (J : Cls) (i : ℕ), i ≤ pr.m → levelMin μ t ((k ^ 19)) pr J ω =
          ⨅ y : ℤ, arrival μ t ((k ^ 19)) pr J ω i y + continuation μ t ((k ^ 19)) pr ω i y) ∧
        (∀ J : Cls, levelMin μ t ((k ^ 19)) pr J ω =
          ((groupValue (k ^ 19) pr.m pr.q (pr.grp J) (pr.price J) 0 ω -
            pr.m * (k ^ 19 : ℕ) * dualSlopeCost μ (deriv (slopeCost μ) t) : ℝ) : EReal)))
    (h_layeredProfile_attain_moments_of_useful : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (_hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (_hP : IsIIDWeights P F) (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
    ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 1 → ∀ x : ℝ, |x| ≤ 1 → ∀ m : ℕ, 1 ≤ m →
      (∀ y : ℤ, ∀ᵐ ω ∂P, ∃ w : ℤ, layeredProfile (k ^ 19) m (respTilt μ k t x) ω y =
          (layeredTime (k ^ 19) 0 m ω y w : EReal) +
            ((-(respTilt μ k t x * ((w : ℝ) - y)) : ℝ) : EReal) ∧
          layeredTime (k ^ 19) 0 m ω y w ≠ ⊤) ∧
      (∀ y : ℤ, Measurable (layeredProfile (k ^ 19) m (respTilt μ k t x) · y)) ∧
      (∀ y₀ : ℤ, P.map (fun ω (y : ℤ) =>
          (layeredProfile (k ^ 19) m (respTilt μ k t x) ω (y + y₀)).toReal) =
        P.map (fun ω (y : ℤ) => (layeredProfile (k ^ 19) m (respTilt μ k t x) ω y).toReal)) ∧
      ∀ r : ℝ, 1 ≤ r → ∃ C : ℝ, 0 < C ∧ ∀ y : ℤ,
        Integrable (fun ω => |(layeredProfile (k ^ 19) m (respTilt μ k t x) ω y).toReal| ^ r) P ∧
        ∫ ω, |(layeredProfile (k ^ 19) m (respTilt μ k t x) ω y).toReal| ^ r ∂P ≤
          C * ((m : ℝ) * (k : ℝ) ^ 19) ^ r)
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 1 → ∀ x : ℝ, |x| ≤ 1 → ∀ pr : LayerProblem,
      pr.q = respTilt μ k t x → 1 ≤ pr.m → (∀ J, (pr.grp J).Nonempty) →
      (∀ y ∈ pr.grp .A, ∀ y' ∈ pr.grp .B, y < y') →
      ∀ i : ℕ, i < pr.m → ∀ b : ℝ, |b| ≤ ((k : ℝ) ^ 20) ^ 4 →
        Integrable (fun ω => (vMinus μ t ((k ^ 19)) (respShift μ k t) (k ^ 20) pr ω i b).toReal)
          (sampleLaw F) ∧
        Integrable (fun ω => (dispMin μ t ((k ^ 19)) (respShift μ k t) pr (primaryField ω) i
          b).toReal)
          (sampleLaw F) ∧
        ∫ ω, (vMinus μ t ((k ^ 19)) (respShift μ k t) (k ^ 20) pr ω i b).toReal ∂sampleLaw F =
          ∫ ω, (dispMin μ t ((k ^ 19)) (respShift μ k t) pr (primaryField ω) i b).toReal ∂sampleLaw
            F := by
  obtain ⟨a, ha, hm⟩ := hU.exp_moment
  have hF := integrable_coe_of_exp ha hm
  obtain ⟨kA, hA⟩ := h_ae_levelMin_eq F hU P hP μ hμ
  obtain ⟨kM, hM⟩ := h_layeredProfile_attain_moments_of_useful F hU P hP μ hμ
  refine ⟨max 2 (max kA kM), ?_⟩
  intro k hk t ht x hx pr hq hm hgrp _ i hi b hb
  have hk2 := (le_max_left 2 (max kA kM)).trans hk
  have hkA := (le_max_left kA kM).trans ((le_max_right 2 _).trans hk)
  have hkM := (le_max_right kA kM).trans ((le_max_right 2 _).trans hk)
  have hL : 2 ≤ k ^ 19 := hk2.trans (Nat.le_self_pow (by decide) _)
  have h := hA k hkA t ht x hx pr hq hm hgrp
  obtain ⟨_, _, hmom⟩ := (hM k hkM t ht x hx pr.m hm).2.2.2 2 (by norm_num)
  have hprof (y : ℤ) : Integrable (fun ω => (layeredProfile (k ^ 19) pr.m pr.q ω y).toReal ^ 2) P
    := by
    simpa only [hq, Real.rpow_two, sq_abs] using (hmom y).1
  have hcont := h.mono fun ω hω y => (hω.2.1 i hi.le y).1
  have hcut := h.mono fun ω hω J => hω.2.2.1 J i hi.le
  have hlevel := h.mono fun ω hω => hω.2.2.2
  have hfin : ∀ᵐ ω ∂P, ∀ J, ∃ r : ℝ, levelMin μ t (k ^ 19) pr J ω = (r : EReal) :=
    hlevel.mono fun ω hω J => ⟨_, hω J⟩
  have hI := tel_integrable_levelMin μ t (k ^ 19) pr hgrp hlevel hprof
  obtain ⟨G, hG, hdom⟩ := tel_dispMin_dominated F P hP hF μ t hL
    (respShift μ k t) pr (hgrp .A) i _ hcut hfin hI
  have hd : Integrable (fun ω => (dispMin μ t (k ^ 19) (respShift μ k t) pr ω i b).toReal) P :=
    hG.mono' (tel_measurable_dispMin_at_lag μ t _ _ pr i b).aestronglyMeasurable
      (hdom.mono fun ω hω => by rw [Real.norm_eq_abs]; exact (hω b hb).2.2)
  exact tel_integral_vMinus_eq_integral_dispMin F P hP μ t _ _ _ pr hi b hcont hd

end FPPCurvature
