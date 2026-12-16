/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Identity.Defs.Tests
public import LeanPool.FPPFluctuations.Curvature.Found.Useful.Defs
import LeanPool.FPPFluctuations.Curvature.Marks.Repair.Wop
import LeanPool.FPPFluctuations.Curvature.Marks.Repair.Asymptotic
import Mathlib.Tactic.Linarith

/-! Simultaneous one-layer tests for a polynomial family of transported fields. -/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace FPPCurvature

open CurvatureVariance FPPLattice

/-- Apply the interval tail to each translated field with a prescribed entrance line.
A polynomial bound on the number of fields and lines is sufficient. -/
theorem repair_intervalTests_event_of_inputs
    (h_intervalZ_tail_and_freq : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
    (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
    ∃ c₁ uStar : ℝ, 0 < c₁ ∧ 0 < uStar ∧ uStar ≤ 1 / 4 ∧
    ∀ ε : ℝ, 0 < ε → ε < 1 → ∃ Cε₀ : ℝ, 0 < Cε₀ ∧ ∀ Cε : ℝ, Cε₀ ≤ Cε →
      (∃ C c κ : ℝ, 0 < C ∧ 0 < c ∧ 0 < κ ∧ ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 5 / 4 →
        ∀ a b : ℤ, a < b → ((b - a) * (k ^ 19) : ℝ) ≤ 2 * (4 * ((k : ℝ) ^ 20) ^ (101 / 100 : ℝ)) → ∀
        h : ℝ,
          Measurable (intervalZ μ t h ((k ^ 19)) a b c₁ uStar ε Cε) ∧
          (∀ ω ω' : Config 1, (∀ e : Edge 1, (∃ i : ℤ, a ≤ i ∧ i < b ∧ InLayer ((k ^ 19)) i e) →
              ω e = ω' e) →
            intervalZ μ t h ((k ^ 19)) a b c₁ uStar ε Cε ω =
              intervalZ μ t h ((k ^ 19)) a b c₁ uStar ε Cε ω') ∧
          ∀ s : ℝ, 0 ≤ s → P {ω | ENNReal.ofReal s < intervalZ μ t h ((k ^ 19)) a b c₁ uStar ε Cε ω}
          ≤
            ENNReal.ofReal (C * Real.exp (-c * s ^ κ))) ∧
      ∀ lam : ℝ, 0 < lam → ∀ lam₁ lam₂ : ℝ, 0 < lam₁ → lam₁ < lam₂ → lam₂ < 1 / 20 →
        ∀ δ₀ D : ℝ, 0 < δ₀ → 0 < D → ∃ Z C : ℝ, 1 ≤ Z ∧ 0 < C ∧ ∃ k₀ : ℕ,
          ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 5 / 4 →
            P {ω | ∃ i₀ y₀ : ℤ, |i₀ * ((k : ℤ) ^ 19)| ≤ (k ^ 20 : ℤ) ^ 3 ∧ |y₀| ≤ (k ^ 20 : ℤ) ^ 3 ∧
              δ₀ * (radiiExps (k ^ 20) ((k ^ 19)) lam₁ lam₂).card <
                (((radiiExps (k ^ 20) ((k ^ 19)) lam₁ lam₂).filter fun j =>
                  ENNReal.ofReal Z < shellZ μ t (y₀ - t * (i₀ * (k ^ 19))) ((k ^ 19)) ((4 * ((k : ℝ)
                  ^ 20) ^ (101 / 100 : ℝ)))
                    c₁ uStar ε Cε lam i₀ ((2 : ℝ) ^ j * (k ^ 19)) ω).card : ℝ)} ≤
              ENNReal.ofReal (C * ((k : ℝ) ^ 20) ^ (-D)))
    (h_intervalTests_of_intervalZ_le : ∀ (μ : PtNorm 1) (t h : ℝ) (L : ℕ) (_hL : 1 ≤ L) (a b : ℤ)
    (_hab : a < b) (c₁ uStar ε Cε : ℝ) (_hCε : 0 ≤ Cε) (ω : Config 1) (Z : ℝ)
    (_hZ : intervalZ μ t h L a b c₁ uStar ε Cε ω ≤ ENNReal.ofReal Z),
    IntervalTests μ t h L a b c₁ uStar ε Cε Z ω)
    (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    ∃ c₁ uStar Cε B : ℝ, 0 < c₁ ∧ 0 < uStar ∧ 0 < Cε ∧ 0 < B ∧
      ∀ D A C₀ : ℝ, 0 < D → 0 ≤ A → 0 < C₀ → ∃ C : ℝ, 0 < C ∧ ∃ k₀ : ℕ,
        ∀ k ≥ k₀, ∀ t : ℝ, |t| ≤ 1 → ∀ {ι : Type} (S : Finset ι),
          (S.card : ℝ) ≤ C₀ * ((k : ℝ) ^ 20) ^ A →
          ∀ (i : ι → ℤ) (y : ι → ℤ) (field : ι → RSample → Config 1),
          (∀ j ∈ S, MeasurePreserving (field j) (sampleLaw F) P) →
          ∃ G : Set RSample, MeasurableSet G ∧
            sampleLaw F Gᶜ ≤ ENNReal.ofReal (C * ((k : ℝ) ^ 20) ^ (-D)) ∧
            ∀ ω ∈ G, ∀ j ∈ S,
              IntervalTests μ t ((y j : ℝ) - t * (i j * (k ^ 19))) (k ^ 19)
                (i j) (i j + 1) c₁ uStar (1 / 2) Cε (Real.log ((k : ℝ) ^ 20) ^ B) (field j ω) := by
  obtain ⟨c₁, uStar, hc₁, huStar, _, hε⟩ := h_intervalZ_tail_and_freq F hU P hP μ hμ
  obtain ⟨Cε, hCε, hCe⟩ := hε (1 / 2) (by norm_num) (by norm_num)
  obtain ⟨C, c, κ, hC, hc, hκ, kt, htail⟩ := (hCe Cε le_rfl).1
  refine ⟨c₁, uStar, Cε, 2 / κ, hc₁, huStar, hCε, by positivity, ?_⟩
  intro D A C₀ hD hA hC₀
  obtain ⟨ke, hke⟩ := repair_eventually_pow_nat (p := 20) (by decide)
    (repair_eventually_stretchedExp_log_le_rpow (D := D + A) hc hκ)
  refine ⟨C₀ * C, by positivity, max 1 (max kt ke), ?_⟩
  intro k hk t ht ι S hcard i y field hfield
  have hk₁ : 1 ≤ k := (le_max_left _ _).trans hk
  have hkt : kt ≤ k := (le_max_left _ _).trans ((le_max_right _ _).trans hk)
  have hke' : ke ≤ k := (le_max_right _ _).trans ((le_max_right _ _).trans hk)
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk₁
  have hLn : (k : ℝ) ^ 19 ≤ (k : ℝ) ^ 20 := pow_le_pow_right₀ hkR (by decide)
  have hn : (1 : ℝ) ≤ (k : ℝ) ^ 20 := one_le_pow₀ hkR
  have htime : (k : ℝ) ^ 19 ≤ 2 * (4 * ((k : ℝ) ^ 20) ^ (101 / 100 : ℝ)) := by
    have hh := Real.rpow_le_rpow_of_exponent_le hn (by norm_num : (1 : ℝ) ≤ 101 / 100)
    rw [Real.rpow_one] at hh
    exact hLn.trans (hh.trans (by linarith only [hh, hn]))
  let Z := Real.log ((k : ℝ) ^ 20) ^ (2 / κ)
  let E (j : ι) := {ω : Config 1 |
    intervalZ μ t ((y j : ℝ) - t * (i j * (k ^ 19))) (k ^ 19) (i j) (i j + 1)
      c₁ uStar (1 / 2) Cε ω ≤ ENNReal.ofReal Z}
  have hmeas (j : ι) : MeasurableSet (E j) := by
    exact measurableSet_le (measurable_intervalZ ..) measurable_const
  have hprob (j : ι) (hj : j ∈ S) :
      sampleLaw F ((field j) ⁻¹' E j)ᶜ ≤ ENNReal.ofReal (C * ((k : ℝ) ^ 20) ^ (-(D + A))) := by
    rw [← preimage_compl, (hfield j hj).measure_preimage (hmeas j).compl.nullMeasurableSet]
    have hlen : (((i j + 1 : ℤ) : ℝ) - (i j : ℝ)) * (k : ℝ) ^ 19 = (k : ℝ) ^ 19 := by
      push_cast
      ring
    have htail' := htail k hkt t (ht.trans (by norm_num)) (i j) (i j + 1) (by omega)
      (by rw [hlen]; exact htime) ((y j : ℝ) - t * (i j * (k ^ 19)))
    have hbound := (htail'.2.2 Z (Real.rpow_nonneg (Real.log_nonneg hn) _)).trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hke k hke') hC.le))
    simpa only [E, compl_ofPred, not_le] using hbound
  obtain ⟨G, hG, htailG, hall⟩ := repair_measurableWitness_biInter_finset
    (zero_lt_one.trans_le hn) hC.le hcard hprob
  refine ⟨G, hG, htailG, fun ω hω j hj => ?_⟩
  exact h_intervalTests_of_intervalZ_le μ t _ _ (one_le_pow₀ hk₁) _ _ (by omega)
    _ _ _ _ hCε.le _ _ (hall ω hω j hj)

end FPPCurvature
