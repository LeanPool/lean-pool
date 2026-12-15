/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Identity.Defs.Tests
public import LeanPool.FPPFluctuations.Curvature.Identity.Defs.Problem
import LeanPool.FPPFluctuations.Curvature.Marks.Repair.Crossing
import LeanPool.FPPFluctuations.Curvature.Marks.Repair.Events

/-! Simultaneous crossing cost bounds for polynomially many entrance sites and fields. -/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace FPPCurvature

open CurvatureVariance FPPLattice

/-- Convert the joint interval tests into joint crossing bounds at polylogarithmic widths. -/
theorem repair_crossing_event_of_inputs
    (h_intervalZ_tail_and_freq : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
    (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
    ∃ c₁ uStar : ℝ, 0 < c₁ ∧ 0 < uStar ∧ uStar ≤ 1 / 4 ∧
    ∀ ε : ℝ, 0 < ε → ε < 1 → ∃ Cε₀ : ℝ, 0 < Cε₀ ∧ ∀ Cε : ℝ, Cε₀ ≤ Cε →
      (∃ C c κ : ℝ, 0 < C ∧ 0 < c ∧ 0 < κ ∧ ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 5 / 4 →
        ∀ a b : ℤ, a < b → ((b - a) * (k ^ 19) : ℝ) ≤ 2 * (4 * ((k : ℝ) ^ 20) ^ (101 / 100 : ℝ)) →
          ∀ h : ℝ,
          Measurable (intervalZ μ t h ((k ^ 19)) a b c₁ uStar ε Cε) ∧
          (∀ ω ω' : Config 1, (∀ e : Edge 1, (∃ i : ℤ, a ≤ i ∧ i < b ∧ InLayer ((k ^ 19)) i e) →
              ω e = ω' e) →
            intervalZ μ t h ((k ^ 19)) a b c₁ uStar ε Cε ω =
              intervalZ μ t h ((k ^ 19)) a b c₁ uStar ε Cε ω') ∧
          ∀ s : ℝ, 0 ≤ s → P {ω | ENNReal.ofReal s < intervalZ μ t h ((k ^ 19)) a b c₁ uStar ε Cε
            ω} ≤
            ENNReal.ofReal (C * Real.exp (-c * s ^ κ))) ∧
      ∀ lam : ℝ, 0 < lam → ∀ lam₁ lam₂ : ℝ, 0 < lam₁ → lam₁ < lam₂ → lam₂ < 1 / 20 →
        ∀ δ₀ D : ℝ, 0 < δ₀ → 0 < D → ∃ Z C : ℝ, 1 ≤ Z ∧ 0 < C ∧ ∃ k₀ : ℕ,
          ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 5 / 4 →
            P {ω | ∃ i₀ y₀ : ℤ, |i₀ * ((k : ℤ) ^ 19)| ≤ (k ^ 20 : ℤ) ^ 3 ∧ |y₀| ≤ (k ^ 20 : ℤ) ^ 3 ∧
              δ₀ * (radiiExps (k ^ 20) ((k ^ 19)) lam₁ lam₂).card <
                (((radiiExps (k ^ 20) ((k ^ 19)) lam₁ lam₂).filter fun j =>
                  ENNReal.ofReal Z < shellZ μ t (y₀ - t * (i₀ * (k ^ 19))) ((k ^ 19)) ((4 * ((k :
                    ℝ) ^ 20) ^ (101 / 100 : ℝ)))
                    c₁ uStar ε Cε lam i₀ ((2 : ℝ) ^ j * (k ^ 19)) ω).card : ℝ)} ≤
              ENNReal.ofReal (C * ((k : ℝ) ^ 20) ^ (-D)))
    (h_intervalTests_of_intervalZ_le : ∀ (μ : PtNorm 1) (t h : ℝ) (L : ℕ) (_hL : 1 ≤ L) (a b : ℤ)
    (_hab : a < b) (c₁ uStar ε Cε : ℝ) (_hCε : 0 ≤ Cε) (ω : Config 1) (Z : ℝ)
    (_hZ : intervalZ μ t h L a b c₁ uStar ε Cε ω ≤ ENNReal.ofReal Z),
    IntervalTests μ t h L a b c₁ uStar ε Cε Z ω)
    (h_kernelPrice_eq_tangentLine : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
    (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (t : ℝ) (_ht : |t| ≤ 5 / 4) (z : Vertex 1),
    kernelPrice μ t z = tangentLine μ t (deriv (slopeCost μ) t) z)
    (h_profileE_profileK_bounds_of_useful : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hU :
      UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
    (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
    ∃ p₀ p₁ c C u₀ : ℝ, 1 < p₀ ∧ p₀ ≤ p₁ ∧ 0 < c ∧ 0 < C ∧ 0 < u₀ ∧
      ∀ t : ℝ, |t| ≤ 5 / 4 → ∀ s : ℝ, 1 ≤ s →
        (∀ B : ℝ, 1 ≤ B → B * scaleU μ s t ≤ u₀ →
          c * B ^ p₀ * scaleR μ s t ≤ profileE μ t s B ∧
          profileE μ t s B ≤ C * B ^ p₁ * scaleR μ s t) ∧
        (∀ y : ℝ, 0 ≤ profileK μ t s y ∧
          profileK μ t s y ≤ C * (1 + |y| / scaleW μ s t) ^ p₁ * scaleR μ s t))
    (h_scaleU_le_rpow_of_useful : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (_hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (_hP : IsIIDWeights P F) (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
    ∃ γ C : ℝ, 0 < γ ∧ 0 < C ∧ ∀ t : ℝ, |t| ≤ 5 / 4 →
      scaleR μ 1 t ≤ C ∧ ∀ s : ℝ, 1 ≤ s → scaleU μ s t ≤ C * s ^ (-γ))
    (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) (A : ℝ) (hA : 0 ≤ A) :
    ∃ B : ℝ, 1 < B ∧ ∀ D E C₀ : ℝ, 0 < D → 0 ≤ E → 0 < C₀ → ∃ C : ℝ, 0 < C ∧ ∃ k₀ : ℕ,
      ∀ k ≥ k₀, ∀ t : ℝ, |t| ≤ 1 → ∀ {ι : Type} (S : Finset ι),
        (S.card : ℝ) ≤ C₀ * ((k : ℝ) ^ 20) ^ E →
        ∀ (i : ι → ℤ) (y : ι → ℤ) (field : ι → RSample → Config 1),
          (∀ j ∈ S, MeasurePreserving (field j) (sampleLaw F) P) →
          ∃ G : Set RSample, MeasurableSet G ∧
            sampleLaw F Gᶜ ≤ ENNReal.ofReal (C * ((k : ℝ) ^ 20) ^ (-D)) ∧
            ∀ ω ∈ G, ∀ j ∈ S, ∀ w : ℤ,
              |(w : ℝ) - y j - t * (k : ℝ) ^ 19| ≤
                Real.log ((k : ℝ) ^ 20) ^ A * scaleW μ ((k : ℝ) ^ 19) t →
              ((-(Real.log ((k : ℝ) ^ 20) ^ B * scaleR μ ((k : ℝ) ^ 19) t) : ℝ) : EReal) ≤
                layerKernel μ t (k ^ 19) (i j) (field j ω) (y j) w ∧
              layerKernel μ t (k ^ 19) (i j) (field j ω) (y j) w ≤
                ((Real.log ((k : ℝ) ^ 20) ^ B * scaleR μ ((k : ℝ) ^ 19) t : ℝ) : EReal) := by
  obtain ⟨c₁, uStar, Cε, B₀, _hc₁, huStar, hCε, _hB₀, htests⟩ :=
    repair_intervalTests_event_of_inputs h_intervalZ_tail_and_freq h_intervalTests_of_intervalZ_le
      F hU P hP μ hμ
  obtain ⟨γ, M, hγ, hM, hsmall⟩ := h_scaleU_le_rpow_of_useful F hU P hP μ hμ
  obtain ⟨p₀, p, _, K, _, hp₀, hp, _, hK, _, hprofile⟩ :=
    h_profileE_profileK_bounds_of_useful F hU P hP μ hμ
  obtain ⟨kr, hrad⟩ := repair_crossing_shape_eventually μ hM hγ huStar (A := A)
    (fun t ht s hs => (hsmall t (ht.trans (by norm_num))).2 s hs)
  obtain ⟨B, hB, N, hb⟩ := repair_crossing_polylog μ hA hCε
    ((zero_lt_one.trans hp₀).le.trans hp) hK
    (fun t ht s hs => (hprofile t (ht.trans (by norm_num)) s hs).2)
  obtain ⟨kn, hkn⟩ := exists_nat_ge N
  refine ⟨B, hB, fun D E C₀ hD hE hC₀ => ?_⟩
  obtain ⟨C, hC, kt, h⟩ := htests D E C₀ hD hE hC₀
  refine ⟨C, hC, max 1 (max kr (max kn kt)), ?_⟩
  intro k hk t ht ι S hcard i y field hfield
  have hn : N ≤ (k : ℝ) ^ 20 := hkn.trans (by
    exact_mod_cast (show kn ≤ k ^ 20 from (show kn ≤ k by omega).trans
      (Nat.le_self_pow (by decide) _)))
  obtain ⟨G, hG, htail, hall⟩ := h k (by omega) t ht S hcard i y field hfield
  refine ⟨G, hG, htail, fun ω hω j hj w hw => ?_⟩
  have hL : 1 ≤ k ^ 19 := one_le_pow₀ (by omega : 1 ≤ k)
  have he := h_kernelPrice_eq_tangentLine F hU P hP μ hμ t
    (ht.trans (by norm_num)) (vtx (k ^ 19 : ℕ) (w - y j))
  have hs : |(w : ℝ) - y j - t * ((k ^ 19 : ℕ) : ℝ)| ≤
      uStar * ((k ^ 19 : ℕ) : ℝ) := by
    simpa only [Nat.cast_pow] using hw.trans (hrad k (by omega) t ht)
  have hw' : |(w : ℝ) - y j - t * ((k ^ 19 : ℕ) : ℝ)| ≤
      Real.log ((k : ℝ) ^ 20) ^ A * scaleW μ ((k ^ 19 : ℕ) : ℝ) t := by
    simpa only [Nat.cast_pow] using hw
  have htested : IntervalTests μ t ((y j : ℝ) - t * (i j * ((k ^ 19 : ℕ) : ℝ)))
      (k ^ 19) (i j) (i j + 1) c₁ uStar (1 / 2) Cε (Real.log ((k : ℝ) ^ 20) ^ B₀) (field j ω) := by
    simpa only [Nat.cast_pow] using hall ω hω j hj
  have hh := hb ((k : ℝ) ^ 20) hn (k ^ 19) hL t ht (i j) (y j) w (field j ω) c₁ uStar
    htested hs hw' he
  simpa only [Nat.cast_pow] using hh

end FPPCurvature
