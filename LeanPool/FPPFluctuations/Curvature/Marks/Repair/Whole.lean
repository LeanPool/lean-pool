/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Identity.Defs.Tests
public import LeanPool.FPPFluctuations.Curvature.Identity.Defs.Sites
public import LeanPool.FPPFluctuations.Curvature.Found.Defs.Predicates
public import LeanPool.FPPFluctuations.Curvature.Brownian.Defs.Response
import LeanPool.FPPFluctuations.Curvature.Marks.Repair.Wop
import Mathlib.Tactic.Linarith

/-! The two visit bounds from l:whole on a finite family of translated fields. -/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace FPPCurvature

open CurvatureVariance FPPLattice

/-- Extract the layer and full-scale visit clauses from l:whole at length `k ^ 19` and
transfer them to a polynomial family of fields, uniformly in the initial height and interval. -/
theorem repair_whole_event_of_inputs
    (h_whole_holdsWOP : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
    (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (A₀ : ℝ) (_hA₀ : 0 < A₀) (ζ : ℝ) (_hζ : 0 < ζ)
    (_hζ' : ζ < 1 / 100),
    ∃ Cp Bp : ℝ, 0 < Cp ∧ 0 < Bp ∧
      HoldsWOP P (fun q : {q : ℕ × ℝ // 2 ≤ q.1 ∧ |q.2| ≤ 5 / 4} => q.val.1 ^ 20) fun q =>
        {ω | ∀ (a b : ℤ), 0 ≤ a → a < b →
          (b * (q.val.1 ^ 19) : ℝ) ≤ 2 * respLayers ζ q.val.1 * (q.val.1 ^ 19) →
          ∀ y : ℤ, |(y : ℝ)| ≤ ((q.val.1 : ℝ) ^ 20) ^ 3 →
          ∀ s₀ : ℝ, ((q.val.1 : ℝ) ^ 19) ≤ s₀ → s₀ ≤ (b - a) * (q.val.1 ^ 19) →
          ∀ (w : ℤ) (π : (latticeGraph 1).Walk (cutSite ((q.val.1 ^ 19)) a y)
              (cutSite ((q.val.1 ^ 19)) b w)), IsLayeredWalk ((q.val.1 ^ 19)) a b π →
            (∀ (w' : ℤ) (π' : (latticeGraph 1).Walk (cutSite ((q.val.1 ^ 19)) a y)
                (cutSite ((q.val.1 ^ 19)) b w')), IsLayeredWalk ((q.val.1 ^ 19)) a b π' →
              reducedCost μ q.val.2 (deriv (slopeCost μ) q.val.2) ω π ≤
                reducedCost μ q.val.2 (deriv (slopeCost μ) q.val.2) ω π' +
                  Real.log ((q.val.1 : ℝ) ^ 20) ^ A₀ * scaleR μ s₀ q.val.2) →
            (∀ i j : ℕ, i ≤ j → j ≤ π.length →
              (π.getVert i).1 ∈ Set.range (fun c : ℤ => c * ((q.val.1 : ℤ) ^ 19)) →
              (π.getVert j).1 ∈ Set.range (fun c : ℤ => c * ((q.val.1 : ℤ) ^ 19)) →
              s₀ ≤ ((π.getVert j).1 - (π.getVert i).1 : ℤ) →
                |lineOffset q.val.2 0 (π.getVert j - π.getVert i)| ≤
                    Cp * Real.log ((q.val.1 : ℝ) ^ 20) ^ Bp *
                      scaleW μ (((π.getVert j).1 - (π.getVert i).1 : ℤ) : ℝ) q.val.2 ∧
                |segmentReduced μ q.val.2 ω π i j| ≤
                    Cp * Real.log ((q.val.1 : ℝ) ^ 20) ^ Bp *
                      scaleR μ (((π.getVert j).1 - (π.getVert i).1 : ℤ) : ℝ) q.val.2) ∧
            (s₀ = (q.val.1 ^ 19) → ∀ c : ℤ, a ≤ c → c < b → ∀ x ∈ π.support,
              c * ((q.val.1 : ℤ) ^ 19) ≤ x.1 → x.1 ≤ (c + 1) * ((q.val.1 : ℤ) ^ 19) →
              |lineOffset q.val.2 0 (x - cutSite ((q.val.1 ^ 19)) c (walkCutHeight
                  ((q.val.1 ^ 19)) c π))|
              ≤
                Cp * Real.log ((q.val.1 : ℝ) ^ 20) ^ Bp * scaleW μ ((q.val.1 ^ 19)) q.val.2) ∧
            (∀ x ∈ π.support,
              |lineOffset q.val.2 ((y : ℝ) - q.val.2 * (a * (q.val.1 ^ 19))) x| ≤
                Cp * Real.log ((q.val.1 : ℝ) ^ 20) ^ Bp *
                  scaleW μ ((b - a) * (q.val.1 ^ 19)) q.val.2)})
    (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) (A₀ : ℝ) (hA₀ : 0 < A₀) (ζ : ℝ)
    (hζ : 0 < ζ) (hζ' : ζ < 1 / 100) :
    ∃ Cp Bp : ℝ, 0 < Cp ∧ 0 < Bp ∧
      ∀ D A C₀ : ℝ, 0 < D → 0 ≤ A → 0 < C₀ → ∃ C : ℝ, 0 < C ∧
        ∀ k : ℕ, 2 ≤ k → ∀ t : ℝ, |t| ≤ 5 / 4 → ∀ {ι : Type} (S : Finset ι),
          (S.card : ℝ) ≤ C₀ * ((k : ℝ) ^ 20) ^ A →
          ∀ field : ι → RSample → Config 1,
          (∀ j ∈ S, MeasurePreserving (field j) (sampleLaw F) P) →
          ∃ G : Set RSample, MeasurableSet G ∧
            sampleLaw F Gᶜ ≤ ENNReal.ofReal (C * ((k : ℝ) ^ 20) ^ (-D)) ∧
            ∀ ω ∈ G, ∀ j ∈ S, ∀ (a b : ℤ), 0 ≤ a → a < b → b ≤ 2 * (respLayers ζ k : ℤ) →
            ∀ y : ℤ, |(y : ℝ)| ≤ ((k : ℝ) ^ 20) ^ 3 →
            ∀ (w : ℤ) (π : (latticeGraph 1).Walk (cutSite (k ^ 19) a y) (cutSite (k ^ 19) b w)),
              IsLayeredWalk (k ^ 19) a b π →
              (∀ (w' : ℤ) (π' : (latticeGraph 1).Walk (cutSite (k ^ 19) a y) (cutSite (k ^ 19) b
              w')),
                IsLayeredWalk (k ^ 19) a b π' →
                reducedCost μ t (deriv (slopeCost μ) t) (field j ω) π ≤
                  reducedCost μ t (deriv (slopeCost μ) t) (field j ω) π' +
                    Real.log ((k : ℝ) ^ 20) ^ A₀ * scaleR μ ((k : ℝ) ^ 19) t) →
              (∀ c : ℤ, a ≤ c → c < b → ∀ x ∈ π.support,
                c * ((k : ℤ) ^ 19) ≤ x.1 → x.1 ≤ (c + 1) * ((k : ℤ) ^ 19) →
                |lineOffset t 0 (x - cutSite (k ^ 19) c (walkCutHeight (k ^ 19) c π))| ≤
                  Cp * Real.log ((k : ℝ) ^ 20) ^ Bp * scaleW μ ((k : ℝ) ^ 19) t) ∧
              (∀ x ∈ π.support,
                |lineOffset t ((y : ℝ) - t * (a * (k ^ 19))) x| ≤
                  Cp * Real.log ((k : ℝ) ^ 20) ^ Bp * scaleW μ ((b - a) * (k ^ 19)) t) := by
  obtain ⟨Cp, Bp, hCp, hBp, hwhole⟩ := h_whole_holdsWOP F hU P hP μ hμ A₀ hA₀ ζ hζ hζ'
  refine ⟨Cp, Bp, hCp, hBp, ?_⟩
  intro D A C₀ hD hA hC₀
  obtain ⟨C, hC, hG⟩ := repair_measurableWitness_of_holdsWOP hwhole (D + A) (by linarith)
  refine ⟨C₀ * C, by positivity, ?_⟩
  intro k hk t ht ι S hcard field hfield
  obtain ⟨H, hH, htail, hsub⟩ := hG ⟨(k, t), hk, ht⟩
  have hn : (0 : ℝ) < (k : ℝ) ^ 20 :=
    pow_pos (by exact_mod_cast (show 0 < k by omega)) _
  have hprob (j : ι) (hj : j ∈ S) :
      sampleLaw F ((field j) ⁻¹' H)ᶜ ≤ ENNReal.ofReal (C * ((k : ℝ) ^ 20) ^ (-(D + A))) := by
    rw [← preimage_compl, (hfield j hj).measure_preimage hH.compl.nullMeasurableSet]
    simpa only [Nat.cast_pow] using htail
  obtain ⟨G, hG', htailG, hall⟩ := repair_measurableWitness_biInter_finset hn hC.le hcard hprob
  refine ⟨G, hG', htailG, fun ω hω j hj a b ha hab hb y hy w π hπ hnear => ?_⟩
  have hb' : (b * (k ^ 19) : ℝ) ≤ 2 * respLayers ζ k * (k ^ 19) := by
    have hh : (b : ℝ) ≤ 2 * respLayers ζ k := by exact_mod_cast hb
    exact mul_le_mul_of_nonneg_right hh (by positivity)
  have hlen : (1 : ℝ) ≤ (b : ℝ) - a := by
    exact_mod_cast (show (1 : ℤ) ≤ b - a by omega)
  have hs : (k : ℝ) ^ 19 ≤ (b - a) * (k ^ 19) := le_mul_of_one_le_left (by positivity) hlen
  have h := hsub (hall ω hω j hj) a b ha hab hb' y hy ((k : ℝ) ^ 19) le_rfl hs w π hπ hnear
  exact ⟨h.2.1 rfl, h.2.2⟩

end FPPCurvature
