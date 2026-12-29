/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Identity.Defs.Options
public import LeanPool.FPPFluctuations.Curvature.Identity.Defs.Tests
public import LeanPool.FPPFluctuations.Curvature.Found.Defs.Predicates
public import LeanPool.FPPFluctuations.Curvature.Marks.Repair.Translate
import LeanPool.FPPFluctuations.Curvature.Marks.Repair.MotionEvent
import LeanPool.FPPFluctuations.Curvature.Marks.Repair.CrossingEvent
import LeanPool.FPPFluctuations.Curvature.Marks.Repair.OptionFamily
import LeanPool.FPPFluctuations.Curvature.Marks.Repair.Sizes
import LeanPool.FPPFluctuations.Curvature.Marks.Repair.Wop
import Mathlib.Tactic.Linarith

/-! Intersect the motion and crossing events for a common family of options. -/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace FPPCurvature

open CurvatureVariance FPPLattice SimpleGraph

/-- On one event, the admissible fields satisfy both estimates needed to replace a crossing. -/
theorem repair_option_events_of_inputs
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
                  ((q.val.1 ^ 19)) c
                π))| ≤
                Cp * Real.log ((q.val.1 : ℝ) ^ 20) ^ Bp * scaleW μ ((q.val.1 ^ 19)) q.val.2) ∧
            (∀ x ∈ π.support,
              |lineOffset q.val.2 ((y : ℝ) - q.val.2 * (a * (q.val.1 ^ 19))) x| ≤
                Cp * Real.log ((q.val.1 : ℝ) ^ 20) ^ Bp *
                  scaleW μ ((b - a) * (q.val.1 ^ 19)) q.val.2)})
    (h_continuation_eq_iInf_layeredWalk : ∀ (μ : PtNorm 1) (t : ℝ) (L : ℕ) (pr : LayerProblem)
    (ω : Config 1) (c : ℕ) (_hc : c ≤ pr.m) (w : ℤ),
    continuation μ t L pr ω c w =
      ⨅ (y₁ : ℤ) (π : (latticeGraph 1).Walk (cutSite L c w) (cutSite L pr.m y₁))
        (_ : IsLayeredWalk L c pr.m π),
        ((kernelCost μ t ω π : ℝ) : EReal) + ((-((pr.q - deriv (slopeCost μ) t) * y₁) : ℝ) : EReal))
    (h_respTilt_slope_scales_of_useful : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (_hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (_hP : IsIIDWeights P F) (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 1 →
      ∀ x : ℝ, |x| ≤ 1 → ∃ tq : ℝ,
        deriv (slopeCost μ) tq = respTilt μ k t x ∧
        (∀ t' : ℝ, deriv (slopeCost μ) t' = respTilt μ k t x → t' = tq) ∧
        |tq - t| ≤ C * scaleU μ ((k : ℝ) ^ 20) t ∧ |tq| ≤ 5 / 4 ∧
        (∀ s : ℝ, 1 ≤ s → s ≤ (k : ℝ) ^ 20 →
          c * scaleR μ s t ≤ scaleR μ s tq ∧ scaleR μ s tq ≤ C * scaleR μ s t) ∧
        (∀ s : ℝ, (k : ℝ) ^ 20 ≤ s →
          scaleR μ s tq ≤ C * Real.sqrt (s / (k : ℝ) ^ 20) * scaleR μ ((k : ℝ) ^ 20) t))
    (h_scaleU_le_rpow_of_useful : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (_hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (_hP : IsIIDWeights P F) (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
    ∃ γ C : ℝ, 0 < γ ∧ 0 < C ∧ ∀ t : ℝ, |t| ≤ 5 / 4 →
      scaleR μ 1 t ≤ C ∧ ∀ s : ℝ, 1 ≤ s → scaleU μ s t ≤ C * s ^ (-γ))
    (h_scaleR_growth : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (_hF : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
    (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (K : ℝ) (_hK : 1 ≤ K),
    ∃ c : ℝ, 0 < c ∧ ∀ t : ℝ, |t| ≤ K → ∀ r s : ℝ, 1 ≤ r → r ≤ s →
      c * (s / r) ^ (1 / 10 : ℝ) * scaleR μ r t ≤ scaleR μ s t ∧
      scaleR μ s t ≤ Real.sqrt (s / r) * scaleR μ r t ∧
      c * s ^ (1 / 4 : ℝ) ≤ scaleR μ s t)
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
    (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) (h₀ : ℝ) (hh₀ : 0 < h₀)
    (hh₀' : h₀ < 1 / 10000) (U : ℝ) (hU₀ : 0 ≤ U) :
    ∃ B K : ℝ, 0 < B ∧ 1 < K ∧ ∀ D : ℝ, 0 < D → ∃ C : ℝ, 0 < C ∧ ∃ k₀ : ℕ,
      ∀ k ≥ k₀, ∀ t : ℝ, |t| ≤ 1 → ∀ x : ℝ, |x| ≤ 1 → ∀ pr : LayerProblem,
      pr.q = respTilt μ k t x →
      respLayers (h₀ / 100) k ≤ pr.m → pr.m < 2 * respLayers (h₀ / 100) k →
      (∀ J, ∀ y ∈ pr.grp J, |(y : ℝ)| ≤ ((k : ℝ) ^ 20) ^ (h₀ / 20000) * scaleW μ ((k : ℝ) ^ 20) t) →
      ∃ G : Set RSample, MeasurableSet G ∧
        sampleLaw F Gᶜ ≤ ENNReal.ofReal (C * ((k : ℝ) ^ 20) ^ (-D)) ∧
        (respShift μ k t : ℝ) ≤ ((k : ℝ) ^ 20) ^ 2 ∧ ∀ ω ∈ G,
        (∀ i : ℕ, i < pr.m → ∀ (J : Cls) (κ : OptionKind), κ.IsExtAdmissible (k ^ 20) →
        ∀ W : OptionWalk (k ^ 19) (respShift μ k t) pr.m i κ, ∀ v m : ℝ,
          optionValue μ t (k ^ 19) (respShift μ k t) pr J (primaryField ω) (auxField ω) W =
            (v : EReal) →
          levelMin μ t (k ^ 19) pr J (repairOptionField (k ^ 19) t (respShift μ k t) i κ
            (primaryField ω) (auxField ω)) = (m : EReal) →
          v ≤ m + (pr.q - deriv (slopeCost μ) t) *
            (boolShift (respShift μ k t) κ.dispCut + boolShift (respShift μ k t) κ.dispNext : ℤ) +
              Real.log ((k : ℝ) ^ 20) ^ U * scaleR μ ((k : ℝ) ^ 19) t →
          (∀ z ∈ W.pre.support, |(z.2 0 : ℝ)| ≤ ((k : ℝ) ^ 20) ^ 2) ∧
          (∀ z ∈ W.mid.support, |(z.2 0 : ℝ)| ≤ ((k : ℝ) ^ 20) ^ 2) ∧
          (∀ z ∈ W.post.support, |(z.2 0 : ℝ)| ≤ ((k : ℝ) ^ 20) ^ 2) ∧
          (∀ z ∈ W.mid.support,
            |lineOffset t 0 (z - cutSite (k ^ 19) i (W.y₁ - boolShift (respShift μ k t)
              κ.dispCut))| +
                (respShift μ k t : ℝ) ≤ Real.log ((k : ℝ) ^ 20) ^ B * scaleW μ ((k : ℝ) ^ 19) t)) ∧
        ∀ i : ℕ, i < pr.m → ∀ κ : OptionKind, κ.IsExtAdmissible (k ^ 20) →
          ∀ y w : ℤ, |(y : ℝ)| ≤ 3 * ((k : ℝ) ^ 20) ^ 2 →
          |(w : ℝ) - y - t * (k : ℝ) ^ 19| ≤
              Real.log ((k : ℝ) ^ 20) ^ B * scaleW μ ((k : ℝ) ^ 19) t →
          ((-(Real.log ((k : ℝ) ^ 20) ^ K * scaleR μ ((k : ℝ) ^ 19) t) : ℝ) : EReal) ≤
            layerKernel μ t (k ^ 19) i (κ.field (k ^ 19) t (respShift μ k t) i
              (primaryField ω) (auxField ω)) y w ∧
          layerKernel μ t (k ^ 19) i (κ.field (k ^ 19) t (respShift μ k t) i
              (primaryField ω) (auxField ω)) y w ≤
            ((Real.log ((k : ℝ) ^ 20) ^ K * scaleR μ ((k : ℝ) ^ 19) t : ℝ) : EReal) := by
  obtain ⟨B, hB, hmotion⟩ := repair_motion_event_of_inputs h_whole_holdsWOP
    h_continuation_eq_iInf_layeredWalk h_respTilt_slope_scales_of_useful h_scaleU_le_rpow_of_useful
    h_scaleR_growth F hU P hP μ hμ h₀ hh₀ hh₀' U hU₀
  obtain ⟨K, hK, hcross⟩ := repair_crossing_event_of_inputs h_intervalZ_tail_and_freq
    h_intervalTests_of_intervalZ_le h_kernelPrice_eq_tangentLine
      h_profileE_profileK_bounds_of_useful
    h_scaleU_le_rpow_of_useful F hU P hP μ hμ B hB.le
  refine ⟨B, K, hB, hK, ?_⟩
  intro D hD
  obtain ⟨Cm, hCm, km, hg⟩ := hmotion D hD
  obtain ⟨Cx, hCx, kx, hx⟩ := hcross D 6 336 hD (by norm_num) (by norm_num)
  refine ⟨Cm + Cx, by positivity, max 1 (max km kx), ?_⟩
  intro k hk t ht x hxx pr hq hm hm' hheights
  let n : ℕ := k ^ 20
  let L : ℕ := k ^ 19
  let d := respShift μ k t
  have hk₁ : 1 ≤ k := by omega
  have hn : 1 ≤ n := one_le_pow₀ hk₁
  have hζ : h₀ / 100 ≤ 1 / 100 := by linarith
  have hmn : pr.m ≤ 2 * n := hm'.le.trans (Nat.mul_le_mul_left _ (repair_respLayers_le hk₁ hζ))
  let S := (repairOptionIndices n pr.m) ×ˢ repairHeights (3 * n ^ 2)
  have hc : (S.card : ℝ) ≤ 336 * ((k : ℝ) ^ 20) ^ (6 : ℝ) := by
    rw [show ((k : ℝ) ^ 20) ^ (6 : ℝ) = ((k : ℝ) ^ 20) ^ (6 : ℕ) by
      simpa only [Nat.cast_ofNat] using Real.rpow_natCast ((k : ℝ) ^ 20) 6]
    simpa only [n, Nat.cast_pow] using repair_card_optionCrossings hn hmn
  obtain ⟨Gm, hGm, hmTail, hd, hM⟩ := hg k (by omega) t ht x hxx pr hq hm hm' hheights
  obtain ⟨Gx, hGx, hxTail, hX⟩ := hx k (by omega) t ht S hc (fun j => j.1.1) (fun j => j.2)
    (fun j ω => j.1.2.field L t d j.1.1 (primaryField ω) (auxField ω))
    (fun j _ => repair_measurePreserving_kindField hP L t d j.1.1 j.1.2)
  have ⟨hG, htail⟩ := repair_measurableWitness_inter (by positivity) (by positivity) hGm hGx hmTail
    hxTail
  refine ⟨Gm ∩ Gx, hG, by simpa only [add_mul] using htail, hd, fun ω hω => ⟨hM ω hω.1, ?_⟩⟩
  intro i hi κ hκ y w hy hw
  have hy' : |(y : ℝ)| ≤ ((3 * n ^ 2 : ℕ) : ℝ) := by
    simpa only [n, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow] using hy
  have hmem : ((i, κ), y) ∈ S := Finset.mem_product.mpr
    ⟨repair_mem_optionIndices hi hκ, repair_mem_heights.mpr hy'⟩
  exact hX ω hω.2 ((i, κ), y) hmem w hw

end FPPCurvature
