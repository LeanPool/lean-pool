/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Exchange.Sep.PricedCost
import LeanPool.FPPFluctuations.Curvature.Exchange.Sep.Continuation

/-! The value of the encounter adapter for a nonempty starting group. -/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace FPPCurvature

open CurvatureVariance FPPLattice SimpleGraph

private theorem sep_value_iInf_add_coe {ι : Sort*} (f : ι → EReal) (a : ℝ) :
    (⨅ i, f i) + (a : EReal) = ⨅ i, f i + (a : EReal) := by
  apply le_antisymm (le_iInf fun i => add_le_add_left (iInf_le f i) _) _
  apply (EReal.sub_le_iff_le_add (.inl (EReal.coe_ne_bot a)) (.inl (EReal.coe_ne_top a))).mp
  exact le_iInf fun i => EReal.sub_le_of_le_add (iInf_le (fun j => f j + (a : EReal)) i)

private theorem sep_value_coe_ennreal_iInf {ι : Sort*} (f : ι → ℝ≥0∞) :
    ((⨅ i, f i : ℝ≥0∞) : EReal) = ⨅ i, (f i : EReal) := by
  apply le_antisymm
  · exact le_iInf fun i => EReal.coe_ennreal_le_coe_ennreal_iff.mpr (iInf_le f i)
  · have h : (0 : EReal) ≤ ⨅ i, (f i : EReal) :=
      le_iInf fun i => EReal.coe_ennreal_nonneg _
    rw [← EReal.coe_toENNReal h]
    exact EReal.coe_ennreal_le_coe_ennreal_iff.mpr
      (le_iInf fun i => (EReal.toENNReal_coe (x := f i)) ▸
        EReal.toENNReal_le_toENNReal (iInf_le (fun j => (f j : EReal)) i))

theorem sep_continuation_eq_iInf {L : ℕ} (hL : 1 ≤ L) (μ : PtNorm 1) (t : ℝ)
    (pr : LayerProblem) (ω : Config 1) (a : ℤ) :
    continuation μ t L pr ω 0 a =
      ⨅ (b : ℤ) (p : (latticeGraph 1).Walk (cutSite L 0 a) (cutSite L pr.m b))
        (_ : IsLayeredWalk L 0 pr.m p),
        ((kernelCost μ t ω p - (pr.q - deriv (slopeCost μ) t) * b : ℝ) : EReal) := by
  rcases Nat.eq_zero_or_pos pr.m with hm | hm
  · obtain ⟨m, q, grp, price⟩ := pr
    dsimp at hm
    subst m
    simp only [continuation, Nat.sub_zero, contFromEnd, Nat.cast_zero]
    apply le_antisymm
    · refine le_iInf fun b => le_iInf₂ fun p hp => ?_
      have empty {u v : Vertex 1} (q : (latticeGraph 1).Walk u v)
          (hq : IsLayeredWalk L 0 0 q) : u = v ∧ walkCost ω q = 0 := by
        cases q with
        | nil => exact ⟨rfl, rfl⟩
        | cons h q =>
          obtain ⟨_, hlo, hhi⟩ := hq.1 ⟨_, h⟩ List.mem_cons_self
          exact (hhi.not_ge hlo).elim
      obtain ⟨hends, hcost⟩ := empty p hp
      have hb : a = b := congrArg (fun z : Vertex 1 => z.2 0) hends
      simp only [kernelCost, hcost, NNReal.coe_zero, ← hends, sub_self, kernelPrice,
        Prod.fst_zero, Prod.snd_zero, Pi.zero_apply, Int.cast_zero, mul_zero, add_zero, zero_sub,
          hb, le_refl]
    · refine (iInf_le_of_le a (iInf₂_le_of_le Walk.nil (by simp [IsLayeredWalk]) ?_))
      simp [kernelCost, kernelPrice, walkCost]
  · rw [sep_continuation_eq_of_lt hL μ t pr ω hm]
    simp only [Nat.cast_zero, Nat.sub_zero]
    rw [sep_value_iInf_add_coe]
    congr 1
    funext b
    simp_rw [layeredTime, sep_value_coe_ennreal_iInf, sep_value_iInf_add_coe]
    congr 1
    funext p
    congr 1
    funext hp
    rw [EReal.coe_nnreal_eq_coe_real, ← EReal.coe_add, ← EReal.coe_add]
    congr 1
    simp only [kernelCost, kernelPrice, cutSite, vtx, Prod.fst_sub, Prod.snd_sub, Pi.sub_apply,
      zero_mul, sub_zero, Int.cast_mul, Int.cast_natCast, Int.cast_sub]
    ring

private theorem sep_nestedValue_eq_levelMin {L : ℕ} (hL : 1 ≤ L)
    (μ : PtNorm 1) (t : ℝ) (pr : LayerProblem) (J : Cls) (hJ : (pr.grp J).Nonempty)
    (ω : Config 1) :
    (⨅ (a : ℤ) (b : ℤ) (p : (latticeGraph 1).Walk (cutSite L 0 a) (cutSite L pr.m b))
      (hp : IsLayeredWalk L 0 pr.m p), fullValue μ t L pr J ω ⟨a, b, p, hp⟩) =
      levelMin μ t L pr J ω := by
  classical
  let C := continuation μ t L pr ω 0
  let A := arrival μ t L pr J ω 0
  have he (a : ℤ) (ha : a ∈ pr.grp J) :
      (⨅ (b : ℤ) (p : (latticeGraph 1).Walk (cutSite L 0 a) (cutSite L pr.m b))
        (hp : IsLayeredWalk L 0 pr.m p), fullValue μ t L pr J ω ⟨a, b, p, hp⟩) =
        A a + C a := by
    change _ = A a + continuation μ t L pr ω 0 a
    rw [sep_continuation_eq_iInf hL]
    have hA : A a = ((pr.price J a + (pr.q - deriv (slopeCost μ) t) * a : ℝ) : EReal) := by
      simp only [A, arrival, ite_eq_left ha]
    rw [hA, add_comm]
    simp_rw [sep_value_iInf_add_coe]
    congr 1
    funext b
    congr 1
    funext p
    congr 1
    funext hp
    change A a + _ + _ = _
    rw [hA, add_assoc, add_comm ((pr.price J a + (pr.q - deriv (slopeCost μ) t) * a : ℝ) : EReal),
      ← EReal.coe_add, ← sub_eq_add_neg]
  by_cases hbot : ∃ a : ℤ, C a = ⊥
  · obtain ⟨a, ha⟩ := hbot
    obtain ⟨b, hb⟩ := hJ
    have hc : C b = ⊥ := sep_initialContinuation_eq_bot hL μ t pr ω ha b
    have hd : A b + C b = ⊥ := by rw [hc, EReal.add_bot]
    apply Eq.trans (b := ⊥)
    · apply le_antisymm _ bot_le
      exact (iInf_le _ b).trans (by rw [he b hb, hd])
    · symm
      exact le_antisymm ((iInf_le (fun a => A a + C a) b).trans hd.le) bot_le
  · unfold levelMin
    congr 1
    funext a
    by_cases ha : a ∈ pr.grp J
    · exact he a ha
    · have hA : A a = ⊤ := by simp only [A, arrival, ite_eq_right ha]
      have hc : C a ≠ ⊥ := fun hc => hbot ⟨a, hc⟩
      change _ = A a + C a
      rw [hA, EReal.top_add_of_ne_bot hc]
      simp only [fullValue, show arrival μ t L pr J ω 0 a = ⊤ from hA,
        EReal.top_add_coe, iInf_top]

/-- The nonempty-group encounter adapter has the same value as the class problem. -/
theorem layeredValue_eq_levelMin_of_inputs
    (h_kernelPrice_eq_tangentLine : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hU : UsefulLaw F)
      (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
      (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (t : ℝ) (_ht : |t| ≤ 5 / 4) (z : Vertex 1),
      kernelPrice μ t z = tangentLine μ t (deriv (slopeCost μ) t) z)
    (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) (t : ℝ) (ht : |t| ≤ 5 / 4) (L : ℕ) (hL : 1 ≤ L)
    (pr : LayerProblem) (J : Fin 2) (hJ : (pr.grp (problemCls J)).Nonempty) (ω : Config 1) :
    layeredValue μ t L 0 pr.m (problemInitPrice μ t pr J) (problemFinalPrice μ t pr J) ω =
      levelMin μ t L pr (problemCls J) ω := by
  rw [← sep_nestedValue_eq_levelMin hL μ t pr (problemCls J) hJ ω, layeredValue]
  congr 1
  funext a
  congr 1
  funext b
  congr 1
  funext p
  congr 1
  funext hp
  exact pricedCost_eq_fullValue_of_inputs h_kernelPrice_eq_tangentLine
    F hU P hP μ hμ t ht L pr J ω ⟨a, b, p, hp⟩


end FPPCurvature
