/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Identity.Defs.Options
import LeanPool.FPPFluctuations.Curvature.Marks.Repair.ContinuationCore
import LeanPool.FPPFluctuations.Curvature.Identity.Tel.Continuation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A deterministic two-sided continuation comparison, including the terminal cut. -/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace FPPCurvature

open CurvatureVariance FPPLattice SimpleGraph

private theorem repair_continuation_crossing_width {t tq L : ℝ} {y u v : ℤ} {B W : ℝ}
    (hL : 0 ≤ L) (hv : |(v : ℝ) - y - tq * L| ≤ B) (hu : |(u : ℝ) - y| ≤ W) :
    |(v : ℝ) - u - t * L| ≤ B + |tq - t| * L + W := by
  have heq : (v : ℝ) - u - t * L =
      ((v : ℝ) - y - tq * L) + ((tq - t) * L) - ((u : ℝ) - y) := by ring
  rw [heq]
  have h₁ := abs_sub_le (((v : ℝ) - y - tq * L) + ((tq - t) * L)) 0 ((u : ℝ) - y)
  simp only [sub_zero, zero_sub, abs_neg] at h₁
  have h₂ := abs_add_le ((v : ℝ) - y - tq * L) ((tq - t) * L)
  rw [abs_mul (tq - t) L, abs_of_nonneg hL] at h₂
  exact h₁.trans (add_le_add (h₂.trans (add_le_add_left hv _)) hu)

/-- The layer estimate and the two crossing tests suffice to compare both values. -/
theorem repair_continuation_pointwise
    {μ : PtNorm 1} {t tq : ℝ} {L c d : ℕ} {pr : LayerProblem} {ω : Config 1}
    {y : ℤ} {Q B M W R T : ℝ} (hL : 1 ≤ L) (hc : c ≤ pr.m)
    (hq : pr.q = deriv (slopeCost μ) tq) (hQ : 0 < Q)
    (hT : 2 * M + 2 * Q ≤ T)
    (hδ : |pr.q - deriv (slopeCost μ) t| * d ≤ T)
    (hB : B + |tq - t| * L + W ≤ R) (hW : (d : ℝ) ≤ W)
    (hfin : ∀ u : ℤ, continuation μ t L pr ω c u ≠ ⊥ ∧ continuation μ t L pr ω c u ≠ ⊤)
    (hrep : ∀ u : ℤ, continuation μ t L pr ω c u =
      ⨅ (v : ℤ) (p : (latticeGraph 1).Walk (cutSite L c u) (cutSite L pr.m v))
          (_ : IsLayeredWalk L c pr.m p),
        ((kernelCost μ t ω p : ℝ) : EReal) +
          ((-((pr.q - deriv (slopeCost μ) t) * v) : ℝ) : EReal))
    (hvisit : c < pr.m → ∀ u : ℤ, u = y ∨ u = y + d →
      ∀ (v : ℤ) (p : (latticeGraph 1).Walk (cutSite L c u) (cutSite L pr.m v)),
      IsLayeredWalk L c pr.m p →
      (∀ (v' : ℤ) (p' : (latticeGraph 1).Walk (cutSite L c u) (cutSite L pr.m v')),
        IsLayeredWalk L c pr.m p' →
        reducedCost μ tq (deriv (slopeCost μ) tq) ω p ≤
          reducedCost μ tq (deriv (slopeCost μ) tq) ω p' + Q) →
      ∀ z ∈ p.support, (c : ℤ) * L ≤ z.1 → z.1 ≤ ((c : ℤ) + 1) * L →
        |lineOffset tq 0 (z - cutSite L c (walkCutHeight L c p))| ≤ B)
    (hcost : c < pr.m → ∀ u : ℤ, u = y ∨ u = y + d → ∀ v : ℤ, |(v : ℝ) - u - t * L| ≤ R →
      ((-M : ℝ) : EReal) ≤ layerKernel μ t L c ω u v ∧
        layerKernel μ t L c ω u v ≤ (M : EReal)) :
    ∃ a b : ℝ, continuation μ t L pr ω c y = (a : EReal) ∧
      continuation μ t L pr ω c (y + d) = (b : EReal) ∧ |a - b| ≤ T := by
  let y' := y + (d : ℤ)
  let a := (continuation μ t L pr ω c y).toReal
  let b := (continuation μ t L pr ω c y').toReal
  have ha : continuation μ t L pr ω c y = (a : EReal) :=
    (EReal.coe_toReal (hfin y).2 (hfin y).1).symm
  have hb : continuation μ t L pr ω c y' = (b : EReal) :=
    (EReal.coe_toReal (hfin y').2 (hfin y').1).symm
  refine ⟨a, b, ha, hb, ?_⟩
  rcases hc.eq_or_lt with he | hc'
  · rw [he, tel_continuation_terminal, EReal.coe_eq_coe_iff] at ha hb
    have hab : a - b = (pr.q - deriv (slopeCost μ) t) * (d : ℝ) := by
      rw [← ha, ← hb]
      simp only [y', Int.cast_add, Int.cast_natCast]
      ring
    simpa only [hab, abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) d)] using hδ
  have hzero : (0 : ℝ) ≤ W := (Nat.cast_nonneg d).trans hW
  have hdiff : |(y' : ℝ) - y| ≤ W := by
    simpa only [y', Int.cast_add, Int.cast_natCast, add_sub_cancel_left,
      abs_of_nonneg (Nat.cast_nonneg (α := ℝ) d)] using hW
  have hdir (u u' : ℤ) (Y Y' : ℝ) (hu : u = y ∨ u = y') (hu' : u' = y ∨ u' = y')
      (hshift : |(u' : ℝ) - u| ≤ W)
      (hY : continuation μ t L pr ω c u = (Y : EReal))
      (hY' : continuation μ t L pr ω c u' = (Y' : EReal)) :
      Y' ≤ Y + 2 * M + 2 * Q := by
    apply repair_continuation_one_direction hL hc' hq hQ hY hY' hrep (hvisit hc' u hu)
    intro v hv
    have h₁ := (repair_continuation_crossing_width (Nat.cast_nonneg L) hv
      (u := u) (by simpa only [sub_self, abs_zero] using hzero)).trans hB
    have h₂ := (repair_continuation_crossing_width (Nat.cast_nonneg L) hv hshift).trans hB
    exact ⟨(hcost hc' u hu v h₁).1, (hcost hc' u' hu' v h₂).2⟩
  have hb₁ := hdir y y' a b (Or.inl rfl) (Or.inr rfl) hdiff ha hb
  have ha₁ := hdir y' y b a (Or.inr rfl) (Or.inl rfl) (by rwa [abs_sub_comm]) hb ha
  exact abs_le.mpr ⟨by linarith only [hb₁, hT], by linarith only [ha₁, hT]⟩

end FPPCurvature
