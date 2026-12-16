/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Exchange.YDefs.Basic
import LeanPool.FPPFluctuations.Curvature.Exchange.Splice.Cost
import LeanPool.FPPFluctuations.Curvature.Exchange.Sep.Walks
import LeanPool.FPPFluctuations.Curvature.Identity.Equal.Ordinary
import Mathlib.Tactic.Linarith

/-! The consequences of the finite restoration comparison for slack, class and minimum cost. -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice

/-- Once an option is competitive enough for y:key, a small excess forces the incoming class and
bounds the restored slack. Even without the small-excess assumption, y:key bounds the value of
the option from below. -/
theorem splice_restore_class_slack {L : ℕ} (hL : 1 ≤ L) (μ : PtNorm 1) (t : ℝ)
    (pr : LayerProblem) (J l : Cls) (ω : Config 1) (R : FullWalk L pr.m)
    {V : EReal} {v m n Q ξ gain err : ℝ} (hQ : 0 ≤ Q) (hξ : 0 ≤ ξ)
    (hV : V = (v : EReal))
    (hN : levelMin μ t L pr l ω = (n : EReal))
    (hkey : fullValue μ t L pr l ω R + (m : EReal) +
        (((if l = J then 0 else ξ / 2) * Q - err : ℝ) : EReal) ≤
      levelMin μ t L pr l ω + V + (gain : EReal)) :
    m - gain - err ≤ v ∧
      (v - (m - gain) + err < ξ / 2 * Q →
        l = J ∧ fullValue μ t L pr l ω R ≤ levelMin μ t L pr l ω +
          ((v - (m - gain) + err : ℝ) : EReal)) := by
  have hnT : levelMin μ t L pr l ω ≠ ⊤ := hN ▸ EReal.coe_ne_top n
  have hnB : levelMin μ t L pr l ω ≠ ⊥ := hN ▸ EReal.coe_ne_bot n
  have hfinite : fullValue μ t L pr l ω R ≠ ⊤ := by
    intro ht
    rw [ht, EReal.top_add_coe, EReal.top_add_coe, hN, hV, ← EReal.coe_add, ← EReal.coe_add] at hkey
    exact EReal.coe_ne_top _ (top_le_iff.mp hkey)
  have he : fullValue μ t L pr l ω R ≤ levelMin μ t L pr l ω +
      (((v + gain - m - (if l = J then 0 else ξ / 2) * Q + err) : ℝ) : EReal) := by
    have hc : R.y₀ ∈ pr.grp l := by
      by_contra ht
      apply hfinite
      simp only [fullValue, arrival, ite_eq_right ht, EReal.top_add_coe]
    rw [sep_fullValue_coe _ _ _ _ _ _ hc, hN, ← EReal.coe_add, EReal.coe_le_coe_iff]
    have hn := splice_restore_excess hV rfl (sep_fullValue_coe _ _ _ _ _ _ hc) hN hkey
    linarith only [hn]
  have hs := sep_start_mem_of_slack μ t pr l ω R _ hnT he
  obtain ⟨hnon, hslack⟩ := sep_real_slack hL μ t pr l ω R hs hnB hnT
  have hreal := splice_restore_excess hV rfl (sep_fullValue_coe _ _ _ _ _ _ hs) hN hkey
  have hn : (levelMin μ t L pr l ω).toReal = n := by rw [hN, EReal.toReal_coe]
  rw [← hn] at hreal
  have hpen : 0 ≤ (if l = J then 0 else ξ / 2) * Q := by split <;> positivity
  refine ⟨by linarith only [hreal, hnon, hpen], fun hsmall => ?_⟩
  obtain ⟨heq, hbound⟩ := splice_class_and_slack hnon hreal hsmall le_rfl
  exact ⟨heq, (hslack _).mpr hbound⟩

end FPPCurvature
