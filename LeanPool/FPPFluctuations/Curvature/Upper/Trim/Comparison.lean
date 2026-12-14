/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Upper.Frame.Defs
import LeanPool.FPPFluctuations.Curvature.Upper.Trim.Walk
import LeanPool.FPPFluctuations.Lattice.CorChart.Coordinates
import LeanPool.FPPFluctuations.Lattice.CorChart.PassageTime
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Lattice
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Walks
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Deterministic comparison of a free walk with the retained strip crossing (pl:1081–1086). -/

public section

namespace FPPCurvature

open CurvatureVariance CurvatureVariance.Infra.FPP FPPLattice Set
open scoped NNReal ENNReal

private theorem upper_trim_offer_le (φ : ℝ → ℝ)
    (Q w p d z M : ℝ) (hφ : ∀ s, DifferentiableAt ℝ φ s)
    (hderiv : ∀ s, |p + Q / w * deriv φ s| ≤ M) (x y : ℝ) :
    p * y + Q * φ ((y - d) / w - z) - (p * x + Q * φ ((x - d) / w - z)) ≤
      M * |y - x| := by
  let g (s : ℝ) := (s - d) / w - z
  let f (s : ℝ) := p * s + Q * φ (g s)
  have hg (s : ℝ) : HasDerivAt g (1 / w) s :=
    (((hasDerivAt_id' s).sub_const d).div_const w).sub_const z
  have hf (s : ℝ) : HasDerivAt f (p + Q / w * deriv φ (g s)) s := by
    have h := ((hasDerivAt_id' s).const_mul p).add
      (((hφ (g s)).hasDerivAt.comp s (hg s)).const_mul Q)
    convert h using 1
    · rfl
    · ring
  have hnorm (s : ℝ) (_ : s ∈ (univ : Set ℝ)) : ‖deriv f s‖ ≤ M := by
    rw [Real.norm_eq_abs, (hf s).deriv]
    exact hderiv (g s)
  exact (le_abs_self (f y - f x)).trans (by
    simpa only [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_deriv_le
      (fun s _ => (hf s).differentiableAt) hnorm convex_univ (mem_univ x) (mem_univ y))

private theorem upper_trim_form_endpoints (μ : PtNorm 1) (σ : ℤ) (t p : ℝ) (N i k : ℤ) :
    upperForm μ t p (point (corVtx σ N k - corVtx σ 0 i)) =
      (slopeCost μ t - t * p) * N +
        upperForm μ t p (point (corVtx σ 0 1)) * (k : ℝ) -
        upperForm μ t p (point (corVtx σ 0 1)) * (i : ℝ) := by
  change (slopeCost μ t - t * p) * ((N - σ * k - (0 - σ * i) : ℤ) : ℝ) +
    p * ((k - i : ℤ) : ℝ) = _ +
      ((slopeCost μ t - t * p) * ((0 - σ * 1 : ℤ) : ℝ) + p * ((1 : ℤ) : ℝ)) * (k : ℝ) -
      ((slopeCost μ t - t * p) * ((0 - σ * 1 : ℤ) : ℝ) + p * ((1 : ℤ) : ℝ)) * (i : ℝ)
  push_cast
  ring

private theorem upper_trim_offer_pair_le (μ : PtNorm 1) (σ : ℤ) (t p Q w : ℝ) (hQ : 0 < Q)
    (N : ℕ) (φ ψ : ℝ → ℝ) (ω : Config 1) (a b M E : ℝ) {i k i' k' : ℤ}
    (γ : (latticeGraph 1).Walk (corVtx σ 0 i) (corVtx σ N k))
    (l : (latticeGraph 1).Walk (corVtx σ 0 i) (corVtx σ 0 i'))
    (m : (latticeGraph 1).Walk (corVtx σ 0 i') (corVtx σ N k'))
    (r : (latticeGraph 1).Walk (corVtx σ N k') (corVtx σ N k))
    (hm : corWalkIn (corStripEdges σ 0 N) m)
    (hcost : walkCost ω γ = walkCost ω l + walkCost ω m + walkCost ω r)
    (hφ : ∀ s, DifferentiableAt ℝ φ s) (hψ : ∀ s, DifferentiableAt ℝ ψ s)
    (hφ' : ∀ s, |upperForm μ t p (point (corVtx σ 0 1)) +
      Q / (w / (1 + σ * t)) * deriv φ s| ≤ M)
    (hψ' : ∀ s, |-upperForm μ t p (point (corVtx σ 0 1)) +
      Q / (w / (1 + σ * t)) * deriv ψ s| ≤ M)
    (hlower : M * |(i' : ℝ) - i| - E ≤ (walkCost ω l : ℝ))
    (hrlower : M * |(k' : ℝ) - k| - E ≤ (walkCost ω r : ℝ)) :
    upperPenalized μ σ t p Q w 0 N φ ψ ω a b ≤
      ((((walkCost ω γ : ℝ) - upperForm μ t p (point (corVtx σ N k - corVtx σ 0 i))) / Q +
        φ ((i : ℝ) / (w / (1 + σ * t)) - a) +
        ψ (((k : ℝ) - t * N / (1 + σ * t)) / (w / (1 + σ * t)) - b) + 2 * E / Q : ℝ) :
        EReal) := by
  let T := corTime σ 0 N ω (corVtx σ 0 i') (corVtx σ N k')
  have hT : T ≤ (walkCost ω m : ℝ≥0∞) := corTimeIn_le_walkCost ω hm
  have hTreal : T.toReal ≤ (walkCost ω m : ℝ) := ENNReal.toReal_mono ENNReal.coe_ne_top hT
  have hTc : (T.toReal : EReal) = (T : EReal) := by
    rw [← EReal.toReal_coe_ennreal]
    exact EReal.coe_toReal
      (EReal.coe_ennreal_eq_top_iff.not.mpr (ne_top_of_le_ne_top ENNReal.coe_ne_top hT))
      (EReal.coe_ennreal_ne_bot _)
  let v := upperForm μ t p (point (corVtx σ 0 1))
  let w' := w / (1 + σ * t)
  let d := t * N / (1 + σ * t)
  have hl : v * (i' : ℝ) + Q * φ ((i' : ℝ) / w' - a) -
      (v * (i : ℝ) + Q * φ ((i : ℝ) / w' - a)) ≤ (walkCost ω l : ℝ) + E := by
    simpa only [sub_zero] using
      (upper_trim_offer_le φ Q w' v 0 a M hφ hφ' i i').trans (sub_le_iff_le_add.mp hlower)
  have hr : -v * (k' : ℝ) + Q * ψ (((k' : ℝ) - d) / w' - b) -
      (-v * (k : ℝ) + Q * ψ (((k : ℝ) - d) / w' - b)) ≤ (walkCost ω r : ℝ) + E :=
    calc
      _ ≤ M * |(k' : ℝ) - k| := upper_trim_offer_le ψ Q w' (-v) d b M hψ hψ' k k'
      _ ≤ _ := sub_le_iff_le_add.mp hrlower
  have hγ : (walkCost ω γ : ℝ) = (walkCost ω l : ℝ) + (walkCost ω m : ℝ) +
      (walkCost ω r : ℝ) := by rw [hcost, NNReal.coe_add, NNReal.coe_add]
  refine (iInf₂_le i' k').trans ?_
  unfold upperStripKernel
  have hzero : corColumn σ (0 : Vertex 1) = 0 := by simp [corColumn]
  rw [hzero, zero_add, zero_add, zero_add, ← show (T : EReal) = _ from rfl, ← hTc,
    ← EReal.coe_sub, ← EReal.coe_mul, ← EReal.coe_add, EReal.coe_le_coe_iff, mul_one_div]
  apply le_of_mul_le_mul_left _ hQ
  simp only [mul_add, mul_div_cancel₀ _ hQ.ne', upper_trim_form_endpoints]
  rw [hγ]
  dsimp only [v, w', d] at hl hr
  linear_combination hl + hr + hTreal

/-- On the event with the same-face lower bounds, every boxed free walk pays for both
endpoint changes up to twice the same-face error. -/
theorem upper_trim_penalized_le (μ : PtNorm 1) (σ : ℤ) (hσ : |σ| ≤ 1) (t p Q w : ℝ)
    (hQ : 0 < Q) (N : ℕ) (hN : 0 < N) (φ ψ : ℝ → ℝ) (ω : Config 1)
    (a b M E R : ℝ) {i k : ℤ}
    (γ : (latticeGraph 1).Walk (corVtx σ 0 i) (corVtx σ N k))
    (hbox : ∀ q ∈ γ.support, |(q.2 0 : ℝ)| ≤ R)
    (hφ : ∀ s, DifferentiableAt ℝ φ s) (hψ : ∀ s, DifferentiableAt ℝ ψ s)
    (hφ' : ∀ s, |upperForm μ t p (point (corVtx σ 0 1)) +
      Q / (w / (1 + σ * t)) * deriv φ s| ≤ M)
    (hψ' : ∀ s, |-upperForm μ t p (point (corVtx σ 0 1)) +
      Q / (w / (1 + σ * t)) * deriv ψ s| ≤ M)
    (hface : ∀ (c u v : ℤ), (c = 0 ∨ c = (N : ℤ)) → |(u : ℝ)| ≤ R → |(v : ℝ)| ≤ R →
      M * |(v : ℝ) - u| - E ≤ (passageTime ω (corVtx σ c u) (corVtx σ c v) : ℝ)) :
    upperPenalized μ σ t p Q w 0 N φ ψ ω a b ≤
      ((((walkCost ω γ : ℝ) - upperForm μ t p (point (corVtx σ N k - corVtx σ 0 i))) / Q +
        φ ((i : ℝ) / (w / (1 + σ * t)) - a) +
        ψ (((k : ℝ) - t * N / (1 + σ * t)) / (w / (1 + σ * t)) - b) + 2 * E / Q : ℝ) :
        EReal) := by
  obtain ⟨x, y, l, m, r, hx, hy, hxmem, hymem, hm, hc⟩ :=
    upper_trim_walk_split hσ (by exact_mod_cast hN) (corColumn_corVtx σ 0 i)
      (corColumn_corVtx σ N k) γ ω
  have hxi := corVtx_corColumn σ x
  have hyk := corVtx_corColumn σ y
  rw [hx] at hxi
  rw [hy] at hyk
  have hi := hbox _ γ.start_mem_support
  have hk := hbox _ γ.end_mem_support
  rw [corVtx_height] at hi hk
  have hil := hface 0 i (x.2 0) (Or.inl rfl) hi (hbox x hxmem)
  have hkr := hface N (y.2 0) k (Or.inr rfl) (hbox y hymem) hk
  rw [abs_sub_comm (k : ℝ) (y.2 0)] at hkr
  generalize he₁ : x.2 0 = i' at hxi hil
  generalize he₂ : y.2 0 = k' at hyk hkr
  subst x
  subst y
  have hleft := hil.trans (NNReal.coe_le_coe.mpr (passageTime_le_walkCost ω l))
  have hright := hkr.trans (NNReal.coe_le_coe.mpr (passageTime_le_walkCost ω r))
  exact upper_trim_offer_pair_le μ σ t p Q w hQ N φ ψ ω a b M E γ l m r hm hc
    hφ hψ hφ' hψ' hleft hright

end FPPCurvature
