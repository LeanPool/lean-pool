/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Identity.Defs.Problem
import LeanPool.FPPFluctuations.Curvature.Identity.Options.Walks
import LeanPool.FPPFluctuations.Curvature.Found.Layers.Walks
import Mathlib.Tactic.Linarith

/-! The arrival recursion prices all layered prefixes (pl:3352–3353). -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice SimpleGraph

private noncomputable def prefixPrice (μ : PtNorm 1) (t : ℝ) (L : ℕ) (pr : LayerProblem) (J : Cls)
    (ω : Config 1) (c : ℕ) (y : ℤ) (p : (x : ℤ) × OptionsLayerWalk L 0 c x y) : EReal :=
  arrival μ t L pr J ω 0 p.1 + (kernelCost μ t ω p.2.val : EReal)

private theorem options_prefix_iInf_ne_bot (μ : PtNorm 1) (t : ℝ) (L : ℕ) (pr : LayerProblem)
    (J : Cls) (ω : Config 1) (c : ℕ) (y : ℤ) :
    (⨅ p, prefixPrice μ t L pr J ω c y p) ≠ ⊥ := by
  let f (z : ℤ) := pr.price J z + pr.q * (z : ℝ)
  obtain ⟨B, hB⟩ : BddBelow (f '' (↑(pr.grp J) : Set ℤ)) :=
    ((pr.grp J).finite_toSet.image f).bddBelow
  let p := deriv (slopeCost μ) t
  let C := B - dualSlopeCost μ p * ((c : ℝ) * L) - p * (y : ℝ)
  refine ne_bot_of_le_ne_bot (EReal.coe_ne_bot C) (le_iInf fun ⟨z, π⟩ => ?_)
  rw [prefixPrice, arrival, kernelCost, options_kernelPrice_cutSite]
  dsimp only
  split
  · rename_i hz
    rw [← EReal.coe_add, EReal.coe_le_coe_iff]
    have h := hB ⟨z, hz, rfl⟩
    have hc : 0 ≤ (walkCost ω π.val : ℝ) := NNReal.coe_nonneg _
    dsimp [f] at h
    dsimp [C, p]
    push_cast
    linarith only [h, hc]
  · rw [EReal.top_add_coe]
    exact le_top

private theorem options_arrival_eq_prefix_iInf (μ : PtNorm 1) (t : ℝ) (L : ℕ) (pr : LayerProblem)
    (J : Cls) (ω : Config 1) (c : ℕ) (y : ℤ) :
    arrival μ t L pr J ω c y = ⨅ p, prefixPrice μ t L pr J ω c y p := by
  induction c generalizing y with
  | zero =>
    refine le_antisymm ?_ ?_
    · refine le_iInf fun ⟨z, π⟩ => ?_
      obtain ⟨he, hπ⟩ := options_layerWalk_same_cut π.val π.property
      have hy : z = y := congrArg (fun u : Vertex 1 => u.2 0) he
      subst z
      simp only [prefixPrice, hπ, Walk.copy_rfl_rfl, options_kernelCost_nil, EReal.coe_zero,
        add_zero]
      exact le_rfl
    · have hπ := options_layerWalk_nil_range (L := L) 0 0 (cutSite L 0 y)
      have h := iInf_le (fun p => prefixPrice μ t L pr J ω 0 y p) ⟨y, ⟨.nil, hπ⟩⟩
      simpa only [prefixPrice, options_kernelCost_nil, EReal.coe_zero, add_zero] using h
  | succ c ih =>
    simp only [arrival]
    let f (z : ℤ) := prefixPrice μ t L pr J ω c z
    let g (z : ℤ) (q : OptionsLayerWalk L c (c + 1) z y) := (kernelCost μ t ω q.val : EReal)
    have hstep : ∀ z : ℤ, arrival μ t L pr J ω c z + layerKernel μ t L c ω z y =
        ⨅ a, ⨅ b, f z a + g z b := by
      intro z
      rw [ih, options_layerKernel_eq]
      change (⨅ a, f z a) + (⨅ b, g z b) = _
      apply options_add_iInf_of_ne_bot (f z) (g z)
      · exact options_prefix_iInf_ne_bot μ t L pr J ω c z
      · refine ne_bot_of_le_ne_bot
          (EReal.coe_ne_bot (-kernelPrice μ t (cutSite L (c + 1) y - cutSite L c z))) ?_
        refine le_iInf fun b => ?_
        dsimp only [g]
        rw [kernelCost, EReal.coe_le_coe_iff]
        linarith only [NNReal.coe_nonneg (walkCost ω b.val)]
    have hj : (0 : ℤ) ≤ c := Int.natCast_nonneg c
    have hk : (c : ℤ) ≤ c + 1 := le_add_of_nonneg_right zero_le_one
    rw [iInf_congr hstep]
    apply le_antisymm
    · refine le_iInf fun ⟨x, p⟩ => ?_
      obtain ⟨z, a, b, hab⟩ := options_layerWalk_split hj hk p
      refine (iInf_le _ z).trans ((iInf₂_le ⟨x, a⟩ b).trans_eq ?_)
      simp only [f, g, prefixPrice, hab, options_kernelCost_append, EReal.coe_add, add_assoc]
    · refine le_iInf fun z => le_iInf₂ fun ⟨x, a⟩ b => ?_
      let p : OptionsLayerWalk L 0 (c + 1) x y := ⟨a.val.append b.val,
          a.property.append hj hk b.property⟩
      have h := iInf_le (fun p => prefixPrice μ t L pr J ω (c + 1) y p) ⟨x, p⟩
      simpa only [f, g, p, prefixPrice, options_kernelCost_append, EReal.coe_add, add_assoc] using h

/-- (CG-OPTIONS) Arrivals are infima of priced layered prefixes (i:D, pl:3352). -/
theorem arrival_eq_iInf_layeredWalk (μ : PtNorm 1) (t : ℝ) (L : ℕ) (pr : LayerProblem) (J : Cls)
    (ω : Config 1) (c : ℕ) (y : ℤ) :
    arrival μ t L pr J ω c y =
      ⨅ (y₀ : ℤ) (π : (latticeGraph 1).Walk (cutSite L 0 y₀) (cutSite L c y))
        (_ : IsLayeredWalk L 0 c π),
        arrival μ t L pr J ω 0 y₀ + ((kernelCost μ t ω π : ℝ) : EReal) := by
  rw [options_arrival_eq_prefix_iInf μ t L pr J ω c y, iInf_sigma]
  exact iInf_congr fun z => options_walk_iInf
    (fun p => arrival μ t L pr J ω 0 z + (kernelCost μ t ω p : EReal))

/-- The finite start group bounds arrival prices from below at each fixed endpoint. -/
theorem options_arrival_ne_bot (μ : PtNorm 1) (t : ℝ) (L : ℕ) (pr : LayerProblem) (J : Cls)
    (ω : Config 1) (c : ℕ) (y : ℤ) : arrival μ t L pr J ω c y ≠ ⊥ := by
  rw [options_arrival_eq_prefix_iInf μ t L pr J ω c y]
  exact options_prefix_iInf_ne_bot μ t L pr J ω c y

end FPPCurvature
