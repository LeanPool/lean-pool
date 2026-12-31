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

/-! The continuation recursion prices all layered suffixes (pl:3354–3355). -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice SimpleGraph

private theorem options_continuation_step (μ : PtNorm 1) (t : ℝ) (L : ℕ) (pr : LayerProblem)
    (ω : Config 1) {c : ℕ} (hc : c < pr.m) (y : ℤ) :
    continuation μ t L pr ω c y =
      ⨅ w : ℤ, layerKernel μ t L c ω y w + continuation μ t L pr ω (c + 1) w := by
  have hn : pr.m - c = (pr.m - (c + 1)) + 1 := by omega
  have hz : (pr.m : ℤ) - ((↑(pr.m - (c + 1)) : ℤ) + 1) = c := by omega
  unfold continuation
  conv_lhs => rw [hn, contFromEnd, hz]

/-- (CG-OPTIONS) A level minimum above `⊥` rules out `⊥` continuations at every cut and height. -/
theorem continuation_ne_bot_of_levelMin_ne_bot (μ : PtNorm 1) (t : ℝ) (L : ℕ) (pr : LayerProblem)
    (J : Cls) (ω : Config 1) (h : levelMin μ t L pr J ω ≠ ⊥) (c : ℕ) (w : ℤ) :
    continuation μ t L pr ω c w ≠ ⊥ := by
  intro hw
  let n := pr.m - c
  have hprop (k : ℕ) (v : ℤ) (hk : contFromEnd μ t L pr ω k v = ⊥) (z : ℤ) :
      contFromEnd μ t L pr ω (k + 1) z = ⊥ := by
    rw [contFromEnd]
    apply le_bot_iff.mp
    exact (iInf_le _ v).trans (by rw [hk, EReal.add_bot])
  have hiter : ∀ k : ℕ, ∃ v, contFromEnd μ t L pr ω (n + k) v = ⊥ := by
    intro k
    induction k with
    | zero => exact ⟨w, hw⟩
    | succ k ih =>
      obtain ⟨v, hv⟩ := ih
      exact ⟨0, hprop (n + k) v hv 0⟩
  obtain ⟨v, hv⟩ := hiter (pr.m - n)
  rw [Nat.add_sub_of_le (Nat.sub_le pr.m c : n ≤ pr.m)] at hv
  apply h
  simp only [levelMin, continuation, Nat.sub_zero]
  apply le_bot_iff.mp
  exact (iInf_le _ v).trans (by rw [hv, EReal.add_bot])

private noncomputable def suffixPrice (μ : PtNorm 1) (t : ℝ) (L : ℕ) (pr : LayerProblem)
    (ω : Config 1) (c : ℕ) (w : ℤ) (p : (y : ℤ) × OptionsLayerWalk L c pr.m w y) : EReal :=
  ((kernelCost μ t ω p.2.val - (pr.q - deriv (slopeCost μ) t) * p.1 : ℝ) : EReal)

private theorem options_suffix_iInf_ne_bot_small_width (μ : PtNorm 1) (t : ℝ) {L : ℕ}
    (hL : L < 2) (pr : LayerProblem) (ω : Config 1) {c : ℕ} (hc : 1 ≤ c) (w : ℤ) :
    (⨅ p, suffixPrice μ t L pr ω c w p) ≠ ⊥ := by
  let C := -kernelPrice μ t (cutSite L pr.m w - cutSite L c w) -
    (pr.q - deriv (slopeCost μ) t) * w
  refine ne_bot_of_le_ne_bot (EReal.coe_ne_bot C) (le_iInf fun ⟨y, p⟩ => ?_)
  have hy : w = y := options_layerWalk_height_eq hL (by omega) p.val p.property
  subst y
  rw [suffixPrice, EReal.coe_le_coe_iff, kernelCost]
  dsimp [C]
  linarith only [NNReal.coe_nonneg (walkCost ω p.val)]

private theorem options_continuation_eq_suffix_iInf (μ : PtNorm 1) (t : ℝ) (L : ℕ)
    (pr : LayerProblem) (ω : Config 1) (c : ℕ) (hc : c ≤ pr.m) (w : ℤ) :
    continuation μ t L pr ω c w = ⨅ p, suffixPrice μ t L pr ω c w p := by
  induction hc using Nat.decreasingInduction generalizing w with
  | self =>
    rw [continuation, Nat.sub_self, contFromEnd]
    refine le_antisymm ?_ ?_
    · refine le_iInf fun ⟨y, p⟩ => ?_
      obtain ⟨he, hp⟩ := options_layerWalk_same_cut p.val p.property
      have hy : w = y := congrArg (fun u : Vertex 1 => u.2 0) he
      subst y
      simp only [suffixPrice, hp, Walk.copy_rfl_rfl, options_kernelCost_nil, zero_sub]
      exact le_rfl
    · have hp := options_layerWalk_nil_range (L := L) pr.m pr.m (cutSite L pr.m w)
      have h := iInf_le (fun p => suffixPrice μ t L pr ω pr.m w p) ⟨w, ⟨.nil, hp⟩⟩
      simpa only [suffixPrice, options_kernelCost_nil, zero_sub] using h
  | of_succ c hc ih =>
    rw [options_continuation_step μ t L pr ω hc]
    let f (z : ℤ) (a : OptionsLayerWalk L c (c + 1) w z) := (kernelCost μ t ω a.val : EReal)
    let g (z : ℤ) := suffixPrice μ t L pr ω (c + 1) z
    have hstep : ∀ z : ℤ, layerKernel μ t L c ω w z + continuation μ t L pr ω (c + 1) z =
        ⨅ a, ⨅ b, f z a + g z b := by
      intro z
      rw [ih, options_layerKernel_eq]
      change (⨅ a, f z a) + (⨅ b, g z b) = _
      rw [options_iInf_add (f z) _]
      · refine iInf_congr fun a => ?_
        calc
          f z a + (⨅ b, g z b) = (⨅ b, g z b) + f z a := add_comm _ _
          _ = ⨅ b, g z b + f z a := options_iInf_add_coe (g z) (kernelCost μ t ω a.val)
          _ = _ := iInf_congr fun _ => add_comm _ _
      · intro hb
        by_cases hL : 2 ≤ L
        · exact options_layerWalk_nonempty hL c w z
        · exact (options_suffix_iInf_ne_bot_small_width μ t (by omega) pr ω (by omega) z hb).elim
      · intro _
        refine ne_bot_of_le_ne_bot
          (EReal.coe_ne_bot (-kernelPrice μ t (cutSite L (c + 1) z - cutSite L c w))) ?_
        refine le_iInf fun a => ?_
        dsimp only [f]
        rw [kernelCost, EReal.coe_le_coe_iff]
        linarith only [NNReal.coe_nonneg (walkCost ω a.val)]
    rw [iInf_congr hstep]
    have hj : (c : ℤ) ≤ c + 1 := le_add_of_nonneg_right zero_le_one
    have hk : (c : ℤ) + 1 ≤ pr.m := by omega
    apply le_antisymm
    · refine le_iInf fun ⟨y, p⟩ => ?_
      obtain ⟨z, a, b, hab⟩ := options_layerWalk_split hj hk p
      refine (iInf_le _ z).trans ((iInf₂_le a ⟨y, b⟩).trans_eq ?_)
      simp only [f, g, suffixPrice, hab, options_kernelCost_append, ← EReal.coe_add, add_sub_assoc]
    · refine le_iInf fun z => le_iInf₂ fun a ⟨y, b⟩ => ?_
      let p : OptionsLayerWalk L c pr.m w y := ⟨a.val.append b.val,
          a.property.append hj hk b.property⟩
      have h := iInf_le (fun p => suffixPrice μ t L pr ω c w p) ⟨y, p⟩
      simpa only [f, g, p, suffixPrice, options_kernelCost_append, ← EReal.coe_add, add_sub_assoc]
        using h

/-- (CG-OPTIONS) Continuations are infima of priced layered suffixes (i:H, pl:3354). -/
theorem continuation_eq_iInf_layeredWalk (μ : PtNorm 1) (t : ℝ) (L : ℕ) (pr : LayerProblem)
    (ω : Config 1) (c : ℕ) (hc : c ≤ pr.m) (w : ℤ) :
    continuation μ t L pr ω c w =
      ⨅ (y₁ : ℤ) (π : (latticeGraph 1).Walk (cutSite L c w) (cutSite L pr.m y₁))
        (_ : IsLayeredWalk L c pr.m π),
        ((kernelCost μ t ω π : ℝ) : EReal) + ((-((pr.q - deriv (slopeCost μ) t) * y₁) : ℝ) : EReal)
          := by
  rw [options_continuation_eq_suffix_iInf μ t L pr ω c hc w, iInf_sigma]
  refine iInf_congr fun y => ?_
  simp only [suffixPrice, sub_eq_add_neg, EReal.coe_add]
  exact options_walk_iInf
    (fun p => (kernelCost μ t ω p : EReal) +
      ((-((pr.q + -deriv (slopeCost μ) t) * y) : ℝ) : EReal))

end FPPCurvature
