/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Marks.Strict.Values
import LeanPool.FPPFluctuations.Curvature.Marks.Strict.Crossing
import LeanPool.FPPFluctuations.Curvature.Identity.Options.Walks
import LeanPool.FPPFluctuations.Curvature.Found.Layers.Walks
import LeanPool.FPPFluctuations.Curvature.Marks.Repair.Replace
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

/-! Rerouting the two layers adjacent to the cutoff and bounding the charged cut cost. -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice SimpleGraph

private theorem strict_continuation_le_next {μ : PtNorm 1} {t : ℝ} {L i : ℕ} {pr : LayerProblem}
    {ω : Config 1} (hi : i < pr.m) (y w : ℤ) :
    continuation μ t L pr ω i y ≤
      layerKernel μ t L i ω y w + continuation μ t L pr ω (i + 1) w := by
  have hn : pr.m - i = (pr.m - (i + 1)) + 1 := by omega
  have hz : (pr.m : ℤ) - ((↑(pr.m - (i + 1)) : ℤ) + 1) = i := by omega
  conv_lhs => rw [continuation, hn, contFromEnd, hz]
  exact iInf_le _ w

private theorem strict_kernel_le_old_plus {μ : PtNorm 1} {t E : ℝ} {L : ℕ} {i a y b c : ℤ}
    {ω : Config 1} {p : (latticeGraph 1).Walk (cutSite L i a) (cutSite L (i + 1) y)}
    (hp : IsLayeredWalk L i (i + 1) p)
    (hlo : ((-E : ℝ) : EReal) ≤ layerKernel μ t L i ω a y)
    (hhi : layerKernel μ t L i ω b c ≤ (E : EReal)) :
    layerKernel μ t L i ω b c ≤ (kernelCost μ t ω p : EReal) + ((2 * E : ℝ) : EReal) := by
  have h := EReal.coe_le_coe_iff.mp (hlo.trans (repair_layerKernel_le_walk ω p hp))
  exact hhi.trans (by rw [← EReal.coe_add, EReal.coe_le_coe_iff]; linarith only [h])

/-- Replacing the two crossings adjacent to cut `i+1` raises the charged cut cost by at most
four times the one-layer bound, even if the competitor changes classes at the new height. -/
theorem strict_reroute_cut_le {μ : PtNorm 1} {t E : ℝ} {L i : ℕ} {pr : LayerProblem}
    {ω : Config 1} {a y w z : ℤ} (b : ℝ) (hi : i + 1 < pr.m)
    (p : (latticeGraph 1).Walk (cutSite L i a) (cutSite L (i + 1) y))
    (q : (latticeGraph 1).Walk (cutSite L (i + 1) y) (cutSite L (i + 1 + 1) w))
    (hp : IsLayeredWalk L i (i + 1) p) (hq : IsLayeredWalk L (i + 1) (i + 1 + 1) q)
    (hplo : ((-E : ℝ) : EReal) ≤ layerKernel μ t L i ω a y)
    (hqlo : ((-E : ℝ) : EReal) ≤ layerKernel μ t L (i + 1) ω y w)
    (hphi : layerKernel μ t L i ω a z ≤ (E : EReal))
    (hqhi : layerKernel μ t L (i + 1) ω z w ≤ (E : EReal)) :
    classMin μ t L pr ω (i + 1) b z + continuation μ t L pr ω (i + 1) z ≤
      classMin μ t L pr ω i b a + (kernelCost μ t ω p : EReal) + (kernelCost μ t ω q : EReal) +
        continuation μ t L pr ω (i + 1 + 1) w + ((4 * E : ℝ) : EReal) := by
  refine (add_le_add (strict_classMin_succ_le_kernel b a z) (strict_continuation_le_next hi z
  w)).trans ?_
  have hp' := strict_kernel_le_old_plus hp hplo hphi
  have hq' := strict_kernel_le_old_plus hq hqlo hqhi
  refine (add_le_add (add_le_add le_rfl hp') (add_le_add hq' le_rfl)).trans_eq ?_
  rw [show (4 * E : ℝ) = 2 * E + 2 * E by ring, EReal.coe_add]
  abel

private theorem strict_reroute_copy_cost {μ : PtNorm 1} {t : ℝ} {ω : Config 1}
    {a b a' b' : Vertex 1} (p : (latticeGraph 1).Walk a b) (ha : a = a') (hb : b = b') :
    kernelCost μ t ω (p.copy ha hb) = kernelCost μ t ω p := by
  subst a' b'
  rw [Walk.copy_rfl_rfl]

/-- The replacement supplied by option repair is an ordinary option with the same entrance
height and the stated sum of the three segment prices. -/
theorem strict_exists_repaired_ordinary_option {μ : PtNorm 1} {t : ℝ} {L d i : ℕ}
    {pr : LayerProblem} {ω aux : Config 1} {κ : OptionKind} (J : Cls)
    (W : OptionWalk L d pr.m i κ)
    (p : (latticeGraph 1).Walk (cutSite L i W.y₁)
      (cutSite L (i + 1) (W.y₂ - boolShift d κ.dispNext)))
    (hp : IsLayeredWalk L i (i + 1) p) :
    ∃ U : OptionWalk L d pr.m i ⟨none, false, false⟩, U.y₁ = W.y₁ ∧
      optionValue μ t L d pr J ω aux U =
        arrival μ t L pr J ω 0 W.y₀ +
          ((kernelCost μ t ω W.pre + kernelCost μ t ω p + kernelCost μ t ω W.post -
            (pr.q - deriv (slopeCost μ) t) * W.y₃ : ℝ) : EReal) := by
  let U : OptionWalk L d pr.m i ⟨none, false, false⟩ :=
    { y₀ := W.y₀
      y₁ := W.y₁
      y₂ := W.y₂ - boolShift d κ.dispNext
      y₃ := W.y₃
      pre := W.pre
      mid := p.copy (congrArg (cutSite L i) (sub_zero W.y₁).symm) rfl
      post := W.post.copy (congrArg (cutSite L (i + 1))
        (sub_zero (W.y₂ - boolShift d κ.dispNext)).symm) rfl
      pre_layered := W.pre_layered
      mid_layered := by simpa only [IsLayeredWalk, Walk.darts_copy] using hp
      post_layered := by simpa only [IsLayeredWalk, Walk.darts_copy] using W.post_layered }
  refine ⟨U, rfl, ?_⟩
  simp only [U, optionValue, OptionKind.field, strict_reroute_copy_cost, sub_eq_add_neg,
  EReal.coe_add,
    add_assoc]

/-- A controlled ordinary option supplies the cut-cost estimate through a new nearby height.
The motion bound is used at the two affected layers. -/
theorem strict_reroute_ordinary_option {μ : PtNorm 1} {t R T E S : ℝ} {L d j : ℕ} {pr :
LayerProblem}
    {ω aux : Config 1} {b : ℝ} {z : ℤ} (J : Cls) (hj : j + 1 < pr.m)
    (W : OptionWalk L d pr.m (j + 1) ⟨none, false, false⟩)
    (hnear : |(W.y₁ : ℝ) - z| ≤ T) (hz : |(z : ℝ)| ≤ S)
    (hcontrol : ∀ c : ℕ, c < pr.m →
      ∀ U : OptionWalk L d pr.m c ⟨none, false, false⟩,
      optionValue μ t L d pr J ω aux U = optionValue μ t L d pr J ω aux W →
      |(U.y₁ : ℝ)| ≤ S ∧ |(U.y₂ : ℝ) - U.y₁ - t * L| ≤ R)
    (hkernel : ∀ c : ℕ, c < pr.m → ∀ y w : ℤ, |(y : ℝ)| ≤ S →
      |(w : ℝ) - y - t * L| ≤ R + T →
      ((-E : ℝ) : EReal) ≤ layerKernel μ t L c ω y w ∧ layerKernel μ t L c ω y w ≤ (E : EReal)) :
    classMin μ t L pr ω (j + 1) b z + continuation μ t L pr ω (j + 1) z ≤
      optionValue μ t L d pr J ω aux W + (strictCharge b J : EReal) + ((4 * E : ℝ) : EReal) := by
  obtain ⟨a, pre, p, hsplit⟩ := options_layerWalk_split (j := (j : ℤ))
    (Int.natCast_nonneg j) (show (j : ℤ) ≤ ↑j + 1 by omega) ⟨W.pre, W.pre_layered⟩
  let q : (latticeGraph 1).Walk (cutSite L ((j : ℤ) + 1) W.y₁)
      (cutSite L ((j : ℤ) + 1 + 1) W.y₂) :=
    W.mid.copy (by simp only [Nat.cast_add, Nat.cast_one, boolShift, Bool.false_eq_true, ite_false,
    sub_zero])
      (by simp only [Nat.cast_add, Nat.cast_one])
  have hq : IsLayeredWalk L ((j : ℤ) + 1) ((j : ℤ) + 1 + 1) q := by
    simpa only [q, IsLayeredWalk, Walk.darts_copy, Nat.cast_add, Nat.cast_one] using W.mid_layered
  let post : (latticeGraph 1).Walk (cutSite L ((j : ℤ) + 1 + 1) W.y₂) (cutSite L pr.m W.y₃) :=
    W.post.copy (by simp only [Nat.cast_add, Nat.cast_one, boolShift, Bool.false_eq_true, ite_false,
    sub_zero]) rfl
  have hpost : IsLayeredWalk L ((j : ℤ) + 1 + 1) pr.m post := by
    simpa only [post, IsLayeredWalk, Walk.darts_copy, Nat.cast_add, Nat.cast_one] using
    W.post_layered
  let U : OptionWalk L d pr.m j ⟨none, false, false⟩ :=
    { y₀ := W.y₀
      y₁ := a
      y₂ := W.y₁
      y₃ := W.y₃
      pre := pre.val
      mid := p.val.copy (congrArg (cutSite L j) (sub_zero a).symm) rfl
      post := (q.append post).copy (congrArg (cutSite L ((j : ℤ) + 1)) (sub_zero W.y₁).symm) rfl
      pre_layered := pre.property
      mid_layered := by simpa only [IsLayeredWalk, Walk.darts_copy] using p.property
      post_layered := by
        simpa only [IsLayeredWalk, Walk.darts_copy] using
          hq.append (by omega) (by omega) hpost }
  have hpre : kernelCost μ t ω W.pre = kernelCost μ t ω pre.val + kernelCost μ t ω p.val := by
    rw [show W.pre = pre.val.append p.val from hsplit, options_kernelCost_append]
  have hU : optionValue μ t L d pr J ω aux U = optionValue μ t L d pr J ω aux W := by
    simp only [U, optionValue, OptionKind.field, strict_reroute_copy_cost,
    options_kernelCost_append,
      q, post, hpre, EReal.coe_add, add_assoc]
  have hj' : j < pr.m := by omega
  obtain ⟨ha, hpR⟩ := hcontrol j hj' U hU
  obtain ⟨hy, hqR⟩ := hcontrol (j + 1) hj W rfl
  have hT := (abs_nonneg _).trans hnear
  have hpR' : |(z : ℝ) - a - t * L| ≤ R + T := by
    have hh := abs_le.mp hpR
    have hz' := abs_le.mp hnear
    exact abs_le.mpr ⟨by linarith only [hh.1, hz'.2], by linarith only [hh.2, hz'.1]⟩
  have hqR' : |(W.y₂ : ℝ) - z - t * L| ≤ R + T := by
    have hh := abs_le.mp hqR
    have hz' := abs_le.mp hnear
    exact abs_le.mpr ⟨by linarith only [hh.1, hz'.1], by linarith only [hh.2, hz'.2]⟩
  have hcut := strict_reroute_cut_le b hj p.val q p.property hq
    (hkernel j hj' a W.y₁ ha (hpR.trans (le_add_of_nonneg_right hT))).1
    (hkernel (j + 1) hj W.y₁ W.y₂ hy (hqR.trans (le_add_of_nonneg_right hT))).1
    (hkernel j hj' a z ha hpR').2
    (hkernel (j + 1) hj z W.y₂ hz hqR').2
  have hA :=
    strict_arrival_le_walk (μ := μ) (t := t) (pr := pr) (J := J) (ω := ω) pre.val pre.property
  have hC := strict_classMin_le_charge (μ := μ) (t := t) (L := L) (pr := pr)
    (ω := ω) (i := j) (b := b) (y := a) J
  have hpost' := strict_continuation_le_walk (μ := μ) (t := t) (pr := pr) (ω := ω)
    (show j + 1 + 1 ≤ pr.m by omega) post (by simpa only [Nat.cast_add, Nat.cast_one] using hpost)
  refine hcut.trans ((add_le_add (add_le_add (add_le_add (add_le_add (hC.trans (add_le_add hA
  le_rfl))
    le_rfl) le_rfl) hpost') le_rfl).trans_eq ?_)
  simp only [optionValue, OptionKind.field, q, post, strict_reroute_copy_cost, hpre, EReal.coe_add]
  abel

end FPPCurvature
