/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Identity.Defs.Options
import LeanPool.FPPFluctuations.Curvature.Identity.Equal.Ordinary
import LeanPool.FPPFluctuations.Curvature.Identity.Options.Walks
import LeanPool.FPPFluctuations.Curvature.Identity.Options.Arrivals
import LeanPool.FPPFluctuations.Curvature.Identity.Options.Continuations

/-! Expressing the lagged comparisons as class charges applied to options. -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice

/-- Only class B receives the additive lag. -/
@[expose] def equalClassCharge (b : ℝ) : Cls → ℝ
  | .A => 0
  | .B => b

theorem equal_lagMin_add_charge (μ : PtNorm 1) (t : ℝ) (L : ℕ) (pr : LayerProblem)
    (ω : Config 1) (b : ℝ) (J : Cls) :
    lagMin μ t L pr ω b ≤ levelMin μ t L pr J ω + (equalClassCharge b J : EReal) := by
  cases J with
  | A => simpa only [equalClassCharge, EReal.coe_zero, add_zero, lagMin] using min_le_left _ _
  | B => exact min_le_right _ _

theorem equal_lagMin_shift {A B A' B' : EReal} (aA aB b : ℝ)
    (hA : A' = A + (aA : EReal)) (hB : B' = B + (aB : EReal)) :
    min A' (B' + ((b + aA - aB : ℝ) : EReal)) =
      min A (B + (b : EReal)) + (aA : EReal) := by
  have he : aB + (b + aA - aB) = b + aA := by ring
  rw [hA, hB, add_assoc, ← EReal.coe_add, he, EReal.coe_add, ← add_assoc]
  exact (Monotone.map_min (f := fun x : EReal => x + (aA : EReal))
    (fun _ _ h => add_le_add_left h _)).symm

private theorem equal_continuation_succ (μ : PtNorm 1) (t : ℝ) (L : ℕ) (pr : LayerProblem)
    (ω : Config 1) {i : ℕ} (hi : i < pr.m) (y : ℤ) :
    continuation μ t L pr ω i y =
      ⨅ w : ℤ, layerKernel μ t L i ω y w + continuation μ t L pr ω (i + 1) w := by
  have hn : pr.m - i = (pr.m - (i + 1)) + 1 := by omega
  have hz : (pr.m : ℤ) - ((↑(pr.m - (i + 1)) : ℤ) + 1) = i := by omega
  unfold continuation
  conv_lhs => rw [hn, contFromEnd, hz]

theorem equal_option_inf_next (μ : PtNorm 1) (t : ℝ) {L : ℕ} (hL : 2 ≤ L)
    (d : ℕ) (pr : LayerProblem) (J : Cls) (ω : RSample) {i : ℕ} (hi : 1 ≤ i)
    (him : i < pr.m) (hg : (pr.grp J).Nonempty) (y : ℤ) :
    (⨅ w, optionMin μ t L d pr J (primaryField ω) (auxField ω) i ⟨none, false, false⟩ y w) =
      arrival μ t L pr J (primaryField ω) i y + continuation μ t L pr (primaryField ω) i y := by
  have hr := (EReal.coe_toReal
    (equal_arrival_ne_top μ t hL pr J (primaryField ω) hg hi y)
    (options_arrival_ne_bot μ t L pr J (primaryField ω) i y)).symm
  rw [equal_continuation_succ μ t L pr (primaryField ω) him y, hr, add_comm _ (⨅ w, _),
    options_iInf_add_coe]
  refine iInf_congr fun w => ?_
  simp only [optionMin, OptionKind.field, show boolShift d false = 0 from rfl, sub_zero]
  rw [hr]
  ac_rfl

theorem equal_option_inf_prev (μ : PtNorm 1) (t : ℝ) {L : ℕ} (hL : 2 ≤ L)
    (d : ℕ) (pr : LayerProblem) (J : Cls) (ω : RSample) {i : ℕ} (hi : i < pr.m)
    (e : Bool) (w : ℤ) (hbot : levelMin μ t L pr J (primaryField ω) ≠ ⊥) :
    (⨅ y, optionMin μ t L d pr J (primaryField ω) (auxField ω) i ⟨none, false, e⟩ y w) =
      arrival μ t L pr J (primaryField ω) (i + 1) w +
        continuation μ t L pr (primaryField ω) (i + 1) (w - boolShift d e) := by
  have hr := (EReal.coe_toReal
    (equal_continuation_ne_top μ t hL pr (primaryField ω) (by omega) (w - boolShift d e))
    (continuation_ne_bot_of_levelMin_ne_bot μ t L pr J (primaryField ω) hbot (i + 1)
      (w - boolShift d e))).symm
  rw [hr, arrival, options_iInf_add_coe]
  refine iInf_congr fun y => ?_
  simp only [optionMin, OptionKind.field, show boolShift d false = 0 from rfl, sub_zero]
  conv_lhs => rw [hr]

end FPPCurvature
