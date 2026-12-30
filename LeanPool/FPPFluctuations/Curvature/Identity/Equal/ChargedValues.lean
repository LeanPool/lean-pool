/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Identity.Equal.LagValues
import LeanPool.FPPFluctuations.Curvature.Identity.Equal.Charges
import LeanPool.FPPFluctuations.Curvature.Identity.Equal.Ordinary
import LeanPool.FPPFluctuations.Curvature.Found.Layers.Walks
import LeanPool.FPPFluctuations.Curvature.Identity.Options.Walks
import LeanPool.FPPFluctuations.Curvature.Identity.Options.Continuations
import LeanPool.FPPFluctuations.Curvature.Identity.Options.Arrivals

/-! Indexed options for the plus and minus values, with the normalization common to both classes. -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice

/-- The Boolean used for the displacement at a positive cut. -/
@[expose] noncomputable def equalLabelBit (μ : PtNorm 1) (t : ℝ) (L : ℕ) (pr : LayerProblem)
    (ω : RSample) (c : ℕ) (b : ℝ) (y : ℤ) : Bool := by
  classical
  exact decide (LabelOne μ t L pr (primaryField ω) c b y)

theorem equal_labelBit_iff (μ : PtNorm 1) (t : ℝ) (L : ℕ) (pr : LayerProblem)
    (ω : RSample) {c : ℕ} (hc : 1 ≤ c) (b : ℝ) (y : ℤ) :
    equalLabelBit μ t L pr ω c b y = true ↔
      arrival μ t L pr .A (primaryField ω) c y < arrival μ t L pr .B (primaryField ω) c y + (b :
        EReal) := by
  classical
  simp only [equalLabelBit, decide_eq_true_eq, LabelOne, ne_eq, show ¬ c = 0 by omega,
    false_and, false_or, not_false_eq_true, true_and]

theorem equal_labelShift_eq (μ : PtNorm 1) (t : ℝ) (L d : ℕ) (pr : LayerProblem)
    (ω : RSample) (c : ℕ) (b : ℝ) (y : ℤ) :
    labelShift μ t L d pr (primaryField ω) c b y = boolShift d (equalLabelBit μ t L pr ω c b y) :=
      by
  classical
  simp only [labelShift, boolShift, equalLabelBit, decide_eq_true_eq]

theorem equal_charge_min_add (A B C : EReal) (b k : ℝ) :
    min A (B + (b : EReal)) + C + ((-k : ℝ) : EReal) =
      min (A + C + ((equalClassCharge b .A - k : ℝ) : EReal))
        (B + C + ((equalClassCharge b .B - k : ℝ) : EReal)) := by
  rw [add_assoc]
  have h := Monotone.map_min (f := fun x : EReal => x + (C + ((-k : ℝ) : EReal)))
    (fun _ _ h => add_le_add_left h _) (a := A) (b := B + (b : EReal))
  rw [h]
  simp only [equalClassCharge, sub_eq_add_neg, EReal.coe_add, zero_add]
  congr 1 <;> ac_rfl

theorem equal_vPlus_chargedInf (μ : PtNorm 1) (t : ℝ) {L : ℕ} (hL : 2 ≤ L)
    (d : ℕ) (pr : LayerProblem) (ω : RSample) {i : ℕ} (hi : i < pr.m)
    (b k : ℝ) (hbot : ∀ J, levelMin μ t L pr J (primaryField ω) ≠ ⊥) :
    vPlus μ t L d pr ω i b + ((-k : ℝ) : EReal) =
      ⨅ w : ℤ, min
        (⨅ y, optionMin μ t L d pr .A (primaryField ω) (auxField ω) i
          ⟨none, false, equalLabelBit μ t L pr ω (i + 1) b w⟩ y w +
          ((equalClassCharge b .A - k : ℝ) : EReal))
        (⨅ y, optionMin μ t L d pr .B (primaryField ω) (auxField ω) i
          ⟨none, false, equalLabelBit μ t L pr ω (i + 1) b w⟩ y w +
          ((equalClassCharge b .B - k : ℝ) : EReal)) := by
  rw [vPlus, dispMin, options_iInf_add_coe]
  refine iInf_congr fun w => ?_
  rw [← options_iInf_add_coe, ← options_iInf_add_coe]
  rw [equal_option_inf_prev μ t hL d pr .A ω hi _ w (hbot .A),
    equal_option_inf_prev μ t hL d pr .B ω hi _ w (hbot .B),
    equal_labelShift_eq, classMin, equal_charge_min_add]

theorem equal_vMinus_chargedInf (μ : PtNorm 1) (t : ℝ) (L d n : ℕ) (pr : LayerProblem)
    (ω : RSample) (i : ℕ) (b k : ℝ) {z : ℤ}
    (hz : truncCut n (cutoff μ t L pr (primaryField ω) i b) = ((z : ℝ) : EReal)) :
    vMinus μ t L d n pr ω i b + ((-k : ℝ) : EReal) =
      ⨅ yw : ℤ × ℤ, min
        (optionMin μ t L d pr .A (primaryField ω) (auxField ω) i
          ⟨some ((z : ℝ) : EReal), equalLabelBit μ t L pr ω i b yw.1, false⟩ yw.1 yw.2 +
          ((equalClassCharge b .A - k : ℝ) : EReal))
        (optionMin μ t L d pr .B (primaryField ω) (auxField ω) i
          ⟨some ((z : ℝ) : EReal), equalLabelBit μ t L pr ω i b yw.1, false⟩ yw.1 yw.2 +
          ((equalClassCharge b .B - k : ℝ) : EReal)) := by
  rw [vMinus, options_iInf_add_coe, iInf_prod]
  refine iInf_congr fun y => ?_
  rw [options_iInf_add_coe]
  refine iInf_congr fun w => ?_
  simp only [classMin, equal_labelShift_eq, optionMin, OptionKind.field, lagModField, hz,
    show boolShift d false = 0 from rfl, sub_zero, add_assoc]
  simpa only [add_assoc] using equal_charge_min_add
    (arrival μ t L pr .A (primaryField ω) i y) (arrival μ t L pr .B (primaryField ω) i y)
    (_ + continuation μ t L pr (primaryField ω) (i + 1) w) b k

theorem equal_labelBit_plus_iff (μ : PtNorm 1) (t : ℝ) {L : ℕ} (hL : 2 ≤ L)
    (d : ℕ) (pr : LayerProblem) (ω : RSample) {i : ℕ} (hi : i < pr.m)
    (b k : ℝ) (hbot : ∀ J, levelMin μ t L pr J (primaryField ω) ≠ ⊥)
    (w : ℤ) (e : Bool) :
    equalLabelBit μ t L pr ω (i + 1) b w = true ↔
      (⨅ y, optionMin μ t L d pr .A (primaryField ω) (auxField ω) i ⟨none, false, e⟩ y w +
        ((equalClassCharge b .A - k : ℝ) : EReal)) <
      (⨅ y, optionMin μ t L d pr .B (primaryField ω) (auxField ω) i ⟨none, false, e⟩ y w +
        ((equalClassCharge b .B - k : ℝ) : EReal)) := by
  rw [← options_iInf_add_coe, ← options_iInf_add_coe,
    equal_option_inf_prev μ t hL d pr .A ω hi e w (hbot .A),
    equal_option_inf_prev μ t hL d pr .B ω hi e w (hbot .B), equal_labelBit_iff μ t L pr ω (by
      omega)]
  exact (equal_add_charge_lt_add_charge_iff
    (equal_continuation_ne_top μ t hL pr (primaryField ω) (by omega) _)
    (continuation_ne_bot_of_levelMin_ne_bot μ t L pr .A (primaryField ω) (hbot .A) _ _)
    b k).symm

theorem equal_labelBit_minus_iff (μ : PtNorm 1) (t : ℝ) {L : ℕ} (hL : 2 ≤ L)
    (d : ℕ) (pr : LayerProblem) (ω : RSample) {i : ℕ} (hi : 1 ≤ i) (him : i < pr.m)
    (b k : ℝ) (hbot : levelMin μ t L pr .A (primaryField ω) ≠ ⊥)
    (z y w : ℤ) (e : Bool) :
    equalLabelBit μ t L pr ω i b y = true ↔
      optionMin μ t L d pr .A (primaryField ω) (auxField ω) i ⟨some ((z : ℝ) : EReal), e,
        false⟩ y w +
        ((equalClassCharge b .A - k : ℝ) : EReal) <
      optionMin μ t L d pr .B (primaryField ω) (auxField ω) i ⟨some ((z : ℝ) : EReal), e,
        false⟩ y w +
        ((equalClassCharge b .B - k : ℝ) : EReal) := by
  let F := modLayer L t d i ((z : ℝ) : EReal) (primaryField ω) (auxField ω)
  let K := layerKernel μ t L i F (y - boolShift d e) w
  let H := continuation μ t L pr (primaryField ω) (i + 1) w
  have hk : ∃ p : ℝ, K = (p : EReal) := by
    obtain ⟨p⟩ := options_layerWalk_nonempty hL i (y - boolShift d e) w
    have htop : layeredTime L i (i + 1) F (y - boolShift d e) w ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.coe_ne_top (layeredTime_le_walkCost F p.property)
    dsimp only [K, layerKernel]
    rw [← EReal.coe_ennreal_toReal htop, ← EReal.coe_sub]
    exact ⟨_, rfl⟩
  have hH := EReal.coe_toReal
    (equal_continuation_ne_top μ t hL pr (primaryField ω) (by omega) w)
    (continuation_ne_bot_of_levelMin_ne_bot μ t L pr .A (primaryField ω) hbot (i + 1) w)
  obtain ⟨p, hp⟩ := hk
  have hfinite : ∃ r : ℝ, K + H = (r : EReal) := by
    change _ = H at hH
    rw [hp, ← hH, ← EReal.coe_add]
    exact ⟨_, rfl⟩
  obtain ⟨r, hr⟩ := hfinite
  rw [equal_labelBit_iff μ t L pr ω hi]
  simp only [optionMin, OptionKind.field, show boolShift d false = 0 from rfl, sub_zero, add_assoc]
  change _ ↔ arrival μ t L pr .A (primaryField ω) i y + (K + (H + _)) <
    arrival μ t L pr .B (primaryField ω) i y + (K + (H + _))
  have ht : K + H ≠ ⊤ := hr.symm ▸ EReal.coe_ne_top r
  have hb : K + H ≠ ⊥ := hr.symm ▸ EReal.coe_ne_bot r
  simpa only [add_assoc, equalClassCharge] using (equal_add_charge_lt_add_charge_iff ht hb b k
    (A := arrival μ t L pr .A (primaryField ω) i y)
    (B := arrival μ t L pr .B (primaryField ω) i y)).symm

end FPPCurvature
