/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Marks.Strict.Values
import LeanPool.FPPFluctuations.Curvature.Marks.Strict.Crossing
import LeanPool.FPPFluctuations.Curvature.Marks.Strict.Boundary
import LeanPool.FPPFluctuations.Curvature.Marks.Strict.Transfer
import LeanPool.FPPFluctuations.Curvature.Marks.Repair.Replace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Abel

/-! Comparing displaced minima with explicit transferred option walks. -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice SimpleGraph

private theorem strict_kernelCost_copy {μ : PtNorm 1} {t : ℝ} {ω : Config 1}
    {a b a' b' : Vertex 1} (p : (latticeGraph 1).Walk a b) (ha : a = a') (hb : b = b') :
    kernelCost μ t ω (p.copy ha hb) = kernelCost μ t ω p := by
  subst a' b'
  rw [Walk.copy_rfl_rfl]

/-- A plus walk whose layer crossing transfers to the minus field with identical cost gives an
upper bound for the minus minimum at the same lag. -/
theorem strict_vMinus_le_transferred_plus {μ : PtNorm 1} {t : ℝ} {L d n i : ℕ} {pr : LayerProblem}
    {ω : RSample} {b : ℝ} {e : Bool} (J : Cls)
    (hi : i < pr.m) (W : OptionWalk L d pr.m i ⟨none, false, e⟩)
    (hshift : labelShift μ t L d pr (primaryField ω) i b W.y₁ = boolShift d e)
    (p : (latticeGraph 1).Walk (cutSite L i (W.y₁ - boolShift d e))
      (cutSite L (i + 1) (W.y₂ - boolShift d e)))
    (hp : IsLayeredWalk L i (i + 1) p)
    (hcost : kernelCost μ t (lagModField μ t L d n pr ω i b) p =
      kernelCost μ t (primaryField ω) W.mid) :
    vMinus μ t L d n pr ω i b ≤
      optionValue μ t L d pr J (primaryField ω) (auxField ω) W + (strictCharge b J : EReal) := by
  let p' := p.copy (congrArg (fun s => cutSite L i (W.y₁ - s)) hshift.symm) rfl
  have hp' : IsLayeredWalk L i (i + 1) p' := by
    simpa only [p', IsLayeredWalk, Walk.darts_copy] using hp
  have hminus := strict_vMinus_le_crossing (μ := μ) (t := t) (n := n) (ω := ω) (b := b) p' hp'
  have hc := strict_classMin_le_charge (μ := μ) (t := t) (L := L) (pr := pr)
    (ω := primaryField ω) (i := i) (b := b) (y := W.y₁) J
  have ha := strict_arrival_le_walk (μ := μ) (t := t) (pr := pr) (J := J) (ω := primaryField ω)
    W.pre W.pre_layered
  have hs := strict_continuation_le_walk (μ := μ) (t := t) (pr := pr) (ω := primaryField ω)
    (show i + 1 ≤ pr.m by omega) W.post W.post_layered
  rw [strict_kernelCost_copy, hcost] at hminus
  refine hminus.trans ((add_le_add (add_le_add (hc.trans (add_le_add ha le_rfl)) le_rfl)
  hs).trans_eq ?_)
  simp only [optionValue, OptionKind.field]
  abel

/-- A minus walk whose layer crossing transfers back to the original field gives an upper bound
for the plus minimum if the exit requests the same displacement as the entrance. -/
theorem strict_vPlus_le_transferred_minus {μ : PtNorm 1} {t : ℝ} {L d i : ℕ} {pr : LayerProblem}
    {ω : RSample} {b : ℝ} {e : Bool} {z : EReal} (J : Cls)
    (hi : i < pr.m) (W : OptionWalk L d pr.m i ⟨some z, e, false⟩)
    (hshift : labelShift μ t L d pr (primaryField ω) (i + 1) b (W.y₂ + boolShift d e) =
      boolShift d e)
    (p : (latticeGraph 1).Walk (cutSite L i W.y₁) (cutSite L (i + 1) (W.y₂ + boolShift d e)))
    (hp : IsLayeredWalk L i (i + 1) p)
    (hcost : kernelCost μ t (primaryField ω) p =
      kernelCost μ t (modLayer L t d i z (primaryField ω) (auxField ω)) W.mid) :
    vPlus μ t L d pr ω i b ≤
      optionValue μ t L d pr J (primaryField ω) (auxField ω) W + (strictCharge b J : EReal) := by
  have hplus :=
    strict_vPlus_le_crossing (μ := μ) (t := t) (d := d) (pr := pr) (ω := ω) (b := b) p hp
  have hc := strict_classMin_le_charge (μ := μ) (t := t) (L := L) (pr := pr)
    (ω := primaryField ω) (i := i) (b := b) (y := W.y₁) J
  have ha := strict_arrival_le_walk (μ := μ) (t := t) (pr := pr) (J := J) (ω := primaryField ω)
    W.pre W.pre_layered
  have hs := strict_continuation_le_walk (μ := μ) (t := t) (pr := pr) (ω := primaryField ω)
    (show i + 1 ≤ pr.m by omega) W.post W.post_layered
  rw [hshift, add_sub_cancel_right, hcost] at hplus
  simp only [boolShift, Bool.false_eq_true, ite_false, sub_zero] at hs
  refine hplus.trans ((add_le_add (add_le_add (hc.trans (add_le_add ha le_rfl)) le_rfl) hs).trans_eq
  ?_)
  simp only [optionValue, OptionKind.field]
  abel_nf
  congr 4
  exact add_comm ..

/-- If a plus walk is cheaper than the minus minimum, its middle piece enters near the
finite cutoff. The assumption on the bit means its two labels agree. -/
theorem strict_cutoff_near_plus {μ : PtNorm 1} {t R : ℝ} {L d n i : ℕ} {pr : LayerProblem}
    {ω : RSample} {b : ℝ} {e : Bool} (J : Cls)
    (hi : i < pr.m) (W : OptionWalk L d pr.m i ⟨none, false, e⟩)
    (hR : 0 ≤ R) (hy : |(W.y₁ : ℝ)| ≤ (n : ℝ) ^ 3)
    (hlabel : LabelOne μ t L pr (primaryField ω) i b W.y₁ ↔
      ((W.y₁ : ℝ) : EReal) ≤ cutoff μ t L pr (primaryField ω) i b)
    (hbit : strictLabelBit (LabelOne μ t L pr (primaryField ω) i b W.y₁) = e)
    (hz : cutoff μ t L pr (primaryField ω) i b = ⊤ ∨
      cutoff μ t L pr (primaryField ω) i b = ⊥ ∨
      ∃ j : ℤ, cutoff μ t L pr (primaryField ω) i b = ((j : ℝ) : EReal))
    (hmotion : ∀ x ∈ W.mid.support, |lineOffset t 0 (x - cutSite L i W.y₁)| ≤ R)
    (hvalue : optionValue μ t L d pr J (primaryField ω) (auxField ω) W +
      (strictCharge b J : EReal) < vMinus μ t L d n pr ω i b) :
    ∃ j : ℤ, cutoff μ t L pr (primaryField ω) i b = ((j : ℝ) : EReal) ∧
      |(W.y₁ : ℝ) - j| ≤ R + 1 / 2 := by
  have hshift : labelShift μ t L d pr (primaryField ω) i b W.y₁ = boolShift d e := by
    rw [strict_labelShift_eq_boolShift, hbit]
  cases e with
  | false =>
    have hn : ¬LabelOne μ t L pr (primaryField ω) i b W.y₁ := by
      intro h
      simp only [strictLabelBit, h, ite_true, Bool.true_eq_false] at hbit
    have hc := lt_of_not_ge (fun h => hn (hlabel.mpr h))
    rcases strict_upper_side_or_near (n := n) hR (abs_le.mp hy).2 hc hz with hfar | hnear
    · exfalso
      let p := W.mid.copy rfl (congrArg (cutSite L (i + 1)) (sub_zero W.y₂).symm)
      have hp : IsLayeredWalk L i (i + 1) p := by
        simpa only [p, IsLayeredWalk, Walk.darts_copy] using W.mid_layered
      have habove : ∀ a ∈ W.mid.darts,
          ¬BelowCutoff L t i (truncCut n (cutoff μ t L pr (primaryField ω) i b))
            ⟨a.edge, a.edge_mem⟩ := by
        intro a ha
        apply not_le_of_gt
        apply hfar
        have hm := (abs_le.mp (strict_midpoint_near hmotion ha)).1
        linarith only [hm]
      have hcost : kernelCost μ t (lagModField μ t L d n pr ω i b) p =
          kernelCost μ t (primaryField ω) W.mid := by
        rw [strict_kernelCost_copy, lagModField]
        exact strict_kernelCost_above_cutoff W.mid habove
      exact hvalue.not_ge (strict_vMinus_le_transferred_plus J hi W hshift p hp hcost)
    · exact hnear
  | true =>
    have hl : LabelOne μ t L pr (primaryField ω) i b W.y₁ := by
      by_contra hn
      simp only [strictLabelBit, hn, ite_false, Bool.false_eq_true] at hbit
    rcases strict_lower_side_or_near (n := n) hR (abs_le.mp hy).1 (hlabel.mp hl) hz with
      hfar | ⟨j, hj, hjR⟩
    · exfalso
      let mid := W.mid.copy (congrArg (cutSite L i) (sub_zero W.y₁)) rfl
      have hmid : IsLayeredWalk L i (i + 1) mid := by
        simpa only [mid, IsLayeredWalk, Walk.darts_copy] using W.mid_layered
      have hbelow : ∀ a ∈ mid.darts,
          BelowCutoff L t i (truncCut n (cutoff μ t L pr (primaryField ω) i b))
            ⟨a.edge, a.edge_mem⟩ := by
        intro a ha
        have hm := (abs_le.mp (strict_midpoint_near hmotion
          (by simpa only [mid, Walk.darts_copy] using ha))).2
        apply hfar
        linarith only [hm]
      let p := (repairShiftWalk (-(d : ℤ)) mid).copy
        (congrArg (cutSite L i) (sub_eq_add_neg W.y₁ (d : ℤ)).symm)
        (congrArg (cutSite L (i + 1)) (sub_eq_add_neg W.y₂ (d : ℤ)).symm)
      have hp : IsLayeredWalk L i (i + 1) p := by
        simpa only [p, IsLayeredWalk, Walk.darts_copy] using
          repair_shiftWalk_layered (-(d : ℤ)) mid hmid
      have hcost : kernelCost μ t (lagModField μ t L d n pr ω i b) p =
          kernelCost μ t (primaryField ω) W.mid := by
        rw [strict_kernelCost_copy, lagModField, strict_kernelCost_shift_down mid hmid hbelow,
          strict_kernelCost_copy]
      exact hvalue.not_ge (strict_vMinus_le_transferred_plus J hi W hshift p hp hcost)
    · exact ⟨j, hj, hjR.trans (by linarith)⟩

private theorem strict_minus_exit_bound {μ : PtNorm 1} {t E : ℝ} {L d i : ℕ} {pr : LayerProblem}
    {ω : RSample} {b : ℝ} {e : Bool} {z : EReal} (J : Cls)
    (hi : i < pr.m) (W : OptionWalk L d pr.m i ⟨some z, e, false⟩)
    (p : (latticeGraph 1).Walk (cutSite L i W.y₁) (cutSite L (i + 1) (W.y₂ + boolShift d e)))
    (hp : IsLayeredWalk L i (i + 1) p)
    (hcost : kernelCost μ t (primaryField ω) p =
      kernelCost μ t (modLayer L t d i z (primaryField ω) (auxField ω)) W.mid)
    (hH : continuation μ t L pr (primaryField ω) (i + 1) (W.y₂ + boolShift d e) ≤
      continuation μ t L pr (primaryField ω) (i + 1) W.y₂ + (E : EReal)) :
    classMin μ t L pr (primaryField ω) (i + 1) b (W.y₂ + boolShift d e) +
      continuation μ t L pr (primaryField ω) (i + 1) (W.y₂ + boolShift d e) ≤
        optionValue μ t L d pr J (primaryField ω) (auxField ω) W +
          (strictCharge b J : EReal) + (E : EReal) := by
  have hc := strict_classMin_le_charge (μ := μ) (t := t) (L := L) (pr := pr)
    (ω := primaryField ω) (i := i) (b := b) (y := W.y₁) J
  have ha := strict_arrival_le_walk (μ := μ) (t := t) (pr := pr) (J := J) (ω := primaryField ω)
    W.pre W.pre_layered
  have hs := strict_continuation_le_walk (μ := μ) (t := t) (pr := pr) (ω := primaryField ω)
    (show i + 1 ≤ pr.m by omega) W.post W.post_layered
  simp only [boolShift, Bool.false_eq_true, ite_false, sub_zero] at hs
  have hC := strict_classMin_succ_le_kernel (μ := μ) (t := t) (L := L) (pr := pr)
    (ω := primaryField ω) (i := i) b W.y₁ (W.y₂ + boolShift d e)
  have hk := repair_layerKernel_le_walk (μ := μ) (t := t) (primaryField ω) p hp
  rw [hcost] at hk
  refine (add_le_add (hC.trans (add_le_add (hc.trans (add_le_add ha le_rfl)) hk))
    (hH.trans (add_le_add hs le_rfl))).trans_eq ?_
  simp only [optionValue, OptionKind.field]
  abel_nf
  congr 4
  exact (add_comm ..).trans (add_assoc ..)

/-- A minus walk cheaper than the plus minimum either enters near the finite cutoff or
transfers back to an ordinary crossing with an opposite label at its exit. -/
theorem strict_cutoff_near_minus_or_opposite {μ : PtNorm 1} {t R E : ℝ} {L d n i : ℕ}
    {pr : LayerProblem} {ω : RSample} {b : ℝ} {e : Bool} (J : Cls)
    (hi : i < pr.m)
    (W : OptionWalk L d pr.m i ⟨some (truncCut n (cutoff μ t L pr (primaryField ω) i b)), e, false⟩)
    (hR : 0 ≤ R) (hy : |(W.y₁ : ℝ)| ≤ (n : ℝ) ^ 3)
    (hlabel : LabelOne μ t L pr (primaryField ω) i b W.y₁ ↔
      ((W.y₁ : ℝ) : EReal) ≤ cutoff μ t L pr (primaryField ω) i b)
    (hbit : strictLabelBit (LabelOne μ t L pr (primaryField ω) i b W.y₁) = e)
    (hz : cutoff μ t L pr (primaryField ω) i b = ⊤ ∨
      cutoff μ t L pr (primaryField ω) i b = ⊥ ∨
      ∃ j : ℤ, cutoff μ t L pr (primaryField ω) i b = ((j : ℝ) : EReal))
    (hmotion : ∀ x ∈ W.mid.support,
      |lineOffset t 0 (x - cutSite L i (W.y₁ - boolShift d e))| ≤ R)
    (hH : continuation μ t L pr (primaryField ω) (i + 1) (W.y₂ + boolShift d e) ≤
      continuation μ t L pr (primaryField ω) (i + 1) W.y₂ + (E : EReal))
    (hvalue : optionValue μ t L d pr J (primaryField ω) (auxField ω) W +
      (strictCharge b J : EReal) < vPlus μ t L d pr ω i b) :
    (∃ j : ℤ, cutoff μ t L pr (primaryField ω) i b = ((j : ℝ) : EReal) ∧
      |(W.y₁ : ℝ) - j| ≤ R + 1 / 2) ∨
      let w := W.y₂ + boolShift d e
      ¬(LabelOne μ t L pr (primaryField ω) i b W.y₁ ↔
        LabelOne μ t L pr (primaryField ω) (i + 1) b w) ∧
      |(w : ℝ) - W.y₁ - t * L| ≤ R ∧
      classMin μ t L pr (primaryField ω) (i + 1) b w +
        continuation μ t L pr (primaryField ω) (i + 1) w ≤
          optionValue μ t L d pr J (primaryField ω) (auxField ω) W +
            (strictCharge b J : EReal) + (E : EReal) := by
  let w := W.y₂ + boolShift d e
  have hfar_case (p : (latticeGraph 1).Walk (cutSite L i W.y₁) (cutSite L (i + 1) w))
      (hp : IsLayeredWalk L i (i + 1) p)
      (hcost : kernelCost μ t (primaryField ω) p =
        kernelCost μ t (lagModField μ t L d n pr ω i b) W.mid) :
      ¬(LabelOne μ t L pr (primaryField ω) i b W.y₁ ↔
        LabelOne μ t L pr (primaryField ω) (i + 1) b w) ∧
      |(w : ℝ) - W.y₁ - t * L| ≤ R ∧
      classMin μ t L pr (primaryField ω) (i + 1) b w +
        continuation μ t L pr (primaryField ω) (i + 1) w ≤
          optionValue μ t L d pr J (primaryField ω) (auxField ω) W +
            (strictCharge b J : EReal) + (E : EReal) := by
    refine ⟨?_, ?_, strict_minus_exit_bound J hi W p hp hcost hH⟩
    · intro heq
      have hh : labelShift μ t L d pr (primaryField ω) (i + 1) b w = boolShift d e := by
        rw [strict_labelShift_eq_boolShift, ← propext heq, hbit]
      exact hvalue.not_ge (strict_vPlus_le_transferred_minus J hi W hh p hp hcost)
    · have hlast := hmotion (cutSite L (i + 1) W.y₂) W.mid.end_mem_support
      rw [repair_lineOffset_crossing] at hlast
      simpa only [w, Int.cast_add, Int.cast_sub, sub_sub_eq_add_sub, Int.cast_neg, neg_neg,
      add_comm, add_left_comm,
        add_assoc, sub_eq_add_neg, neg_add_rev] using hlast
  cases e with
  | false =>
    have hn : ¬LabelOne μ t L pr (primaryField ω) i b W.y₁ := by
      intro h
      simp only [strictLabelBit, h, ite_true, Bool.true_eq_false] at hbit
    have hc := lt_of_not_ge (fun h => hn (hlabel.mpr h))
    rcases strict_upper_side_or_near (n := n) hR (abs_le.mp hy).2 hc hz with hfar | hnear
    · refine Or.inr (hfar_case
        (W.mid.copy (congrArg (cutSite L i) (sub_zero W.y₁))
          (congrArg (cutSite L (i + 1)) (add_zero W.y₂).symm)) ?_ ?_)
      · simpa only [IsLayeredWalk, Walk.darts_copy] using W.mid_layered
      · rw [strict_kernelCost_copy, lagModField]
        symm
        apply strict_kernelCost_above_cutoff
        intro a ha
        apply not_le_of_gt
        apply hfar
        have hm := (abs_le.mp (strict_midpoint_near hmotion ha)).1
        simp only [boolShift, Bool.false_eq_true, ite_false, sub_zero] at hm
        linarith only [hm]
    · exact Or.inl hnear
  | true =>
    have hl : LabelOne μ t L pr (primaryField ω) i b W.y₁ := by
      by_contra hn
      simp only [strictLabelBit, hn, ite_false, Bool.false_eq_true] at hbit
    rcases strict_lower_side_or_near (n := n) hR (abs_le.mp hy).1 (hlabel.mp hl) hz with
      hfar | ⟨j, hj, hjR⟩
    · have he : W.y₁ - boolShift d (⟨some (truncCut n (cutoff μ t L pr (primaryField ω) i b)),
          true, false⟩ : OptionKind).dispCut + (d : ℤ) = W.y₁ := by
        change W.y₁ - boolShift d true + (d : ℤ) = W.y₁
        exact sub_add_cancel W.y₁ (d : ℤ)
      have hw : W.y₂ + (d : ℤ) = w := rfl
      let p : (latticeGraph 1).Walk (cutSite L i W.y₁) (cutSite L (i + 1) w) :=
        (repairShiftWalk (d : ℤ) W.mid).copy (congrArg (cutSite L i) he)
          (congrArg (cutSite L (i + 1)) hw)
      refine Or.inr (hfar_case p ?_ ?_)
      · simpa only [p, IsLayeredWalk, Walk.darts_copy] using
          repair_shiftWalk_layered (d : ℤ) W.mid W.mid_layered
      · dsimp only [p]
        rw [strict_kernelCost_copy, lagModField]
        apply strict_kernelCost_shift_up W.mid W.mid_layered
        intro a ha
        unfold BelowCutoff
        apply hfar
        have hm := (abs_le.mp (strict_shifted_midpoint_near (s := (d : ℤ)) hmotion ha)).2
        simp only [boolShift, ite_true, sub_add_cancel] at hm
        linarith only [hm]
    · exact Or.inl ⟨j, hj, hjR.trans (by linarith)⟩

end FPPCurvature
