/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

import Mathlib.Analysis.InnerProductSpace.ProdL2
public import LeanPool.FPPFluctuations.Curvature.Exchange.XDefs.Basic
import LeanPool.FPPFluctuations.Curvature.Exchange.XDefs.IntervalMeasurable
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Model

/-! Measurability of the assignment views in the joint success test. -/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace FPPCurvature

open CurvatureVariance FPPLattice

private theorem xDefs_measurable_kernelCost (μ : PtNorm 1) (t : ℝ) {x y : Vertex 1}
    (π : (latticeGraph 1).Walk x y) :
    Measurable (fun ω : Config 1 => kernelCost μ t ω π) :=
  (CurvatureVariance.Infra.FPP.measurable_walkCost_real π).sub_const _

private theorem xDefs_measurable_biInf {α : Type*} [MeasurableSpace α] {p : α → Prop}
    {f : α → EReal} (hp : Measurable p) (hf : Measurable f) :
    Measurable (fun x => ⨅ _ : p x, f x) := by
  classical
  have hm : Measurable (fun x => if p x then f x else (⊤ : EReal)) :=
    Measurable.ite (measurableSet_setOfPred.mpr hp) hf measurable_const
  convert hm using 1
  funext x
  by_cases hx : p x
  · rw [ite_eq_left hx]
    exact le_antisymm (iInf_le _ hx) (le_iInf fun _ => le_rfl)
  · rw [ite_eq_right hx]
    exact top_unique (le_iInf fun hx' => (hx hx').elim)

/-- The secondary cost of a minimizing prefix is measurable. -/
theorem xDefs_measurable_secArrival (μ : PtNorm 1) (t : ℝ) (L : ℕ) (pr : LayerProblem)
    (J : Cls) (c : ℕ) (y : ℤ) :
    Measurable (fun ω : RSample => secArrival μ t L pr J ω c y) := by
  unfold secArrival
  refine Measurable.iInf fun y₀ => Measurable.iInf fun π => xDefs_measurable_biInf ?_ ?_
  · refine measurable_const.and (measurableSet_setOfPred.mp (measurableSet_eq_fun ?_ ?_))
    · exact (((measurable_arrival μ t L pr J 0 y₀).comp measurable_primaryField).add
        ((xDefs_measurable_kernelCost μ t π).comp measurable_primaryField).coe_real_ereal)
    · exact (measurable_arrival μ t L pr J c y).comp measurable_primaryField
  · exact ((CurvatureVariance.Infra.FPP.measurable_walkCost_real π).comp
      measurable_secondaryField).coe_real_ereal

/-- The secondary cost of a minimizing suffix is measurable. -/
theorem xDefs_measurable_secContinuation (μ : PtNorm 1) (t : ℝ) (L : ℕ) (pr : LayerProblem)
    (c : ℕ) (w : ℤ) :
    Measurable (fun ω : RSample => secContinuation μ t L pr ω c w) := by
  unfold secContinuation
  refine Measurable.iInf fun y₁ => Measurable.iInf fun π => xDefs_measurable_biInf ?_ ?_
  · refine measurable_const.and (measurableSet_setOfPred.mp (measurableSet_eq_fun ?_ ?_))
    · exact (((xDefs_measurable_kernelCost μ t π).comp
      measurable_primaryField).coe_real_ereal).add_const _
    · exact (measurable_continuation μ t L pr c w).comp measurable_primaryField
  · exact ((CurvatureVariance.Infra.FPP.measurable_walkCost_real π).comp
      measurable_secondaryField).coe_real_ereal

private theorem xDefs_optionWalk_countable (L d m i : ℕ) (κ : OptionKind) :
    Countable (OptionWalk L d m i κ) := by
  let encode (W : OptionWalk L d m i κ) :
      Σ y₀ y₁ y₂ y₃ : ℤ,
        (latticeGraph 1).Walk (cutSite L 0 y₀) (cutSite L i y₁) ×
        (latticeGraph 1).Walk (cutSite L i (y₁ - boolShift d κ.dispCut)) (cutSite L (i + 1) y₂) ×
        (latticeGraph 1).Walk (cutSite L (i + 1) (y₂ - boolShift d κ.dispNext)) (cutSite L m y₃) :=
    ⟨W.y₀, W.y₁, W.y₂, W.y₃, W.pre, W.mid, W.post⟩
  apply Function.Injective.countable (f := encode)
  rintro ⟨y₀, y₁, y₂, y₃, p, q, r, hp, hq, hr⟩ ⟨z₀, z₁, z₂, z₃, p', q', r', hp', hq', hr'⟩ h
  dsimp only [encode] at h
  cases h
  rfl

private instance xDefs_countable_cls : Countable Cls :=
  Function.Injective.countable (f := fun J => match J with | .A => false | .B => true) (by
    intro J J' h
    cases J <;> cases J' <;> first | rfl | contradiction)

private theorem xDefs_short_iff (v m : EReal) (a : ℝ) :
    (∃ x y : ℝ, v = (x : EReal) ∧ m = (y : EReal) ∧ x ≤ y + a) ↔
      (v ≠ ⊤ ∧ v ≠ ⊥) ∧ (m ≠ ⊤ ∧ m ≠ ⊥) ∧ v.toReal ≤ m.toReal + a := by
  constructor
  · rintro ⟨x, y, rfl, rfl, h⟩
    exact ⟨⟨EReal.coe_ne_top x, EReal.coe_ne_bot x⟩, ⟨EReal.coe_ne_top y, EReal.coe_ne_bot y⟩,
      by simpa only [EReal.toReal_coe] using h⟩
  · rintro ⟨⟨hvt, hvb⟩, ⟨hmt, hmb⟩, h⟩
    exact ⟨v.toReal, m.toReal, (EReal.coe_toReal hvt hvb).symm, (EReal.coe_toReal hmt hmb).symm, h⟩

private theorem xDefs_measurable_shortOption (μ : PtNorm 1) (t : ℝ) (L d : ℕ)
    (pr : LayerProblem) (bL : ℝ) (J : Cls) {i : ℕ} {κ : OptionKind}
    (W : OptionWalk L d pr.m i κ) :
    Measurable (fun ω : RSample => IsShortOption μ t L d pr bL J (primaryField ω) (auxField ω) W)
      := by
  have hv : Measurable (fun ω : RSample => optionValue μ t L d pr J (primaryField ω) (auxField ω)
    W) :=
    (((((measurable_arrival μ t L pr J 0 W.y₀).comp measurable_primaryField).add
      ((xDefs_measurable_kernelCost μ t W.pre).comp measurable_primaryField).coe_real_ereal).add
      ((xDefs_measurable_kernelCost μ t W.mid).comp
        (xDefs_measurable_optionField L t d i κ)).coe_real_ereal).add
      ((xDefs_measurable_kernelCost μ t W.post).comp
        measurable_primaryField).coe_real_ereal).add_const _
  have hm := (measurable_levelMin μ t L pr J).comp measurable_primaryField
  simp only [IsShortOption, xDefs_short_iff]
  exact ((hv.eq_const ⊤).not.and (hv.eq_const ⊥).not).and
    (((hm.eq_const ⊤).not.and (hm.eq_const ⊥).not).and
      (measurableSet_setOfPred.mp (measurableSet_le (measurable_ereal_toReal.comp hv)
        ((measurable_ereal_toReal.comp hm).add_const _))))

private theorem xDefs_measurable_shortConfined (μ : PtNorm 1) (t : ℝ) (L d : ℕ)
    (pr : LayerProblem) (bL : ℝ) (o : Site) (c₁ c₂ : ℕ) (W₁ W₂ : Set ℤ) (E : Set (Edge 1)) :
    Measurable (ShortConfined μ t L d pr bL o c₁ c₂ W₁ W₂ E) := by
  let _ := xDefs_admissible_countable (siteCell d o.2)
  unfold ShortConfined
  refine Measurable.forall fun J => ?_
  simp_rw [Subtype.forall' (p := fun κ : OptionKind => κ.IsAdmissible (siteCell d o.2))]
  refine Measurable.forall fun κ : {κ : OptionKind // κ.IsAdmissible (siteCell d o.2)} => ?_
  let _ := xDefs_optionWalk_countable L d pr.m o.1 κ.val
  exact Measurable.forall fun (W : OptionWalk L d pr.m o.1 κ.val) =>
    (xDefs_measurable_shortOption μ t L d pr bL J W).imp measurable_const

private theorem arraysMatchOn_iff_witness (Wh : Set ℤ) (a b : ℤ → EReal) :
    ArraysMatchOn Wh a b ↔
      (∀ y ∈ Wh, b y = a y) ∨ ∃ y₀ ∈ Wh, ∀ y ∈ Wh,
        b y = a y + ((b y₀).toReal - (a y₀).toReal : ℝ) := by
  constructor
  · rintro ⟨c, hc⟩
    by_cases h : ∃ y ∈ Wh, a y ≠ ⊤ ∧ a y ≠ ⊥
    · obtain ⟨y₀, h₀, ht, hb⟩ := h
      have hy := hc y₀ h₀
      rw [← EReal.coe_toReal ht hb, ← EReal.coe_add] at hy
      have hd : (b y₀).toReal - (a y₀).toReal = c := by
        rw [hy, EReal.toReal_coe, add_sub_cancel_left]
      exact Or.inr ⟨y₀, h₀, by simpa only [hd] using hc⟩
    · left
      intro y hy
      by_cases ht : a y = ⊤
      · simpa only [ht, EReal.top_add_coe] using hc y hy
      · have hb : a y = ⊥ := by by_contra hb; exact h ⟨y, hy, ht, hb⟩
        simpa only [hb, EReal.bot_add] using hc y hy
  · rintro (heq | ⟨y₀, _, hy⟩)
    · exact ⟨0, by simpa only [EReal.coe_zero, add_zero] using heq⟩
    · exact ⟨(b y₀).toReal - (a y₀).toReal, hy⟩

/-- Matching of two families of measurable arrays is a measurable predicate. -/
theorem xDefs_measurable_arraysMatchOn {α : Type*} [MeasurableSpace α] (Wh : Set ℤ)
    {a b : α → ℤ → EReal} (ha : ∀ y, Measurable (fun z => a z y))
    (hb : ∀ y, Measurable (fun z => b z y)) :
    Measurable (fun z => ArraysMatchOn Wh (a z) (b z)) := by
  simp only [arraysMatchOn_iff_witness]
  refine (Measurable.forall fun y => measurable_const.imp
    (measurableSet_setOfPred.mp (measurableSet_eq_fun (hb y) (ha y)))).or ?_
  refine Measurable.exists fun y₀ => measurable_const.and (Measurable.forall fun y =>
    measurable_const.imp (measurableSet_setOfPred.mp (measurableSet_eq_fun (hb y) ?_)))
  exact (ha y).add (((measurable_ereal_toReal.comp (hb y₀)).sub
    (measurable_ereal_toReal.comp (ha y₀))).coe_real_ereal)

private theorem xDefs_measurable_assignment (S : Set RCoord) (a : Vertex 1) (e f : Bool) :
    Measurable (assignment S a e f) := by
  unfold assignment
  split
  · exact measurable_sampleOf e
  · exact (measurable_sampleOf e).comp (measurable_regionSwap S a)

private theorem xDefs_measurable_matchJoint {ι : Type*} [Countable ι] (Cr : Set RCoord)
    (a : Vertex 1) {conf : Bool → RSample → Prop}
    {arr sarr : Bool → ι → RSample → ℤ → EReal} {cont scont : Bool → RSample → ℤ → EReal}
    {gap : Bool → RSample → ℝ} (Wmh Wph : Set ℤ) (Qr : ℝ)
    (hconf : ∀ e, Measurable (conf e))
    (harr : ∀ e J y, Measurable (fun z => arr e J z y))
    (hsarr : ∀ e J y, Measurable (fun z => sarr e J z y))
    (hcont : ∀ e y, Measurable (fun z => cont e z y))
    (hscont : ∀ e y, Measurable (fun z => scont e z y))
    (hgap : ∀ e, Measurable (gap e)) :
    MeasurableSet (matchJoint Cr a conf arr sarr cont scont gap Wmh Wph Qr) := by
  let hA := xDefs_measurable_assignment Cr a
  apply measurableSet_setOfPred.mpr
  refine (Measurable.forall fun e => Measurable.forall fun f => (hconf e).comp (hA e f)).and
    ((Measurable.forall fun f => Measurable.forall fun J => ?_).and
      ((Measurable.forall fun f => ?_).and (Measurable.forall fun e => ?_)))
  · exact (xDefs_measurable_arraysMatchOn Wmh (fun y => (harr false J y).comp (hA false f))
      (fun y => (harr true J y).comp (hA true f))).and
      (xDefs_measurable_arraysMatchOn Wmh (fun y => (hsarr false J y).comp (hA false f))
        (fun y => (hsarr true J y).comp (hA true f)))
  · exact (xDefs_measurable_arraysMatchOn Wph (fun y => (hcont false y).comp (hA false f))
      (fun y => (hcont true y).comp (hA true f))).and
      (xDefs_measurable_arraysMatchOn Wph (fun y => (hscont false y).comp (hA false f))
        (fun y => (hscont true y).comp (hA true f)))
  · exact measurableSet_setOfPred.mp (measurableSet_le
      (continuous_abs.measurable.comp
        (((hgap e).comp (hA e false)).sub ((hgap e).comp (hA e true)))) measurable_const)

/-- `J_r` is an event: countably many comparisons of finite walks (pl:4988); `ArraysMatchOn` over
the
finite window heights is witnessed by the difference at one height. -/
theorem measurableSet_successTest (μ : PtNorm 1) (t : ℝ) (k : ℕ) (h₀ B₀ : ℝ) (pr : LayerProblem)
    (D h b : ℝ) (o ō : Site) (r : ℕ) :
    MeasurableSet (successTest μ t k h₀ B₀ pr D h b o ō r) := by
  unfold successTest
  refine xDefs_measurable_matchJoint _ _ _ _ _ ?_ ?_ ?_ ?_ ?_ ?_
  · exact fun e => xDefs_measurable_shortConfined μ t _ _ _ _ _ _ _ _ _ _
  · exact fun e J y => (measurable_arrival μ t _ _ J _ _).comp measurable_primaryField
  · exact fun e J y => xDefs_measurable_secArrival μ t _ _ J _ _
  · exact fun e y => (measurable_continuation μ t _ _ _ _).comp measurable_primaryField
  · exact fun e y => xDefs_measurable_secContinuation μ t _ _ _ _
  · intro e
    exact ((measurable_ereal_toReal.comp (measurable_levelMin μ t _ _ .A)).sub
      (measurable_ereal_toReal.comp (measurable_levelMin μ t _ _ .B))).comp measurable_primaryField

end FPPCurvature
