/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.TwoHarmonicPrice.NativeSelectorCircle
public import LeanPool.TwoHarmonicPrice.NativePhysicalMomentSteering

/-! Joint continuity in the weights and selector diffusivity on the same
Brownian sample, including diffusivity zero. -/
@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BoundedContinuousFunction Topology

namespace C201.AppendixB.Selector

variable {P ι κ E T : Type*} [TopologicalSpace P] (γ : P → ℝ) (hg : Continuous γ)
  (a : ι → C(SelectorCircle, ℝ)) (ha : ∀ i s, 0 ≤ a i s) (w : P → ι → ℝ≥0) (hw : Continuous w)

include hg in
theorem continuous_selectorFlow_parameter :
    Continuous (fun z : ℝ≥0 × P × SelectorState => selectorFlow (γ z.2.1) z.1 z.2.2) := by
  have hpos : Continuous (fun z : ℝ≥0 × P × SelectorState => z.2.2.1) := by fun_prop
  have hb : Continuous (fun z : ℝ≥0 × P × SelectorState => z.2.2.2) := by fun_prop
  have hv : Continuous (fun z : ℝ≥0 × P × SelectorState => z.2.2.2.1 z.1) :=
    continuous_eval.comp ((continuous_subtype_val.comp hb).prodMk continuous_fst)
  exact
    (hpos.add
          ((AddCircle.continuous_mk' 1).comp
            (((hg.comp (continuous_fst.comp continuous_snd)).const_mul 2).sqrt.mul
              hv))).prodMk
      (continuous_halfLineIncrementShift.comp (continuous_fst.prodMk hb))

include hg hw in
theorem continuous_selectorClock_parameter (i : ι) :
    Continuous
      (fun z : ℝ≥0 × P × SelectorState =>
        selectorClock (γ z.2.1) a ha (w z.2.1) i z.1 z.2.2) := by
  let ψ := frozenFlow (fun p => selectorFlow (γ p)) (continuous_selectorFlow_parameter γ hg)
  let rate : C(P × SelectorState, ℝ) := (selectorRate (a i)).comp ⟨Prod.snd, continuous_snd⟩
  exact
    ((continuous_apply i).comp (hw.comp (continuous_fst.comp continuous_snd))).mul
      (occupationClock_continuous ψ rate (fun p => ha i p.2.1))

/-- A horizontal position, a selector state, and a bank of cell noise paths. -/
abbrev Sample (ι κ T : Type*) :=
  T × (SelectorState × BlockNoise ι κ)

variable [Fintype ι] [Fintype κ] [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace T]
  [AddCommGroup T] [IsTopologicalAddGroup T] (J : ι → E) (σ : ι → κ → E) (q : E →+ T)
  (hq : Continuous q)

/-- The horizontal lifted displacement evaluated at the weighted cell clocks. -/
def jointDisplacement (p : P) (t : ℝ≥0) (x : Sample ι κ T) : E :=
  clockedDisplacement (selectorClock (γ p) a ha (w p)) J σ t x.2

omit [AddCommGroup T] [IsTopologicalAddGroup T] in
include hg hw in
theorem continuous_jointDisplacement :
    Continuous
      (fun z : ℝ≥0 × P × Sample ι κ T => jointDisplacement γ a ha w J σ z.2.1 z.1 z.2.2) := by
  have hr : Continuous (fun z : ℝ≥0 × P × Sample ι κ T => (z.1, z.2.1, z.2.2.2.1)) := by
    fun_prop
  have hb : Continuous (fun z : ℝ≥0 × P × Sample ι κ T => z.2.2.2.2) := by fun_prop
  unfold jointDisplacement clockedDisplacement
  apply continuous_finsetSum
  intro i _
  have hi := (continuous_selectorClock_parameter γ hg a ha w hw i).comp hr
  refine ((NNReal.continuous_coe.comp hi).smul continuous_const).add ?_
  apply continuous_finsetSum
  intro j _
  exact
    (continuous_eval.comp
          ((continuous_subtype_val.comp ((continuous_apply (i, j)).comp hb)).prodMk hi)).smul
      continuous_const

include hg hw in
theorem continuous_selectorOperationalFlow_parameter :
    Continuous
      (fun z : ℝ≥0 × P × Sample ι κ T =>
        selectorOperationalFlow (γ z.2.1) a ha (w z.2.1) J σ q hq z.1 z.2.2) := by
  have hr : Continuous (fun z : ℝ≥0 × P × Sample ι κ T => (z.1, z.2.1, z.2.2.2.1)) := by
    fun_prop
  have ht : Continuous (fun z : ℝ≥0 × P × Sample ι κ T => z.2.2.1) := by fun_prop
  have hb : Continuous (fun z : ℝ≥0 × P × Sample ι κ T => z.2.2.2.2) := by fun_prop
  have hd := continuous_jointDisplacement (T := T) γ hg a ha w hw J σ
  refine
    (ht.add (hq.comp hd)).prodMk
      (((continuous_selectorFlow_parameter γ hg).comp hr).prodMk ?_)
  apply continuous_pi
  intro ij
  exact
    continuous_halfLineIncrementShift.comp
      (((continuous_selectorClock_parameter γ hg a ha w hw ij.1).comp hr).prodMk
        ((continuous_apply ij).comp hb))

end C201.AppendixB.Selector
