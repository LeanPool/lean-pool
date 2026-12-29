/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Exchange.XDefs.Basic
import LeanPool.FPPFluctuations.Curvature.Found.Layers.Fields

/-! Measurability of the interval and shell tests. -/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace FPPCurvature

open CurvatureVariance FPPLattice

theorem xDefs_measurable_optionField (L : ℕ) (t : ℝ) (d : ℕ) (i : ℤ)
    (κ : OptionKind) :
    Measurable (fun ω : RSample => κ.field L t d i (primaryField ω) (auxField ω)) := by
  cases hcut : κ.cut with
  | none => simpa only [OptionKind.field, hcut] using measurable_primaryField
  | some z =>
    simp only [OptionKind.field, hcut]
    refine Measurable.of_eval fun e => ?_
    unfold modLayer
    split
    · split
      · exact measurable_primaryField.eval
      · split
        · exact measurable_auxField.eval
        · exact measurable_primaryField.eval
    · exact measurable_primaryField.eval

theorem xDefs_admissible_countable (cell : Finset ℤ) :
    Countable {κ : OptionKind // κ.IsAdmissible cell} := by
  have h : Set.Countable ({κ : OptionKind | κ.IsAdmissible cell}) := by
    refine Set.Countable.mono ?_ (Set.countable_range (fun p : Option ℤ × Bool × Bool =>
      OptionKind.mk (p.1.map fun z : ℤ => ((z : ℝ) : EReal)) p.2.1 p.2.2))
    rintro ⟨cut, dispCut, dispNext⟩ hκ
    rcases hκ with ⟨hc, _⟩ | ⟨z, _, hc, _⟩
    · exact ⟨⟨none, dispCut, dispNext⟩, congrArg (fun c => OptionKind.mk c dispCut dispNext)
      hc.symm⟩
    · exact ⟨⟨some z, dispCut, dispNext⟩, congrArg (fun c => OptionKind.mk c dispCut dispNext)
      hc.symm⟩
  exact h.to_subtype

/-- Each interval test is measurable, including the intervals used by the guard. -/
theorem xDefs_measurableSet_intervalTest (μ : PtNorm 1) (t : ℝ) (k : ℕ)
    (h₀ c₁ uStar ε Cε lam Z D : ℝ) (o ō : Site) (I : ℤ × ℤ) (r : ℕ) :
    MeasurableSet (intervalTest μ t k h₀ c₁ uStar ε Cε lam Z D o ō I r) := by
  have hstat (e : Bool) : Measurable (shellStat μ t k c₁ uStar ε Cε o ō I e) := by
    let cell := siteCell (respShift μ k t) (pairSite o ō e).2
    let _ : Countable {κ : OptionKind // κ.IsAdmissible cell} := xDefs_admissible_countable cell
    unfold shellStat
    refine Measurable.max ((measurable_intervalZ ..).comp
      (measurable_primaryField.comp (measurable_sampleOf e))) ?_
    let kinds : Set OptionKind := {κ | I = (0, 1) ∧ κ.IsAdmissible cell}
    let _ : Countable kinds :=
      Function.Injective.countable (f := fun κ : kinds => (⟨κ.val, κ.property.2⟩ :
        {κ : OptionKind // κ.IsAdmissible cell})) (fun _ _ h => Subtype.ext (congrArg (fun x : {κ :
          OptionKind // κ.IsAdmissible cell} => x.val) h))
    let f (κ : OptionKind) (z : PairSample) :=
      intervalZ μ t ((((pairSite o ō e).2 * respShift μ k t : ℤ) : ℝ) -
        t * (((pairSite o ō e).1 : ℝ) * (k ^ 19 : ℕ))) (k ^ 19)
        (pairSite o ō e).1 ((pairSite o ō e).1 + 1) c₁ uStar ε Cε
        (κ.field (k ^ 19) t (respShift μ k t) (pairSite o ō e).1 (primaryField (sampleOf e z))
          (auxField (sampleOf e z)))
    change Measurable (fun z => ⨆ κ, ⨆ (_ : κ ∈ kinds), f κ z)
    simp_rw [← iSup_subtype'' kinds]
    exact Measurable.iSup fun κ : kinds => (measurable_intervalZ ..).comp
      ((xDefs_measurable_optionField _ _ _ _ κ.val).comp (measurable_sampleOf e))
  unfold intervalTest arrangementTest
  refine measurableSet_setOfPred.mpr (Measurable.forall fun A => measurable_const.imp
    (Measurable.forall fun e => measurableSet_setOfPred.mp (measurableSet_le ?_ measurable_const)))
  exact (hstat e).comp (measurable_regionSwap _ _)

/-- The interval tests are measurable when the statistics `Z_I` are (the measurability conjunct of
G1a's `intervalZ_tail_and_freq`, X7): finitely many arrangements, each a measure-preserving
permutation of coordinates, and countably many admissible kinds. -/
theorem measurableSet_intervalTest (μ : PtNorm 1) (t : ℝ) (k : ℕ) (h₀ c₁ uStar ε Cε lam Z D : ℝ)
    (_hZ : ∀ a b : ℤ, a < b → ((b - a) * (k ^ 19) : ℝ) ≤ 2 * (4 * ((k : ℝ) ^ 20) ^ (101 / 100 : ℝ))
    →
      ∀ h : ℝ, Measurable (intervalZ μ t h ((k ^ 19)) a b c₁ uStar ε Cε))
    (o ō : Site) {I : ℤ × ℤ} (_hI : I ∈ centerShells k) (r : ℕ) :
    MeasurableSet (intervalTest μ t k h₀ c₁ uStar ε Cε lam Z D o ō I r) := by
  exact xDefs_measurableSet_intervalTest μ t k h₀ c₁ uStar ε Cε lam Z D o ō I r

end FPPCurvature
