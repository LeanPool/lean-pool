/-
Copyright (c) 2026 John Tripodo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John Tripodo
-/
-- Modified by Lean Pool for its public library.

module

public import LeanPool.BeurlingHelson.FourierSectorAverage
public import LeanPool.BeurlingHelson.FourierReverseGates
public import LeanPool.BeurlingHelson.FourierStrongComposition

/-! # Novelty-driven macroscopic refinement -/

@[expose] public section
namespace FourierBank

noncomputable section
namespace FourierMacroNovelty
open scoped BigOperators
open MeasureTheory WeakSelectionCore WeakVarianceCore WeakMeasureCore WeakMeasureSelection
    StrongEntropySelector
open FourierMeasureTransfer FourierMeasureGates FourierReverseGates FourierStrongComposition
    FourierSectorAverage JointEntropyTree
variable {τ H : Type*} [Fintype τ] [DecidableEq τ] [Fintype H] [DecidableEq H] [Nonempty H]
variable (ν : Measure ℝ) [IsFiniteMeasure ν]

omit [DecidableEq H] in
/-- Actual failed pair kernels yield a complete strong partition all of
whose descendants have the required unweighted macro novelty. -/
theorem actual_novelty_macro_refinement (θ : ℝ → ℂ) (x : ℝ) (K : H → ℝ × ℝ → ℝ)
    (R : ℝ × ℝ → ℝ) (s : τ → ℝ) (S : Finset τ) (hS : S.Nonempty)
    (M α : ℝ) (hM : 0 < M) (hα : 0 < α) (hν : ν.real Set.univ ≤ M)
    (hθm : Measurable θ) (hθ : ∀ y, ‖θ y‖ ≤ 1)
    (hKm : ∀ k, Measurable (K k)) (hRm : Measurable R)
    (hR : ∀ xy, 0 ≤ R xy) (hR1 : ∀ xy, R xy ≤ 1) (hKR : ∀ k xy, |K k xy| ≤ R xy)
    (hfail : ∀ t ∈ S, ∃ k : H, 1 / 100 ≤ ‖pairTest ν θ (x + s t) (K k)‖)
    (herror : M * α ≤ 1 / 1000) :
    ∃ L B : List (Finset τ),
      (∀ U∈L,U.Nonempty ∧ U⊆S ∧ strongWeak ν (uniformOn U) (fun t=>χ (s t)) M (α^2) ∧
        1/125≤FourierMeasureSelfCharge.rootNovelty ν R (fun y=>‖witnessMean (uniformOn U) s y‖)) ∧
      coverLinear S L ∧ coverLinear S B ∧
      (∀ V∈B,V.Nonempty ∧ V⊆S) ∧
      spent S L≤(S.card:ℝ)*Real.log (8*(Fintype.card H:ℝ))+(16*M/α^2)*
        (leafValue (fun U=>menergy ν (witnessMean (uniformOn U) s)) L-
          leafValue (fun U=>menergy ν (witnessMean (uniformOn U) s)) B) := by
  classical
  let a := fun t=>χ (s t)
  let Z := fun k t=>pairTest ν θ (x+s t) (K k)
  have ham : ∀ t,Measurable (a t) := fun t=>χ_measurable _
  have ha : ∀ t y,‖a t y‖≤1 := fun t y=>(χ_norm _ _).le
  obtain ⟨L,B,hL,hLc,hBc,hB,hprice⟩ := actual_hit_macro_refinement ν a Z S hS (1/100)
    M α hM hα hν ham ha hfail
  refine ⟨L,B,?_,hLc,hBc,hB,?_⟩
  · intro U hU
    obtain ⟨hne,hsub,hStrong,k,hk⟩ := hL U hU
    refine ⟨hne,hsub,hStrong,?_⟩
    have hweak := strongWeak_to_mweak ν (uniformOn U) a M (α^2) hν hStrong
    have hk' : 9/1000≤‖cmean (uniformOn U) (fun t=>pairTest ν θ (x+s t) (K k))‖ := by
      dsimp [Z] at hk
      linarith
    exact macro_novelty_threshold ν θ x (K k) R (uniformOn U) s M α hθm hθ
      (hKm k) hRm hR hR1 (hKR k) hν hα.le (uniformOn_nonneg _) (uniformOn_sum _ hne) hweak hk'
          herror
  · exact hprice

end FourierMacroNovelty


end
end FourierBank
