/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Lie.WeightBracket

/-! # Horizontal vectors generate the limiting graded model -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric Real
open scoped Manifold ContDiff
namespace LiYau
noncomputable section
variable {E H X ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace X] [ChartedSpace H X] [Group X] [LieGroup I ∞ X]
  {v : GroupLieAlgebra I X} [Fintype ι] {V : ι → GroupLieAlgebra I X}
  {f g : X → ℝ} {x : X}
namespace Horizontal
variable {y z : X} {r s t : ℝ} {γ : ℝ → X} {a : ι → ℝ}


variable [I.Boundaryless]
variable [FiniteDimensional ℝ E]

local notation "T" => tangentSpaceCastModel I (1:X)
local notation "𝔤" => GroupLieAlgebra I X
local notation "U" => adLayer V
local notation "κ" => Fin (Module.finrank ℝ E)
namespace Weighted
variable (W : Weights (adLayer V))

omit [Fintype ι]

omit [LieGroup I ∞ X] [I.Boundaryless] in
theorem normalized_lower {n : ℕ} {w : E} (h : w ∈ U n) :
    W.normalized (n+1) 0 w = 0 := by
  rw [Weights.normalized,Weights.diag_apply]
  apply Finset.sum_eq_zero
  intro i _
  by_cases k : n < W.level i
  · rw [W.vanishes n w h i k,zero_smul]
  rw [zero_pow (by omega : n + 1 - W.level i ≠ 0),zero_smul,smul_zero]

theorem raises (i : ι) : Weights.Raises U (bracketOp (V i)) 1 := by
  intro n v h
  rw [bracketOp_apply]
  exact adLayer_step V n i h

theorem limit_generates (S : Submodule ℝ E)
    (b : ∀ i, T (V i) ∈ S)
    (k : ∀ i, ∀ w ∈ S, W.rescale (bracketOp (V i)) 1 0 w ∈ S) : S = ⊤ := by
  have l (n : ℕ) : U n ≤ S.comap (W.normalized n 0).toLinearMap := by
    induction n with
    | zero =>
      rw [adLayer]
      apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      change W.normalized 0 0 (T (V i)) ∈ S
      rw [W.normalized_basic]
      exact b i
    | succ n ih =>
      rw [adLayer]
      refine sup_le ?_ (Submodule.span_le.mpr ?_)
      · intro w j
        change W.normalized (n+1) 0 w ∈ S
        rw [normalized_lower W j]
        exact S.zero_mem
      rintro _ ⟨i,w,j,rfl⟩
      change W.normalized (n+1) 0 (infinitesimal (V i) w) ∈ S
      rw [← bracketOp_apply,← W.rescale_normalized (raises (V:=V) i) j]
      exact k i _ (ih j)
  apply top_unique
  rw [← W.B.span_eq]
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  have e : W.normalized (W.level i) 0 (W.B i) ∈ S := l _ (W.mem i)
  rwa [Weights.normalized_basis] at e

end Weighted
end Horizontal
end
end LiYau
