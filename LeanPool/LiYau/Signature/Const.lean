/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Signature.Polynomial

/-! # Vanishing horizontal derivatives force a constant -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric
open scoped Manifold ContDiff
namespace LiYau.Signature
noncomputable section
open VectorForm
variable {ι : Type*} [Fintype ι] {N k : ℕ}

local notation "Z" => (Axis ι N → ℝ)

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
  {U : ι → VectorForm.Field 𝓘(ℝ, E) E} {V : ι → VectorForm.Field 𝓘(ℝ, F) F}
  {φ : E → Axis ι N → ℝ}

variable {f : F → F} {y : F}

variable (h : ScaledMap U fields φ 1) (e : φ 0 = 0)
local notation "P" => F × ℝ

omit [Fintype ι] in
theorem horizontal_const (b : ∀ x, BracketRank U x)
    {g : E → F} (c : ContDiff ℝ ∞ g)
    (h : ∀ i x, fderiv ℝ g x ((U i).val x) = 0) (x : E) : g x = g 0 := by
  let W : ι → VectorForm.Field 𝓘(ℝ,F) F := fun _ =>
    ⟨fun _ => (0:F),contMDiff_vectorSpace_iff_contDiff.mpr contDiff_const⟩
  have a : ScaledMap U W g 1 := by
    refine ⟨c.contMDiff,fun i y => ?_⟩
    rw [mfderiv_eq_fderiv,one_smul]
    exact h i y
  have w (u : Word ι) : coordinateWord W u = 0 := by
    induction u with
    | leaf => rfl
    | bracket s t i j =>
      funext y
      rw [coordinate_bracket,i,j]
      simp
  have d (y : E) : fderiv ℝ g y = 0 := by
    have l : ⊤ ≤ LinearMap.ker (fderiv ℝ g y).toLinearMap := by
      rw [← show Submodule.span ℝ (range (fun v => coordinateWord U v y)) = ⊤ from
        bracketRank_iff.mp (b y)]
      apply Submodule.span_le.mpr
      rintro _ ⟨v,rfl⟩
      change fderiv ℝ g y (coordinateWord U v y) = 0
      rw [Graded.related_word a,w]
      rfl
    exact ContinuousLinearMap.ext fun v => l (Submodule.mem_top (R:=ℝ) (M:=E) (x:=v))
  exact (convex_univ (𝕜:=ℝ) (E:=E)).is_const_of_fderivWithin_eq_zero
    (c.differentiable (by simp)).differentiableOn
    (fun y _ => by rw [fderivWithin_univ,d]) (mem_univ x) (mem_univ 0)

end
end LiYau.Signature
