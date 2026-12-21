/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Lie.Dilation

/-! # The smooth dual pseudo-distance from horizontal reachability -/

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
variable {y z : X} {r s : ℝ} {κ : Type*} [Fintype κ]

/-- Differences of values of smooth functions with horizontal square norm at most one. -/
def tests (V : ι → GroupLieAlgebra I X) (x y : X) :=
  {r : ℝ | ∃ f : X → ℝ, ContMDiff I 𝓘(ℝ,ℝ) ∞ f ∧
    (∀ w, horizontalPair V f f w ≤ 1) ∧ r = f x - f y}

/-- The supremum of differences of horizontally unit-Lipschitz test functions. -/
def dual (V : ι → GroupLieAlgebra I X) (x y : X) := sSup (tests V x y)

/-- Only finite travel times from the identity are required. -/
def Reachable (V : ι → GroupLieAlgebra I X) : Prop :=
  ∀ x, ∃ r, Travel V 1 x r

omit [LieGroup I ∞ X] in
theorem test_zero (V : ι → GroupLieAlgebra I X) (x y : X) : 0 ∈ tests V x y :=
  ⟨0,contMDiff_const,fun _ => by simp [horizontalPair,horizontal,mvfderiv_zero],by simp⟩

namespace Reachable
variable (h : Reachable V)
include h

theorem finite (x y : X) : ∃ r, Travel V x y r := by
  obtain ⟨r,p⟩ := h (x⁻¹ * y)
  exact ⟨r,by simpa using p.shift x⟩

theorem lub (x y : X) : IsLUB (tests V x y) (dual V x y) := by
  obtain ⟨r,p⟩ := h.finite x y
  refine isLUB_csSup ⟨_,test_zero V x y⟩ ?_
  refine ⟨r,?_⟩
  rintro _ ⟨f,c,b,rfl⟩
  exact (le_abs_self _).trans (p.bound c b)

theorem nonneg (x y : X) : 0 ≤ dual V x y := (h.lub x y).1 (test_zero V x y)

theorem self (x : X) : dual V x x = 0 := by
  apply le_antisymm _ (h.nonneg x x)
  apply (h.lub x x).2
  rintro _ ⟨f,_,_,rfl⟩
  simp

theorem triangle (x y z : X) : dual V x z ≤ dual V x y + dual V y z := by
  apply (h.lub x z).2
  rintro _ ⟨f,c,b,rfl⟩
  rw [← sub_add_sub_cancel (f x) (f y) (f z)]
  exact add_le_add ((h.lub x y).1 ⟨f,c,b,rfl⟩) ((h.lub y z).1 ⟨f,c,b,rfl⟩)

theorem symm (x y : X) : dual V x y = dual V y x := by
  have l (u w : X) : dual V u w ≤ dual V w u := by
    apply (h.lub u w).2
    rintro _ ⟨f,c,b,rfl⟩
    apply (h.lub w u).1
    refine ⟨(-1:ℝ) • f,contMDiff_const.mul c,fun z => ?_,by simp;ring⟩
    rw [pair_scale V c]
    simpa using b z
  exact le_antisymm (l x y) (l y x)

theorem left (z x y : X) : dual V (z*x) (z*y) = dual V x y := by
  have l (z x y : X) : dual V (z*x) (z*y) ≤ dual V x y := by
    apply (h.lub _ _).2
    rintro _ ⟨f,c,b,rfl⟩
    apply (h.lub x y).1
    refine ⟨f ∘ (z * ·),c.comp contMDiff_mul_left,fun u => ?_,rfl⟩
    simpa only [horizontalPair,horizontal_shift _ c] using b (z*u)
  exact le_antisymm (l z x y) (by simpa using l z⁻¹ (z*x) (z*y))

theorem closed (x : X) (r : ℝ) : IsClosed {y | dual V x y ≤ r} := by
  have e : {y | dual V x y ≤ r} = {y | ∀ f : X → ℝ, ContMDiff I 𝓘(ℝ,ℝ) ∞ f →
      (∀ w, horizontalPair V f f w ≤ 1) → f x - f y ≤ r} := by
    ext y
    constructor
    · exact fun i f c b => ((h.lub x y).1 ⟨f,c,b,rfl⟩).trans i
    · intro i
      apply (h.lub x y).2
      rintro _ ⟨f,c,b,rfl⟩
      exact i f c b
  rw [e]
  simp only [ofPred_forall]
  exact isClosed_iInter fun f => isClosed_iInter fun c => isClosed_iInter fun _ =>
    isClosed_le (continuous_const.sub c.continuous) continuous_const

end Reachable
end Horizontal
end
end LiYau
