/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Lie.SmoothMetric

/-! # Equality with the smooth dual sub-Riemannian metric -/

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

/-- Dual definition of the horizontal metric, using only smooth functions. -/
def HorizontalMetric (V : ι → GroupLieAlgebra I X) : Prop :=
  ∀ x y : X, IsLUB {r : ℝ | ∃ f : X → ℝ, ContMDiff I 𝓘(ℝ,ℝ) ∞ f ∧
    (∀ w, horizontalPair V f f w ≤ 1) ∧ r = f x - f y} (dist x y)

namespace FormData.IsDirichlet
variable [MeasurableSpace X] [BorelSpace X] {μ : Measure X}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {D : FormData μ F} {h : D.IsDirichlet} {p : ℝ → X → X → ℝ}
  {a b : F}
variable [FiniteDimensional ℝ E] [SecondCountableTopology X] [LocallyCompactSpace X]
  [μ.Regular] [SigmaFinite μ] (d : h.EnergyDominant)
namespace HorizontalForm
variable (B : HorizontalForm D V)
include B
variable [I.Boundaryless] [IsTopologicalGroup X] [μ.IsMulLeftInvariant]
  [μ.IsOpenPosMeasure]

theorem smooth_upper (a : h.Admissible d f) (x y : X) {r : ℝ}
    (l : ∀ g : X → ℝ, ContMDiff I 𝓘(ℝ,ℝ) ∞ g →
      (∀ w, horizontalPair V g g w ≤ 1) → g x - g y ≤ r) :
    f x - f y ≤ r := by
  let M := max |f x| |f y|
  let g := fun z => max (-M) (min (f z) M)
  have i : h.Admissible d g := h.admissible_maximum d (h.admissible_constant d _)
    (h.admissible_minimum d a (h.admissible_constant d _))
  have p : 0 ≤ M := (abs_nonneg _).trans (le_max_left _ _)
  have b (z) : |g z| ≤ M :=
    abs_le.mpr ⟨le_max_left _ _,max_le (by linarith) (min_le_right _ _)⟩
  have e (z) (k : |f z| ≤ M) : g z = f z := by
    unfold g
    rw [min_eq_left (abs_le.mp k).2,max_eq_right (abs_le.mp k).1]
  rw [← e x (le_max_left _ _),← e y (le_max_right _ _)]
  by_contra! j
  obtain ⟨w,u,v,q⟩ := B.smooth_approx d i b x y j
  exact q.not_ge (l w u v)

theorem intrinsic_iff : h.Intrinsic d ↔ HorizontalMetric V := by
  constructor
  · intro a x y
    constructor
    · rintro _ ⟨f,u,q,rfl⟩
      exact (a x y).1 ⟨f,B.smooth_admissible d u q,rfl⟩
    intro r l
    apply (a x y).2
    rintro _ ⟨f,i,rfl⟩
    exact B.smooth_upper d i x y fun g u q => l ⟨g,u,q,rfl⟩
  intro a x y
  constructor
  · rintro _ ⟨f,i,rfl⟩
    exact B.smooth_upper d i x y fun g u q => (a x y).1 ⟨g,u,q,rfl⟩
  intro r l
  apply (a x y).2
  rintro _ ⟨f,u,q,rfl⟩
  exact l ⟨f,B.smooth_admissible d u q,rfl⟩

omit B [FiniteDimensional ℝ E] [I.Boundaryless] in
theorem dominant (B : HorizontalForm D V) (h : D.IsDirichlet) : h.EnergyDominant :=
  (B.left (h:=h)).energyDominant h

theorem intrinsic (h : D.IsDirichlet) (A : HorizontalMetric V) :
    h.Intrinsic (B.dominant h) := (B.intrinsic_iff _).mpr A

end HorizontalForm
end FormData.IsDirichlet
end
end LiYau
