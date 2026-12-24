/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Symbol.Subcaloric

/-! # Bounds for the curvature quantity on positive-time windows -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric Real
open scoped Manifold ContDiff
namespace LiYau
noncomputable section
open VectorForm
variable {E H X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
namespace DiffusionSymbol
variable {f g : X → ℝ} {x : X} (A : DiffusionSymbol I X)

open Curvature Curvature.Calculus
variable (Z : DiffusionSymbol I X) {u : ℝ → X → ℝ} {a b t R N c ρ κ : ℝ}

/-- Uniform bounds away from time zero, as needed for comparison. -/
def Controlled (u : ℝ → X → ℝ) :=
  ∀ a t : ℝ, 0 < a → a < t → ∃ M : ℝ, ∀ r ∈ Icc a t, ∀ x,
    |u r x| ≤ M ∧ |A.pair (log ∘ u r) (log ∘ u r) x| ≤ M ∧
    |Z.pair (log ∘ u r) (log ∘ u r) x| ≤ M ∧
    |timeD (fun z => log ∘ u z) r x| ≤ M

omit [IsManifold I ∞ X] in
theorem coefficient_bound (a t b N R c M : ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ r ∈ Icc a t, ∀ w y z v : ℝ,
      |w| ≤ M → |y| ≤ M → |z| ≤ M → |v| ≤ M →
      w * ((r-a)^2 * y + c*(r-a)^3 * z + -timeWeight b R (r-a) * v - loss b N R (r-a)) ≤ B := by
  let G := fun u : ℝ × ℝ × ℝ × ℝ × ℝ =>
    u.2.1 * ((u.1-a)^2 * u.2.2.1 + c*(u.1-a)^3 * u.2.2.2.1 +
      -timeWeight b R (u.1-a) * u.2.2.2.2 - loss b N R (u.1-a))
  have C : Continuous G := by unfold G timeWeight loss; fun_prop
  have k := isCompact_Icc (a:=-M) (b:=M)
  obtain ⟨B,h⟩ := ((isCompact_Icc (a := a) (b := t)).prod
    (k.prod (k.prod (k.prod k)))).exists_bound_of_continuousOn C.continuousOn
  refine ⟨|B|,abs_nonneg _,fun r hr w y z v hw hy hz hv => ?_⟩
  exact (le_abs_self _).trans ((h (r,w,y,z,v) ⟨hr,abs_le.mp hw,abs_le.mp hy,
    abs_le.mp hz,abs_le.mp hv⟩).trans (le_abs_self _))

end DiffusionSymbol
end
end LiYau
