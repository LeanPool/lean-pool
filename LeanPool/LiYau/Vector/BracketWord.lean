/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import Mathlib.Geometry.Manifold.VectorField.LieBracket
public import LeanPool.LiYau.Vector.DilationFamily

/-! # Smooth iterated brackets and pullback under homogeneous dilations -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric Real
open scoped Manifold ContDiff
namespace LiYau
noncomputable section
variable {E H X ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
namespace VectorForm
variable {v : Field I X} [Fintype ι] {V : ι → Field I X}
  {f g : X → ℝ} {x : X}
variable [FiniteDimensional ℝ E]
open VectorField
local instance : IsManifold I (∞ + 1) X := IsManifold.of_le (n:=∞) (by simp)
local instance : IsManifold I (minSmoothness ℝ 2) X := IsManifold.of_le (n:=∞) (by simp)

/-- Words built from generator indices and binary Lie brackets. -/
inductive Word (ι : Type*) where
  | leaf : ι → Word ι
  | bracket : Word ι → Word ι → Word ι

/-- The number of generator occurrences in the word. -/
def Word.length : Word ι → ℕ
  | .leaf _ => 1
  | .bracket u w => u.length + w.length

/-- The Lie bracket of two smooth tangent fields. -/
def lie (v w : Field I X) : Field I X :=
  ⟨mlieBracket I v.val w.val,fun x =>
    (v.property x).mlieBracket_vectorField (w.property x) (by simp)⟩

/-- Evaluate a word as an iterated Lie bracket in the given fields. -/
def Word.eval (V : ι → Field I X) : Word ι → Field I X
  | .leaf i => V i
  | .bracket u w => lie (u.eval V) (w.eval V)

omit [Fintype ι] [FiniteDimensional ℝ E] in
theorem Scales.pull {F : X ≃ₜ X} {a : ℝ} (h : Scales V F a) (p : 0 < a)
    (s : ContMDiff I I ∞ F.symm) (i : ι) :
    mpullback I I F (V i).val = a⁻¹ • (V i).val := by
  funext y
  let G : Diffeomorph I I X X ∞ := ⟨F.toEquiv,h.smooth,s⟩
  have b : (mfderiv I I F y).IsInvertible := G.isInvertible_mfderiv (by simp)
  rw [mpullback_apply,b.inverse_apply_eq,Pi.smul_apply,map_smul,h.push,inv_smul_smul₀ p.ne']

omit [Fintype ι] in
theorem Scales.word {F : X ≃ₜ X} {a : ℝ} (h : Scales V F a) (p : 0 < a)
    (s : ContMDiff I I ∞ F.symm) (w : Word ι) :
    mpullback I I F (w.eval V).val = (a⁻¹)^w.length • (w.eval V).val := by
  induction w with
  | leaf i => simpa [Word.eval,Word.length] using h.pull p s i
  | bracket u w i j =>
    funext y
    simp only [Word.eval,Word.length,lie,pow_add,Pi.smul_apply]
    have b := (u.eval V).property
    have d := (w.eval V).property
    rw [mpullback_mlieBracket (f:=F) (x₀:=y)
      ((b _).mdifferentiableAt (by simp)) ((d _).mdifferentiableAt (by simp))
      (h.smooth y) (by simp),i,j,
      mlieBracket_const_smul_left ((b _).mdifferentiableAt (by simp)),
      mlieBracket_const_smul_right ((d _).mdifferentiableAt (by simp)),mul_smul]

end VectorForm
end
end LiYau
