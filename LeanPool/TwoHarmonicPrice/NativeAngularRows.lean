/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.TwoHarmonicPrice.NativePeriodicNoise

/-! # Native Angular Rows -/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Finset Set
open scoped NNReal ENNReal MeasureTheory Topology InnerProductSpace

namespace C201.AppendixB.Path
namespace Bridge

variable {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
  {F : Filtration ℝ≥0 mΩ}

namespace Circle
variable {d : ℕ} {p : State d} {D : Fields p} {s : NativeCurrentSign} {X : Field Ω (Fin d)}

/-- Selects the sine or cosine component of the coordinate circle embedding. -/
def unit (p : State d) (a : Dir d) (x : State d) :=
  if a.2 then Real.sin (z p a.1 x) else Real.cos (z p a.1 x)

/-- Chooses the unit-vector or tangent-vector component of the circle embedding. -/
def weight (p : State d) (r : Bool) (a : Dir d) (x : State d) :=
  if r then unit p a x else tangent p a x

/-- Evaluates the angular weights along the process in the selected coordinate. -/
def row (X : Field Ω (Fin d)) (p : State d) (r : Bool) (i : Fin d) : Field Ω (Dir d) :=
  fun t ω a => if i = a.1 then weight p r a (X t ω) else 0

theorem wc (p : State d) (r : Bool) (a : Dir d) : Continuous (weight p r a) := by
  unfold weight
  split
  · unfold unit z
    rcases a with ⟨i, _ | _⟩
    · simp only [Bool.false_eq_true, ↓reduceIte]
      fun_prop
    · simp only [↓reduceIte]
      fun_prop
  · exact (pt p a).continuous

omit [IsFiniteMeasure P] in
theorem Periodic.reg (u : Periodic F P X D s) (r : Bool) (i : Fin d) :
    Regular F (row X p r i) := by
  refine ⟨?_, ?_, 1, zero_le_one, ?_⟩
  · intro t a
    simp only [row]
    split
    · exact ((wc p r a).measurable.comp (u.ad t)).stronglyMeasurable
    · exact stronglyMeasurable_const
  · intro ω a
    simp only [row]
    split
    · exact (wc p r a).comp (u.cont ω)
    · exact continuous_const
  · intro t ω a
    unfold row weight unit
    split
    · split
      · split
        · exact Real.abs_sin_le_one _
        · exact Real.abs_cos_le_one _
      · exact tang_le _ _ _
    · simp

theorem evaluate (p : State d) (r : Bool) (i : Fin d) (x : State d) (g : Dir d → ℝ) :
    (∑ a : Dir d, (if i = a.1 then weight p r a x else 0) * g a) =
      weight p r (i, true) x * g (i, true) + weight p r (i, false) x * g (i, false) :=
  by simp [Fintype.sum_prod_type, ite_mul, sum_add_distrib]

theorem row_cov (X : Field Ω (Fin d)) (D : Fields p) (i j : Fin d) :
    pairField (row X p false i) (contract (A X D) (row X p false j)) =
      entry (covAt X D) i j := by
  funext t ω
  simp only [pairField, contract, row, evaluate]
  simp only [weight, tangent, A, entry, covAt, tensor, Matrix.of_apply, Bool.false_eq_true,
    ite_false, ite_true]
  have he : D.M (X t ω) j i = D.M (X t ω) i j := by
    simpa using congrArg (fun A => A i j) (D.mp (X t ω)).isHermitian.eq
  rw [he]
  linear_combination
    (D.M (X t ω) i j * (Real.cos (z p i (X t ω)) ^ 2 + Real.sin (z p i (X t ω)) ^ 2)) *
        Real.sin_sq_add_cos_sq (z p j (X t ω)) +
      D.M (X t ω) i j * Real.sin_sq_add_cos_sq (z p i (X t ω))

theorem row_drift (X : Field Ω (Fin d)) (D : Fields p) (s : NativeCurrentSign) (i : Fin d) :
    (fun t ω => ∑ a, row X p false i t ω a * B X D s a t ω) = driftPath X (D.drift s) i := by
  funext t ω
  simp only [row, evaluate]
  simp only [weight, tangent, B, driftPath, drift, second, Bool.false_eq_true, ite_false,
    ite_true]
  linear_combination D.drift s (X t ω) i * Real.sin_sq_add_cos_sq (z p i (X t ω))

theorem row_chord (p : State d) (i : Fin d) (x v : State d) (r : Bool) :
    (∑ a : Dir d, (if i = a.1 then weight p r a x else 0) * (y p a v - y p a x)) =
      (if r then Real.cos (z p i v - z p i x) - 1 else Real.sin (z p i v - z p i x)) /
        w p i := by
  rw [evaluate]
  cases r <;> simp [weight, unit, tangent, y, Real.sin_sub, Real.cos_sub, div_eq_mul_inv]
  · ring
  · linear_combination -(w p i)⁻¹ * Real.sin_sq_add_cos_sq (z p i x)

end Circle
end Bridge
end C201.AppendixB.Path
