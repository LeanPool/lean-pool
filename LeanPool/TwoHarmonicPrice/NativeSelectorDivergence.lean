/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.TwoHarmonicPrice.NativeSelectorQuadraticSymbol

/-! # Native Selector Divergence -/

@[expose] public section

noncomputable section

open MeasureTheory Measure ProbabilityTheory Set Filter Metric
open scoped NNReal ENNReal BoundedContinuousFunction Topology ContDiff

namespace C201.AppendixB.Selector.Common
open SpeedChange.OneSided _root_.C201.AppendixB.Selector.Cells
variable {ι : Type} [Fintype ι]
namespace Restart
open _root_.C201.AppendixB.Path
variable [Nonempty ι] (R : Recipe ι)

open Complex (I)
variable (θ : CellVector →L[ℝ] ℝ) (l : ℝ)

/-- Gives the standard basis vector for a horizontal or selector axis. -/
def basis : Axis → CoverPt :=
  Sum.elim (fun i => (Pi.single i 1, 0)) (fun _ => (0, 1))
/-- Differentiates a complex-valued test along a real coordinate direction. -/
def partialC (i : Axis) (f : CoverPt → ℂ) (x : CoverPt) :=
  deriv (fun t : ℝ => f (x + t • basis i)) 0

/-- The forward divergence-form operator, with ordinary real partial derivatives
on the actual horizontal lift and the added selector axis. -/
def operator (f : CoverPt → ℂ) (x : CoverPt) : ℂ :=
  ((R.S.density x : ℂ))⁻¹ *
      ∑ i,
        ∑ j,
          partialC i
            (fun z => ((R.S.density z * R.S.mobility z i j : ℝ) : ℂ) * partialC j f z) x +
    ∑ j, (R.S.current x j : ℂ) * partialC j f x

theorem flat (i j : Axis) (x : CoverPt) (t : ℝ) :
    R.S.density (x + t • basis i) * R.S.mobility (x + t • basis i) i j =
      R.S.density x * R.S.mobility x i j := by
  simp only [SelectorData.mobility, Matrix.smul_apply, smul_eq_mul, ← mul_assoc,
    mul_inv_cancel₀ (R.S.density_pos _).ne', one_mul]
  cases i <;> cases j <;> simp [basis, selectorBlock]

/-- Evaluates a complex plane wave centered at the given lifted point. -/
def test (o : CoverPt) (x : CoverPt) :=
  Complex.exp (wave θ l (x - o))
theorem diff_test (o x : CoverPt) (i : Axis) :
    HasDerivAt (fun t : ℝ => test θ l o (x + t • basis i)) (test θ l o x * (freq θ l i * I))
      0 := by
  have e :
    (fun t : ℝ => test θ l o (x + t • basis i)) =
      (fun t : ℝ => Complex.exp (wave θ l (x - o) + (t : ℂ) * ((freq θ l i : ℂ) * I))) := by
    funext t
    unfold test wave
    cases i <;> simp [basis, freq] <;> congr 1 <;> ring
  rw [e]
  have d :=
    (((hasDerivAt_id' (0 : ℝ)).ofReal_comp.mul_const ((freq θ l i : ℂ) * I)).const_add
        (wave θ l (x - o))).cexp
  simpa [test] using d

theorem partial_test (o x : CoverPt) (i : Axis) :
    partialC i (test θ l o) x = test θ l o x * (freq θ l i * I) :=
  (diff_test θ l o x i).deriv

theorem term (o x : CoverPt) (i j : Axis) :
    partialC i
        (fun z => ((R.S.density z * R.S.mobility z i j : ℝ) : ℂ) * partialC j (test θ l o) z)
        x =
      -(R.S.density x : ℂ) *
        (test θ l o x * ((R.S.mobility x i j * freq θ l i * freq θ l j : ℝ) : ℂ)) := by
  unfold partialC
  simp only [flat,
    show
        ∀ z,
          deriv (fun t : ℝ => test θ l o (z + t • basis j)) 0 =
            test θ l o z * (freq θ l j * I)
        from fun z => partial_test θ l o z j]
  rw [(((diff_test θ l o x i).mul_const ((freq θ l j : ℂ) * I)).const_mul
        ((R.S.density x * R.S.mobility x i j : ℝ) : ℂ)).deriv]
  push_cast
  ring_nf
  rw [Complex.I_sq]
  ring

theorem operator_test (o x : CoverPt) :
    operator R (test θ l o) x = test θ l o x * phi R θ l (projectPt x) := by
  rw [phi_eq, ← R.lift_v, ← R.lift_M, operator]
  simp_rw [term, partial_test]
  have e := Complex.ofReal_ne_zero.mpr (R.S.density_pos x).ne'
  unfold lin quad
  simp only [Complex.ofReal_sum, Complex.ofReal_mul, ← Finset.mul_sum]
  have a (j : Axis) :
    (R.S.current x j : ℂ) * (test θ l o x * (freq θ l j * I)) =
      (test θ l o x * I) * ((R.S.current x j : ℂ) * freq θ l j) :=
    by ring
  simp_rw [a, ← Finset.mul_sum]
  field_simp
  ring
end Restart
end C201.AppendixB.Selector.Common
