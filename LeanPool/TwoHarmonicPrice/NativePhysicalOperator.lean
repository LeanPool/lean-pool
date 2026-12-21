/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.TwoHarmonicPrice.NativePhysicalCoordinates

/-! # Native Physical Operator -/

@[expose] public section

noncomputable section

open MeasureTheory Measure ProbabilityTheory Set Filter Metric
open scoped NNReal ENNReal BoundedContinuousFunction Topology ContDiff ComplexConjugate

namespace C201.AppendixB.Selector.Common.Restart
open _root_.C201.AppendixB.Selector.Cells
open _root_.C201.AppendixB.Path
open scoped unitInterval

namespace Actual

open _root_.C201.AppendixB.Path.Bridge
variable {ι : Type} [Fintype ι] [Nonempty ι] (R : Recipe ι)

/-- Pulls a real test back to the cover and regards its values as complex numbers. -/
def cf (f : State 3 → ℝ) (x : CoverPt) : ℂ :=
  f (vec x)
theorem axis (x : CoverPt) (i : Fin 3) (t : ℝ) :
    vec (x + t • basis (ix i)) = vec x + t • (Pi.single i 1 : State 3) := by
  rw [vadd]
  congr 1
  funext j
  fin_cases i <;> fin_cases j <;> simp [ix, basis, vec]

theorem par {f : State 3 → ℝ} (a : Differentiable ℝ f) (i : Fin 3) :
    partialC (ix i) (cf f) = cf (partialAt i f) := by
  funext x
  have d :
    HasDerivAt (fun t : ℝ => vec x + t • (Pi.single i 1 : State 3)) (Pi.single i 1) 0 := by
    simpa using
      (((hasDerivAt_id' (0 : ℝ)).smul_const (Pi.single i 1 : State 3)).const_add (vec x))
  have u :=
    (a (vec x + (0 : ℝ) • (Pi.single i 1 : State 3))).hasFDerivAt.comp_hasDerivAt (0 : ℝ) d
  simp only [partialC, cf, axis]
  simpa [partialAt, Function.comp_def] using u.ofReal_comp.deriv

theorem op_eq {f : State 3 → ℝ} (a : ContDiff ℝ ∞ f) (x : CoverPt) :
    operator R (cf f) x =
      cf (generator (fields R).ρ (fields R).M (fields R).v .forward f) x := by
  have d (i j : Fin 3) :
    Differentiable ℝ (fun y => ((fields R).ρ y * (fields R).M y i j) * partialAt j f y) :=
    (((fields R).rc.mul ((fields R).mc i j)).mul
          ((a.fderiv_right (by simp : (2 : WithTop ℕ∞) + 1 ≤ ↑(⊤ : ℕ∞))).clm_apply
            contDiff_const)).differentiable
      (by norm_num)
  have term1 (i j : Fin 3) :
    partialC (ix i)
        (fun z =>
          ((R.S.density z * R.S.mobility z (ix i) (ix j) : ℝ) : ℂ) * partialC (ix j) (cf f) z)
        x =
      (partialAt i (fun y => ((fields R).ρ y * (fields R).M y i j) * partialAt j f y)
          (vec x) :
        ℂ) := by
    rw [par (a.differentiable (by simp))]
    change _ = cf _ x
    rw [← par (d i j)]
    unfold cf
    simp only [fields, uv, Matrix.submatrix_apply, Complex.ofReal_mul]
  have term2 (j : Fin 3) :
    (R.S.current x (ix j) : ℂ) * partialC (ix j) (cf f) x =
      ((fields R).v (vec x) j * partialAt j f (vec x) : ℝ) := by
    rw [par (a.differentiable (by simp))]
    simp only [cf, fields, uv, Complex.ofReal_mul]
  rw [operator, ← ix.sum_comp, ←
    ix.sum_comp (fun j => (R.S.current x j : ℂ) * partialC j (cf f) x)]
  simp_rw [term2]
  conv_lhs => arg 1; arg 2; arg 2; ext i; rw [← ix.sum_comp]
  simp_rw [term1]
  rw [Finset.sum_comm]
  simp only [cf, generator, show NativeCurrentSign.forward.value = 1 from rfl, one_mul,
    Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_sum,
    show (fields R).ρ (vec x) = R.S.density x by simp [fields]]

end Actual
end C201.AppendixB.Selector.Common.Restart
