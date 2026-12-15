/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149CompactExtraction

/-! Arbitrary moving-reference input cross entropy: the additive crossed floor
has the same normalized trace coefficient as the clipped CFC generator. This
does not assert a full physical Umegaki input-cost inequality. -/

@[expose] public section

noncomputable section
open Matrix Filter
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Topology

namespace C149.ClippedInputCost
variable {H : Type*} [Fintype H] [DecidableEq H]
open C149.ClippedReference

/-- The reference matrix after adding the scalar exponential floor. -/
def additiveFloor (A : Matrix H H ℂ) (b T : ℝ) : Matrix H H ℂ :=
  A + Real.exp (-b*T) • (1 : Matrix H H ℂ)

/-- The input cross entropy against the additive-floor reference. -/
def inputCross (A C : Matrix H H ℂ) (b T : ℝ) : ℝ :=
  -(Matrix.trace (C * CFC.log (additiveFloor A b T))).re

/-- The coefficient obtained by tracing against the clipped logarithmic generator. -/
def cappedInputCoefficient (A C : Matrix H H ℂ) (b T : ℝ) : ℝ :=
  (Matrix.trace (C * clippedGenerator A b T)).re

omit [Fintype H] in
theorem additive_floor_posDef {A : Matrix H H ℂ} (hA : A.PosSemidef)
    (b T : ℝ) : (additiveFloor A b T).PosDef := by
  exact Matrix.PosDef.posSemidef_add hA (Matrix.PosDef.one.smul (Real.exp_pos _))

theorem clipped_additive_log_bounds {A : Matrix H H ℂ} (hA : A.PosSemidef)
    (b T : ℝ) :
    CFC.log (clippedBlock A b T) ≤ CFC.log (additiveFloor A b T) ∧
    CFC.log (additiveFloor A b T) ≤
      CFC.log (clippedBlock A b T) + Real.log 2 • (1 : Matrix H H ℂ) := by
  have h := clippedBlock_order_comparison hA b T
  have hF := clippedBlock_strictlyPositive hA.isHermitian b T
  have hP := additive_floor_posDef hA b T
  constructor
  · exact CFC.log_le_log h.2.1 hF
  · have hu := CFC.log_le_log h.2.2 hP.isStrictlyPositive
    rw [CFC.log_smul' (clippedBlock A b T) (by norm_num : (0:ℝ)<2) hF] at hu
    simpa only [additiveFloor, Algebra.algebraMap_eq_smul_one, add_comm] using hu

omit [DecidableEq H] in
private lemma trace_mono {B X Y : Matrix H H ℂ} (hB : B.PosSemidef) (hXY : X ≤ Y) :
    (Matrix.trace (B*X)).re ≤ (Matrix.trace (B*Y)).re := by
  have hp := C003B.PositiveTrace.trace_mul_nonneg hB (Matrix.le_iff.mp hXY)
  simpa only [C003B.PositiveTrace.rTr, Matrix.mul_sub, Matrix.trace_sub,
    Complex.sub_re, sub_nonneg] using hp

theorem clipped_additive_cross_bound {A C : Matrix H H ℂ}
    (hA : A.PosSemidef) (hC : C.PosSemidef) {b T : ℝ} (hT : 0 < T) :
    0 ≤ T * cappedInputCoefficient A C b T - inputCross A C b T ∧
    T * cappedInputCoefficient A C b T - inputCross A C b T ≤
      Real.log 2 * (Matrix.trace C).re := by
  obtain ⟨hl,hu⟩ := clipped_additive_log_bounds hA b T
  have htlo := trace_mono hC hl
  have hthi := trace_mono hC hu
  have hlog := clippedGenerator_eq_log hA.isHermitian b T
  have hrewrite : T * cappedInputCoefficient A C b T =
      -(Matrix.trace (C * CFC.log (clippedBlock A b T))).re := by
    unfold cappedInputCoefficient
    rw [hlog]
    simp only [Matrix.mul_smul, Matrix.trace_smul, Complex.smul_re,
      smul_eq_mul]
    field_simp [hT.ne']
  rw [hrewrite]
  unfold inputCross
  simp only [Matrix.mul_add, Matrix.trace_add, Complex.add_re,
    Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul, Complex.smul_re,
    smul_eq_mul] at htlo hthi
  constructor <;> linarith

end C149.ClippedInputCost
