/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.WeightedClockIdentifiability.ObservationSeparation
public import LeanPool.WeightedClockIdentifiability.TwoPortForests

/-!
# C109 DRE20: the first real competitor quadratic from observations and transfer

`ObservationSeparation.table_extract` supplies exact data-derived diagonals,
minors and products for any real competitor satisfying the literal two-amplitude
observation equations. `TwoPortForests.transfer` is the exact selected numerator
matrix produced by `TwoPortPhysical.actual_numerator_factor` from an arbitrary
finite physical generator. The latter boundary is stated as an explicit matrix
equality here so this module depends only on the two small accepted sources.
-/

@[expose] public section

namespace C109DRE20.PhysicalQx

open Polynomial
open CXS6106n.ObservationSeparation CXS6106n.TwoPortForests

noncomputable section

private theorem transfer_incidence0 (r : Rates ℝ) (T : Matrix (Fin 3) (Fin 3) ℝ) :
    transfer r T 0 2 = transfer r T 0 1 - transfer r T 0 0 := by
  simp only [transfer_apply, Fin.sum_univ_succ]
  simp [rateRows, incidence]
  ring

private theorem transfer_incidence1 (r : Rates ℝ) (T : Matrix (Fin 3) (Fin 3) ℝ) :
    transfer r T 1 2 = transfer r T 1 1 - transfer r T 1 0 := by
  simp only [transfer_apply, Fin.sum_univ_succ]
  simp [rateRows, incidence]
  ring

private theorem transfer_row2_weighted (r : Rates ℝ) (T : Matrix (Fin 3) (Fin 3) ℝ)
    (j : Fin 5) :
    r.s1 * r.s2 * transfer r T 2 j =
      -(r.k12 * r.s2) * transfer r T 0 j +
        (r.k21 * r.s1) * transfer r T 1 j := by
  fin_cases j <;>
    simp only [transfer_apply, Fin.sum_univ_succ] <;>
    simp [rateRows, incidence] <;>
    ring

private theorem transfer_minor01 (r : Rates ℝ) (T : Matrix (Fin 3) (Fin 3) ℝ) :
    principalMinor₂ (transfer r T) 0 1 = r.s1 * r.s2 * green12 T := by
  unfold principalMinor₂ green12
  simp only [Matrix.det_fin_two, Matrix.submatrix_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  simp only [transfer_apply, Fin.sum_univ_succ]
  simp [rateRows, incidence]
  ring

private theorem transfer_minor02 (r : Rates ℝ) (T : Matrix (Fin 3) (Fin 3) ℝ) :
    principalMinor₂ (transfer r T) 0 2 = r.s1 * r.k21 * green12 T := by
  rw [← beta02_factor]
  simp [principalMinor₂, beta02, block2, Matrix.det_fin_two, Matrix.submatrix]

private theorem transfer_minor12 (r : Rates ℝ) (T : Matrix (Fin 3) (Fin 3) ℝ) :
    principalMinor₂ (transfer r T) 1 2 = r.s2 * r.k12 * green12 T := by
  rw [← beta12_factor]
  simp [principalMinor₂, beta12, block2, Matrix.det_fin_two, Matrix.submatrix]

/-- The extracted diagonal entry of `B`. -/
def qxDataD (data : ObservationTable (Fin 5)) (i : Fin 5) : ℝ :=
  extractedDiagonalB data i

/-- The extracted product of the two opposite off-diagonal entries of `B`. -/
def qxDataP (data : ObservationTable (Fin 5)) (i j : Fin 5) : ℝ :=
  extractedProductB data i j

/-- The ratio of the extracted `(1, 2)` and `(0, 1)` principal minors of `B`. -/
def qxDataA (data : ObservationTable (Fin 5)) : ℝ :=
  extractedMinorB data 1 2 / extractedMinorB data 0 1

/-- The ratio of the extracted `(0, 2)` and `(0, 1)` principal minors of `B`. -/
def qxDataB (data : ObservationTable (Fin 5)) : ℝ :=
  extractedMinorB data 0 2 / extractedMinorB data 0 1

/-- The DRE20 `Qx` polynomial is built only from the extracted observed table. -/
def Qx (data : ObservationTable (Fin 5)) : Polynomial ℝ :=
  C (qxDataA data) * X ^ 2 -
    C (qxDataA data * qxDataD data 0 + qxDataB data * qxDataD data 1 - qxDataD data 2) * X +
      C (qxDataB data * qxDataP data 0 1)

/-- For any real selected transfer matrix matching the observed singleton/pair
readings, the physical coordinate `x=B₀₁` satisfies the literal data polynomial
`Qx`. The measured nonzero product guards the only coordinate division;
positivity of the selected Green minor guards the two data-ratio divisions. -/
theorem competitor_Qx_of_observations_and_transfer
    (allowed : Fin 5 → Fin 5 → Prop)
    (data : ObservationTable (Fin 5)) (A B : Matrix (Fin 5) (Fin 5) ℝ)
    (r : Rates ℝ) (T : Matrix (Fin 3) (Fin 3) ℝ)
    (hvalid : ValidTable allowed data A B)
    (hflat : NonflatTable allowed data)
    (h01 : allowed 0 1) (h02 : allowed 0 2) (h12 : allowed 1 2)
    (hB : B = transfer r T)
    (hs1 : 0 < r.s1) (hs2 : 0 < r.s2)
    (hk12 : 0 < r.k12) (hk21 : 0 < r.k21)
    (hgreen : 0 < green12 T)
    (hp01 : qxDataP data 0 1 ≠ 0) :
    0 < qxDataA data ∧ 0 < qxDataB data ∧ B 0 1 ≠ 0 ∧ (Qx data).eval (B 0 1) = 0 := by
  have hExtract := table_extract allowed data A B hvalid hflat
  have hd0 : B 0 0 = qxDataD data 0 := (hExtract.1 0).2
  have hd1 : B 1 1 = qxDataD data 1 := (hExtract.1 1).2
  have hd2 : B 2 2 = qxDataD data 2 := (hExtract.1 2).2
  have hpair01 := hExtract.2 0 1 h01
  have hpair02 := hExtract.2 0 2 h02
  have hpair12 := hExtract.2 1 2 h12
  have hp : B 0 1 * B 1 0 = qxDataP data 0 1 := hpair01.2.2.2
  have hm01 : extractedMinorB data 0 1 = r.s1 * r.s2 * green12 T := by
    rw [← hpair01.2.1, hB, transfer_minor01]
  have hm02 : extractedMinorB data 0 2 = r.s1 * r.k21 * green12 T := by
    rw [← hpair02.2.1, hB, transfer_minor02]
  have hm12 : extractedMinorB data 1 2 = r.s2 * r.k12 * green12 T := by
    rw [← hpair12.2.1, hB, transfer_minor12]
  have hs1ne : r.s1 ≠ 0 := ne_of_gt hs1
  have hs2ne : r.s2 ≠ 0 := ne_of_gt hs2
  have hgne : green12 T ≠ 0 := ne_of_gt hgreen
  have ha : qxDataA data = r.k12 / r.s1 := by
    simp only [qxDataA, hm01, hm12]
    field_simp
  have hb : qxDataB data = r.k21 / r.s2 := by
    simp only [qxDataB, hm01, hm02]
    field_simp
  have hapos : 0 < qxDataA data := by rw [ha]; exact div_pos hk12 hs1
  have hbpos : 0 < qxDataB data := by rw [hb]; exact div_pos hk21 hs2
  have hxne : B 0 1 ≠ 0 := by
    intro hx
    apply hp01
    rw [← hp, hx]
    ring
  have hinc0 : B 0 2 = B 0 1 - B 0 0 := by
    rw [hB]
    exact transfer_incidence0 r T
  have hinc1 : B 1 2 = B 1 1 - B 1 0 := by
    rw [hB]
    exact transfer_incidence1 r T
  have hrow : r.s1 * r.s2 * B 2 2 =
      -(r.k12 * r.s2) * B 0 2 + (r.k21 * r.s1) * B 1 2 := by
    rw [hB]
    exact transfer_row2_weighted r T 2
  have hscalar : qxDataA data * (B 0 1)^2 -
      (qxDataA data * qxDataD data 0 + qxDataB data * qxDataD data 1 - qxDataD data 2) *
        B 0 1 + qxDataB data * qxDataP data 0 1 = 0 := by
    rw [ha, hb]
    field_simp [hs1ne, hs2ne]
    rw [← hd0, ← hd1, ← hd2, ← hp]
    rw [hinc0, hinc1] at hrow
    linear_combination (B 0 1) * hrow
  refine ⟨hapos, hbpos, hxne, ?_⟩
  simpa only [Qx, eval_add, eval_sub, eval_mul, eval_C, eval_X, eval_pow] using hscalar


end
end C109DRE20.PhysicalQx
