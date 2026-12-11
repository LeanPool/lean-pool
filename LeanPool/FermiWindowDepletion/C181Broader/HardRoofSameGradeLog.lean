/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh contributors
-/
module
public import LeanPool.FermiWindowDepletion.C181Broader.HardRoofSameGradeProduct
public import LeanPool.FermiWindowDepletion.C181Broader.FixedCellMonicLogNorm
import all LeanPool.FermiWindowDepletion.C181Broader.FixedCellMonicLogNorm
import all LeanPool.FermiWindowDepletion.C181Broader.FixedCellLaurentProduct

/-! # Hard Roof Same Grade Log -/

public section
noncomputable section
open Set
open scoped Pointwise
namespace C181Broader

/-- Cross-body, same degree logarithmic hard monic infimum. The three
positive infima are supplied by the original, all-positive-grades physical
floor, before taking logs. No weighted approximation is used. -/
theorem hardRoof_cross_log {d n : ℕ} {F G : Set (Fin d → ℝ)}
    {E : Set (UnitAddTorus (Fin d))} (hE : IsCompact E) (he : E.Nonempty)
    {k j : LaurentModes d}
    (hk : k ∈ fixedCellLaurentGrade F n) (hj : j ∈ fixedCellLaurentGrade G n)
    (hA : 0 < sInf (fixedCellMonicSupValues F E n k))
    (hB : 0 < sInf (fixedCellMonicSupValues G E n j))
    (hC : 0 < sInf (fixedCellMonicSupValues (F + G) E n (k + j))) :
    fixedCellPrintedT (F + G) E n (k + j) ≤ fixedCellPrintedT F E n k + fixedCellPrintedT G E n j
      := by
  let A := fixedCellMonicSupValues F E n k
  let B := fixedCellMonicSupValues G E n j
  let C := fixedCellMonicSupValues (F + G) E n (k + j)
  have nA : A.Nonempty := fixedCell_monic_sup_mem_nonempty hk
  have nB : B.Nonempty := fixedCell_monic_sup_mem_nonempty hj
  have bddS {D : Set (Fin d → ℝ)} {l : ℕ} {i : LaurentModes d} : BddBelow
    (fixedCellMonicSupValues D E l i) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨p, hp, rfl⟩
    obtain ⟨x, hx⟩ := he
    exact (norm_nonneg _).trans
      (le_csSup (hE.image (fixedCellLaurentAt_continuous p).norm).bddAbove ⟨x, hx, rfl⟩)
  have pair (a : ℝ) (ha : a ∈ A) (b : ℝ) (hb : b ∈ B) : sInf C ≤ a * b := by
    obtain ⟨p, hp, rfl⟩ := ha
    obtain ⟨q, hq, rfl⟩ := hb
    obtain ⟨mon, h⟩ := hardRoof_same_grade_product hE he hp hq
    exact (csInf_le bddS ⟨p * q, mon, rfl⟩).trans h
  have AB : sInf C ≤ sInf A * sInf B := by
    have z (a : ℝ) (ha : a ∈ A) : sInf C ≤ a * sInf B := by
      have ap : 0 < a := hA.trans_le (csInf_le bddS ha)
      have vb : sInf C / a ≤ sInf B := le_csInf nB (fun b hb =>
        (div_le_iff₀ ap).2 (by rw [mul_comm b a]; exact pair a ha b hb))
      exact ((div_le_iff₀ ap).1 vb).trans_eq (mul_comm _ _)
    have hh : sInf C / sInf B ≤ sInf A := le_csInf nA (fun a ha => (div_le_iff₀ hB).2 (z a ha))
    exact (div_le_iff₀ hB).1 hh
  have h := Real.log_le_log hC AB
  change Real.log (sInf C) ≤ Real.log (sInf A) + Real.log (sInf B)
  rwa [Real.log_mul hA.ne' hB.ne'] at h

end C181Broader
