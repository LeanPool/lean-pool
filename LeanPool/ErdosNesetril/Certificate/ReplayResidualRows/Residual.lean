/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module
public import LeanPool.ErdosNesetril.Certificate.ReplayResidualRows.DegreeWindow10Part0000
public import LeanPool.ErdosNesetril.Certificate.ReplayResidualRows.AssemblyComposed

/-! Check a stage of collecting the remaining coefficients of the loss certificate. -/

@[expose] public section
noncomputable section

section
namespace EN.Certificate.ReplayResidualRows.Residual



universe u

/-- The ordered weighted pattern rows for this part of the replay. -/
abbrev rows := EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000.rows

private theorem nonzeroLengthOfCounts (terms : ReplayTerms) (total zeros remaining : ℕ)
    (count : terms.length = total)
    (zeroCount : (terms.countP fun row => row.2 == 0) = zeros)
    (remainingCount : total - zeros = remaining) :
    (nonzeroReplayRows terms).length = remaining := by
  rw [nonzeroReplayRows_length, count, zeroCount, remainingCount]

theorem mainInequality : MainInequality.{u} := by
  exact EN.Certificate.ReplayResidualRows.AssemblyComposed.mainInequality_of_sparseResidual rows
    EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000.checked
    (ReplayCanonicalSupport.of_eq (rows :=
      EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000.source) (other := rows)
      EN.Certificate.ReplayResidualRows.AssemblyComposed.source_canonical
        EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000.checked)
    (nonzeroReplayRows_nodup rows
      (replayKeysDescending_nodup (rows.map Prod.fst)
        EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000.sorted))
    (nonzeroLengthOfCounts rows 47903 259 47644
      EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000.count
        EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000.zeroCount (by decide))
    (nonzeroReplayRows_signs rows EN.Certificate.ReplayResidualRows.DegreeWindow10Part0000.signs)

end EN.Certificate.ReplayResidualRows.Residual
end
