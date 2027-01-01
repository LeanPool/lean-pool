/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module
public import LeanPool.ErdosNesetril.Certificate.ReplayResidualRows.Merge07Part0006DataPage000

/-! Check a stage of collecting the remaining coefficients of the loss certificate. -/

@[expose] public section

section
namespace EN.Certificate.ReplayResidualRows.Merge07Part0006DataTable


/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : EN.Certificate.DataOnlyMerge.ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Merge07Part0006DataPage000.rows ++
      EN.Certificate.ReplayResidualRows.Merge07Part0006DataPage001.rows

theorem prefixLength000 : ([] : EN.Certificate.DataOnlyMerge.ReplayTerms).length = 0 := rfl

theorem prefixLength001 :
    (EN.Certificate.ReplayResidualRows.Merge07Part0006DataPage000.rows).length = 512 :=
    EN.Certificate.ReplayResidualRows.Merge07Part0006DataPage000.rows_length

theorem prefixLength002 : (EN.Certificate.ReplayResidualRows.Merge07Part0006DataPage000.rows ++
      EN.Certificate.ReplayResidualRows.Merge07Part0006DataPage001.rows).length = 996 :=
        EN.Certificate.DataOnlyMerge.appendLength prefixLength001
        EN.Certificate.ReplayResidualRows.Merge07Part0006DataPage001.rows_length

/-- The complete checked pages, in the order used by `rows`. -/
noncomputable def fullPages : List (DataOnlyMerge.FullPage 512) := [
  ⟨Merge07Part0006DataPage000.rows, Merge07Part0006DataPage000.rows_length⟩]

/-- The last page may have fewer rows than the other pages. -/
noncomputable def lastPage : DataOnlyMerge.ReplayTerms := Merge07Part0006DataPage001.rows

/-- Recover the original table from its checked full pages and final page. -/
theorem rows_eq_gather : rows = DataOnlyMerge.gather fullPages lastPage := by
  simp only [rows, DataOnlyMerge.gather, fullPages, lastPage,
    List.foldr_cons, List.foldr_nil]

end EN.Certificate.ReplayResidualRows.Merge07Part0006DataTable
end
