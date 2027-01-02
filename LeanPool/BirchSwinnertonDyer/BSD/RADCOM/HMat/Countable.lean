/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.HMat.Defs
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.ST.QField

/-! # Countability of matrices with entries in a countable field -/

public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM
open scoped Quaternion

instance : Countable qRat :=
  (Set.countable_range (fun q : ℚ => (q : ℍ))).to_subtype

variable {ι κ : Type} [Countable ι] [Countable κ] {S : Type} [SetLike S ℍ]

theorem QMat.countable_entriesIn (s : S) [Countable s] :
    {A : QMat ι κ | A.EntriesIn s}.Countable := by
  let X (t : Finset ι) (u : Finset κ) := {A : QMat ι κ | A.EntriesIn s ∧ A.Rows t ∧ A.Cols u}
  have h (t u) : (X t u).Countable := by
    let f : X t u → (t → u → s) :=
      fun A i j => ⟨A.val i j, A.property.1 i j⟩
    apply Set.countable_coe_iff.mp
    apply Function.Injective.countable (f := f)
    intro A B e
    apply Subtype.ext
    ext i j : 1
    by_cases hi : i ∈ t
    · by_cases hj : j ∈ u
      · exact congrArg Subtype.val (congrFun (congrFun e ⟨i, hi⟩) ⟨j, hj⟩)
      · have z (C : X t u) : C.val i j = 0 := Classical.byContradiction fun hz =>
            hj (C.property.2.2 hz)
        rw [z, z]
    · have z (C : X t u) : C.val i j = 0 := Classical.byContradiction fun hz =>
          hi (C.property.2.1 hz)
      rw [z, z]
  refine (Set.countable_iUnion fun t => Set.countable_iUnion (h t)).mono ?_
  intro A hA
  obtain ⟨t, ht⟩ := A.exists_rows
  obtain ⟨u, hu⟩ := A.exists_cols
  exact Set.mem_iUnion₂.mpr ⟨t, u, hA, ht, hu⟩

theorem HMat.countable_entriesIn (s : S) [Countable s] :
    {A : HMat ι | A.EntriesIn s}.Countable :=
  (QMat.countable_entriesIn s).preimage mat_injective

end OAI.NumberTheory.BSD.RADCOM
