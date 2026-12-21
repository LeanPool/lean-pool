/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import Mathlib.Probability.Independence.Basic

/-! # Independence after adjoining an independent sigma-algebra -/

@[expose] public section

namespace ProbabilityTheory

open MeasureTheory

/-- If one sigma-algebra is independent of the join of two others, and those
two are independent, adjoining the first to the second preserves independence
from the third. This is the auxiliary-randomness join step in BI-5.1. -/
theorem indep_sup_of_indep_sup_of_indep {Ω : Type*} {m₁ m₂ m₃ : MeasurableSpace Ω}
    [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h₁ : m₁ ≤ mΩ)
    (h₂ : m₂ ≤ mΩ) (h₃ : m₃ ≤ mΩ) (h₁₂₃ : Indep m₁ (m₂ ⊔ m₃) P) (h₂₃ : Indep m₂ m₃ P) :
    Indep (m₁ ⊔ m₂) m₃ P := by
  -- The π-system of intersections `A ∩ B`, `A ∈ m₁`, `B ∈ m₂`.
  let p : Set (Set Ω) :=
    {s | ∃ A B, MeasurableSet[m₁] A ∧ MeasurableSet[m₂] B ∧ s = A ∩ B}
  have hp : IsPiSystem p := by
    rintro s ⟨A, B, hA, hB, rfl⟩ s' ⟨A', B', hA', hB', rfl⟩ _
    refine ⟨A ∩ A', B ∩ B', hA.inter hA', hB.inter hB', ?_⟩
    ext ω
    simp only [Set.mem_inter_iff]
    tauto
  have hgen : m₁ ⊔ m₂ = MeasurableSpace.generateFrom p := by
    apply le_antisymm
    · refine sup_le (fun A hA => ?_) (fun B hB => ?_)
      · exact MeasurableSpace.measurableSet_generateFrom
          ⟨A, Set.univ, hA, @MeasurableSet.univ Ω m₂, (Set.inter_univ A).symm⟩
      · exact MeasurableSpace.measurableSet_generateFrom
          ⟨Set.univ, B, @MeasurableSet.univ Ω m₁, hB, (Set.univ_inter B).symm⟩
    · refine MeasurableSpace.generateFrom_le ?_
      rintro s ⟨A, B, hA, hB, rfl⟩
      exact MeasurableSet.inter (m := m₁ ⊔ m₂) (le_sup_left (a := m₁) A hA)
        (le_sup_right (b := m₂) B hB)
  rw [Indep_iff] at h₁₂₃ h₂₃
  refine IndepSets.indep (sup_le h₁ h₂) h₃ hp
    (@MeasurableSpace.isPiSystem_measurableSet Ω m₃) hgen
    (@MeasurableSpace.generateFrom_measurableSet Ω m₃).symm ?_
  rw [IndepSets_iff]
  rintro s C ⟨A, B, hA, hB, rfl⟩ hC
  have hBC : MeasurableSet[m₂ ⊔ m₃] (B ∩ C) :=
    MeasurableSet.inter (m := m₂ ⊔ m₃) (le_sup_left (a := m₂) B hB)
      (le_sup_right (b := m₃) C hC)
  have hB' : MeasurableSet[m₂ ⊔ m₃] B := le_sup_left (a := m₂) B hB
  rw [Set.inter_assoc, h₁₂₃ A (B ∩ C) hA hBC, h₂₃ B C hB hC, h₁₂₃ A B hA hB', mul_assoc]

end ProbabilityTheory
end
