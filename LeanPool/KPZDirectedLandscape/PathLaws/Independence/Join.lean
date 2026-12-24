/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.GaussianAnalysis.Probability.IndependenceJoin

/-!
# Independence and joins of sigma-algebras

Intersections of events from two sigma-algebras form a pi-system generating their join.
This gives a criterion for adjoining one independent sigma-algebra to another.
-/

@[expose] public section

namespace PathLaws

open MeasureTheory ProbabilityTheory

/-- If the first sigma-algebra is independent of the join of the other two,
and the second and third are independent, then the join of the first two
is independent of the third. The compatibility name used in [BI-4.1] and [BI-7.4]. -/
theorem indep_sup_of_indep_sup_of_indep {Ω : Type*} {m₁ m₂ m₃ : MeasurableSpace Ω}
    [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h₁ : m₁ ≤ mΩ)
    (h₂ : m₂ ≤ mΩ) (h₃ : m₃ ≤ mΩ) (h₁₂₃ : Indep m₁ (m₂ ⊔ m₃) P) (h₂₃ : Indep m₂ m₃ P) :
    Indep (m₁ ⊔ m₂) m₃ P :=
  ProbabilityTheory.indep_sup_of_indep_sup_of_indep P h₁ h₂ h₃ h₁₂₃ h₂₃

end PathLaws

end
