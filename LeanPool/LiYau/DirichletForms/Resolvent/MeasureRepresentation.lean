/-
Copyright (c) 2026 Yuka Ota. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuka Ota
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.DirichletForms.Resolvent.Markov
public import LeanPool.LiYau.DirichletForms.Operator.MeasureRepresentation

/-! # Product measure for the scaled resolvent on LCCB spaces -/

@[expose] public section

namespace DirichletForms.SymmetricForm

open MeasureTheory
open scoped CompactlySupported

variable {X : Type*} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
  [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  (μ : Measure X) [μ.Regular]
variable (E : SymmetricForm (Lp ℝ 2 μ)) (α : ℝ) [Fact (0 < α)]

/-- Product measure representing the scaled resolvent on separated tests. -/
noncomputable def resolventMeasure (hc : E.IsClosed) (hm : E.IsUnitMarkovian μ) :
    Measure (X × X) :=
  operatorMeasure μ (E.scaledResolventMap α hc) (E.scaledResolventMap_isSubMarkov μ α hc hm)

instance resolventMeasure_regular (hc : E.IsClosed) (hm : E.IsUnitMarkovian μ) :
    (E.resolventMeasure μ α hc hm).Regular := by
  unfold resolventMeasure
  infer_instance

theorem integral_resolventMeasure_tensor (hc : E.IsClosed) (hm : E.IsUnitMarkovian μ)
    (f g : C_c(X, ℝ)) :
    (∫ z : X × X, f z.1 * g z.2 ∂E.resolventMeasure μ α hc hm) =
      inner ℝ (ccToL2 μ f) (E.scaledResolventMap α hc (ccToL2 μ g)) :=
  integral_operatorMeasure_tensor μ _ _ f g

end DirichletForms.SymmetricForm
