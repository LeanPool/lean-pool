/-
Copyright (c) 2026 Yuka Ota. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuka Ota
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.DirichletForms.Resolvent.MeasureRepresentation
public import LeanPool.LiYau.DirichletForms.Resolvent.Approximation
public import LeanPool.LiYau.DirichletForms.Dirichlet.MarkovEquivalence
public import LeanPool.LiYau.DirichletForms.Operator.CutoffEnergy

/-! # Normal contraction via the Riesz–Markov representation on LCCB spaces -/

@[expose] public section

namespace DirichletForms

open MeasureTheory

namespace SymmetricForm

variable {X : Type*} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
  [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  (μ : Measure X) [μ.Regular]
variable (E : SymmetricForm (Lp ℝ 2 μ))

/-- Each positive resolvent approximation is normal-contractive. -/
theorem approxEnergy_contraction (α : ℝ) [Fact (0 < α)] (hc : E.IsClosed)
    (hm : E.IsUnitMarkovian μ) (φ : NormalContraction) (f : Lp ℝ 2 μ) :
    E.approxEnergy α (φ.onL2 μ f) ≤ E.approxEnergy α f := by
  rw [E.approxEnergy_eq_inner α hc, E.approxEnergy_eq_inner α hc]
  unfold approxBilinear
  exact mul_le_mul_of_nonneg_left
    (operatorEnergy_contraction μ (E.scaledResolventMap α hc)
      (E.scaledResolventMap_isSubMarkov μ α hc hm)
      (E.scaledResolventMap_inner_symm α hc) φ f) (Fact.out : 0 < α).le

/-- The missing implication: the unit contraction property implies the normal
contraction property for closed nonnegative symmetric forms. -/
theorem unit_imp_markovian (hc : E.IsClosed) (hm : E.IsUnitMarkovian μ) : E.IsMarkovian μ := by
  intro φ u
  apply E.exists_domain_energy_le_of_approxEnergy_le hc
    (φ.onL2 μ (u : Lp ℝ 2 μ)) (E.energy u)
  intro α ha
  let : Fact (0 < α) := ⟨ha⟩
  exact (E.approxEnergy_contraction μ α hc hm φ (u : Lp ℝ 2 μ)).trans
    (E.approxEnergy_le_energy α hc u)

/-- The full equivalence with the original normal-contraction axiom. -/
theorem unit_iff_markovian (hc : E.IsClosed) : E.IsUnitMarkovian μ ↔ E.IsMarkovian μ :=
  ⟨E.unit_imp_markovian μ hc, E.markovian_imp_unit μ⟩

theorem approx_iff_markovian (hc : E.IsClosed) : E.IsApproxMarkovian μ ↔ E.IsMarkovian μ :=
  (E.unit_iff_approx μ hc).symm.trans (E.unit_iff_markovian μ hc)

end SymmetricForm

end DirichletForms
