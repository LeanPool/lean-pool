/-
Copyright (c) 2026 Yuka Ota. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuka Ota
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.DirichletForms.Dirichlet.Contraction
public import LeanPool.LiYau.DirichletForms.Forms.LowerSemicontinuity

/-!
# Markov properties of closed symmetric forms

The approximate and unit Markov properties agree for closed forms, with
no finite-measure assumption. The implication from unit contractions to
all normal contractions is a separate remaining theorem.
-/

@[expose] public section

namespace DirichletForms

open MeasureTheory Filter Topology

variable {X : Type*} [MeasurableSpace X] (μ : Measure X)

/-- The unit Markov property follows from approximation with bounded energy. -/
theorem SymmetricForm.unit_of_energy_approximation
    (E : SymmetricForm (Lp ℝ 2 μ)) (hc : E.IsClosed)
    (ha : ∀ u : E.domain, ∀ δ : ℝ, 0 < δ → ∃ v : E.domain,
      ‖(v : Lp ℝ 2 μ) - unitContraction.onL2 μ (u : Lp ℝ 2 μ)‖ < δ ∧
      E.energy v ≤ E.energy u) : E.IsUnitMarkovian μ := by
  intro u
  exact E.exists_energy_le_of_approximable hc
    (unitContraction.onL2 μ (u : Lp ℝ 2 μ)) (E.energy u) (ha u)

/-- Approximate Markovianity implies the unit property for a closed form. -/
theorem SymmetricForm.approx_imp_unit
    (E : SymmetricForm (Lp ℝ 2 μ)) (hc : E.IsClosed)
    (h : E.IsApproxMarkovian μ) : E.IsUnitMarkovian μ := by
  classical
  let ε : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hε (n : ℕ) : 0 < ε n := by dsimp [ε]; positivity
  have hlim : Tendsto ε atTop (𝓝 (0 : ℝ)) := by
    exact tendsto_one_div_add_atTop_nhds_zero_nat
  have hh (n : ℕ) := h (ε n) (hε n)
  choose φ hφ using hh
  apply E.unit_of_energy_approximation μ hc
  intro u δ hδ
  have ht := tendsto_approxContraction_onL2 μ φ ε (fun n => (hε n).le)
    hlim (fun n => (hφ n).1) (fun n => (hφ n).2.1)
    (fun n => (hφ n).2.2.1) (u : Lp ℝ 2 μ)
  rw [Metric.tendsto_atTop] at ht
  obtain ⟨N, hN⟩ := ht δ hδ
  obtain ⟨v, hv, he⟩ := (hφ N).2.2.2 u
  refine ⟨v, ?_, he⟩
  rw [hv, ← dist_eq_norm]
  exact hN N le_rfl

/-- Approximate and unit Markov properties are equivalent on closed forms. -/
theorem SymmetricForm.unit_iff_approx
    (E : SymmetricForm (Lp ℝ 2 μ)) (hc : E.IsClosed) :
    E.IsUnitMarkovian μ ↔ E.IsApproxMarkovian μ :=
  ⟨E.unit_imp_approx μ, E.approx_imp_unit μ hc⟩

/-- The original Markov axiom is precisely operation of all scalar normal
contractions. -/
theorem SymmetricForm.markovian_iff_operates
    (E : SymmetricForm (Lp ℝ 2 μ)) :
    E.IsMarkovian μ ↔ ∀ φ : NormalContraction, E.Operates μ φ := by
  rfl

end DirichletForms
