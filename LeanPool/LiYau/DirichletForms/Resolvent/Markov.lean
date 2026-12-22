/-
Copyright (c) 2026 Yuka Ota. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuka Ota
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.DirichletForms.Resolvent.Identity
public import LeanPool.LiYau.DirichletForms.Dirichlet.Contraction
public import LeanPool.LiYau.DirichletForms.Operator.SubMarkov

/-! # Sub-Markov property from the unit contraction -/

@[expose] public section

namespace DirichletForms

open MeasureTheory Filter

variable {X : Type*} [MeasurableSpace X] (μ : Measure X)

/-- Pointwise range of the unit contraction. -/
theorem unitContraction_range (t : ℝ) :
    0 ≤ unitContraction.toFun t ∧ unitContraction.toFun t ≤ 1 := by
  change 0 ≤ min (max 0 t) 1 ∧ min (max 0 t) 1 ≤ 1
  exact ⟨le_min (le_max_left _ _) (by norm_num), min_le_right _ _⟩

theorem unitContraction_fixed (t : ℝ) (h₀ : 0 ≤ t) (h₁ : t ≤ 1) :
    unitContraction.toFun t = t := by
  change min (max 0 t) 1 = t
  rw [max_eq_right h₀, min_eq_left h₁]

/-- The L² clipping has values in [0,1] a.e. -/
theorem unitContraction_onL2_range (u : Lp ℝ 2 μ) :
    ∀ᵐ x ∂μ, 0 ≤ unitContraction.onL2 μ u x ∧ unitContraction.onL2 μ u x ≤ 1 := by
  have h := unitContraction.lipschitz.coeFn_compLp unitContraction.map_zero u
  filter_upwards [h] with x hx
  change unitContraction.onL2 μ u x = unitContraction.toFun (u x) at hx
  rw [hx]
  exact unitContraction_range _

/-- Clipping decreases distance to every L² function in the unit interval. -/
theorem norm_unitContraction_sub_le (u f : Lp ℝ 2 μ)
    (hf : ∀ᵐ x ∂μ, 0 ≤ f x ∧ f x ≤ 1) :
    ‖unitContraction.onL2 μ u - f‖ ≤ ‖u - f‖ := by
  apply Lp.norm_le_norm_of_ae_le
  have hu := unitContraction.lipschitz.coeFn_compLp unitContraction.map_zero u
  filter_upwards [hf, hu, Lp.coeFn_sub (unitContraction.onL2 μ u) f,
    Lp.coeFn_sub u f] with x hx hux hs ht
  change unitContraction.onL2 μ u x = unitContraction.toFun (u x) at hux
  change (unitContraction.onL2 μ u - f) x = unitContraction.onL2 μ u x - f x at hs
  change (u - f) x = u x - f x at ht
  rw [hs, ht, hux]
  have h := unitContraction.lipschitz.dist_le_mul (u x) (f x)
  simpa only [unitContraction_fixed (f x) hx.1 hx.2, dist_eq_norm,
    NNReal.coe_one, one_mul] using h

namespace SymmetricForm

variable (E : SymmetricForm (Lp ℝ 2 μ)) (α : ℝ) [Fact (0 < α)]

/-- A unit-Markovian closed form has sub-Markov scaled resolvents. -/
theorem scaledResolventMap_isSubMarkov (hc : E.IsClosed) (hm : E.IsUnitMarkovian μ) :
    IsSubMarkovOperator μ (E.scaledResolventMap α hc) := by
  intro f hf
  let u := E.scaledResolvent α hc f
  obtain ⟨v, hv, he⟩ := hm u
  have hn : ‖(v : Lp ℝ 2 μ) - f‖ ≤ ‖(u : Lp ℝ 2 μ) - f‖ := by
    rw [hv]
    exact norm_unitContraction_sub_le μ _ _ hf
  have hp : E.proximalObjective α f v ≤ E.proximalObjective α f u := by
    unfold proximalObjective
    exact add_le_add he (mul_le_mul_of_nonneg_left
      ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).2 hn) (Fact.out : 0 < α).le)
  have hmin := E.proximalObjective_min α hc f v
  have hvu : v = u := E.eq_scaledResolvent_of_proximalObjective_eq α hc f v
    (le_antisymm hp hmin)
  have hr : ∀ᵐ x ∂μ, 0 ≤ (v : Lp ℝ 2 μ) x ∧ (v : Lp ℝ 2 μ) x ≤ 1 := by
    rw [hv]
    exact unitContraction_onL2_range μ _
  rw [hvu] at hr
  rw [E.scaledResolventMap_apply]
  exact hr

end SymmetricForm

end DirichletForms
