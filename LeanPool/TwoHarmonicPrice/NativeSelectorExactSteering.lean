/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.TwoHarmonicPrice.NativeSelectorStationaryResponse

/-! Exact two-mode steering for the stationary Brownian selector. The smallness
test uses only the separate cells and the selector overlap mass. -/
@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Metric
open scoped NNReal BoundedContinuousFunction Topology

namespace C201.AppendixB.Selector
open SpeedChange.OneSided

theorem scalar_mixture_bound {ι : Type*} [Fintype ι] {m δ ε : ℝ} (hm : 0 < m) (w : ι → ℝ≥0)
    (hw : ∑ i, (w i : ℝ) = 1) (C v : ι → ℝ) (c : ℝ) (mix : |c - ∑ i, (w i : ℝ) * C i| ≤ 2 * δ)
    (cell : ∀ i, |(1 - C i) / m - v i| ≤ ε) :
    |(1 - c) / m - ∑ i, (w i : ℝ) * v i| ≤ 2 * δ / m + ε := by
  have eq :
    (1 - c) / m - ∑ i, (w i : ℝ) * v i =
      -(c - ∑ i, (w i : ℝ) * C i) / m + ∑ i, (w i : ℝ) * ((1 - C i) / m - v i) := by
    simp_rw [mul_sub, ← mul_div_assoc, mul_sub, mul_one]
    rw [Finset.sum_sub_distrib, ← Finset.sum_div, Finset.sum_sub_distrib, hw]
    ring
  rw [eq]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_div, abs_neg, abs_of_pos hm]
    exact div_le_div_of_nonneg_right mix hm.le
  · refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ i, (w i : ℝ) * ε :=
        Finset.sum_le_sum fun i _ => by
          rw [abs_mul, abs_of_nonneg (w i).coe_nonneg]
          exact mul_le_mul_of_nonneg_left (cell i) (w i).coe_nonneg
      _ = ε := by rw [← Finset.sum_mul, hw, one_mul]

namespace Blend
variable {ι κ E T : Type*} [Fintype ι] [Fintype κ] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace T] [AddCommGroup T] [IsTopologicalAddGroup T] (D : Blend ι T) (J : ι → E)
  (σ : ι → κ → E) (q : E →+ T) (hq : Continuous q) (V : E →L[ℝ] ℝ)

variable [MeasurableSpace T] [BorelSpace T] [SecondCountableTopology T] (η : Measure T)
  [IsProbabilityMeasure η] (md : ∀ i, (∫ y, D.d i y ∂η) = 1) (B : Set SelectorState)
  (hB : MeasurableSet B) {δ ε m : ℝ} (mass : ∀ i, (∫ s in B, D.a i s.1 ∂selectorLaw) ≤ δ)
  (pure : ∀ i (s : SelectorState), s ∉ B → D.a i s.1 ≠ 0 → ∀ j, j ≠ i → D.a j s.1 = 0)
  (hm : 0 < m) (v : ι → Plane)
  (cell₁ : ∀ i, |(1 - D.cellResponse J σ q hq V η 1 i) / m - (v i).1| ≤ ε)
  (cell₂ : ∀ i, |(1 - D.cellResponse J σ q hq V η 2 i) / m - (v i).2| ≤ ε)

/-- Forms the weighted average of the two-component responses of the cells. -/
def ideal (v : ι → Plane) (p : Plane) : Plane :=
  (∑ i, (D.w p i : ℝ) * (v i).1, ∑ i, (D.w p i : ℝ) * (v i).2)

include md hB mass pure hm cell₁ cell₂ in
theorem frozen_pair_bound (p : Plane) :
    ‖((1 - D.response J σ q hq V η 1 (0, p)) / m,
            (1 - D.response J σ q hq V η 2 (0, p)) / m) -
          D.ideal v p‖ ≤
      2 * δ / m + ε := by
  rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
  have e := fun n => D.frozen_error J σ q hq V η md p n B hB mass pure
  exact
    max_le (scalar_mixture_bound hm (D.w p) (D.mw p) _ _ _ (e 1) cell₁)
      (scalar_mixture_bound hm (D.w p) (D.mw p) _ _ _ (e 2) cell₂)

include md hB mass pure hm cell₁ cell₂ in
theorem exact_stationary_selector [η.IsAddRightInvariant]
    [HasOuterApproxClosed (Sample ι κ T)] (A : Plane ≃L[ℝ] Plane) (p₀ target : Plane) {R : ℝ}
    (hR : 0 < R)
    (aff :
      ∀ p ∈ closedBall (p₀ + A.symm ((1 - target.1) / m, (1 - target.2) / m)) R,
        D.ideal v p = A (p - p₀))
    (budget :
      ‖(Complex.equivRealProdCLM.trans A).symm.toContinuousLinearMap‖ * (2 * δ / m + ε) < R) :
    ∀ᶠ γ in 𝓝[>] (0 : ℝ),
      ∃ p ∈ closedBall (p₀ + A.symm ((1 - target.1) / m, (1 - target.2) / m)) R,
        0 < γ ∧
          D.response J σ q hq V η 1 (γ, p) = target.1 ∧
            D.response J σ q hq V η 2 (γ, p) = target.2 ∧
              let μ := physicalLaw (D.density κ) (selectorOperationalLaw η) (γ, p)
              IsProbabilityMeasure μ ∧
                ∀ t,
                  MeasurePreserving
                    (changedFlow (D.flow J σ q hq (γ, p)) (sliceDensity (D.density κ) (γ, p))
                      (mul_pos D.hp D.hl) (fun x => D.density_lower ((γ, p), x)) t)
                    μ μ := by
  have hit :=
    physical_moments_exact (D.flow J σ q hq) (D.density κ) (mul_pos D.hp D.hl) D.density_lower
      (selectorOperationalLaw η) (D.visible J σ V) (D.flow_continuous J σ q hq)
      (D.visible_continuous J σ V) A p₀ target hR hm
      (by
        intro p hp
        rw [← aff p hp]
        exact
          (mul_le_mul_of_nonneg_left
                (D.frozen_pair_bound J σ q hq V η md B hB mass pure hm v cell₁ cell₂ p)
                (norm_nonneg _)).trans_lt
            budget)
  filter_upwards [hit, self_mem_nhdsWithin] with γ hγ pos
  obtain ⟨p, hp, h₁, h₂⟩ := hγ
  exact ⟨p, hp, pos, h₁, h₂, D.stationary J σ q hq η md (γ, p)⟩

end Blend
end C201.AppendixB.Selector
