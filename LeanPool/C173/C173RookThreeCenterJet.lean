/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module
public import LeanPool.C173.C173RookThreeCenterNative
public import LeanPool.C173.C173HierarchyNormalizedJet
import Mathlib.Tactic.Ring

/-! # Purely native first three Rook/Shrikhande path density jets -/
@[expose] public section
noncomputable section
open Filter MeasureTheory ProbabilityTheory Matrix Finset
open scoped BigOperators NNReal ENNReal
namespace C173.RookPath
open Pathwise Hierarchy StaticEq30
open Call38 (PairGraph Site pairStiffness)

private theorem action_row_eq (a b u : ℝ) (q j : ℕ) :
    actionJetRow a b q j * u^(q+j) =
      (((-1 : ℝ)^(q-j) * (-1)^j * q.choose j / q.factorial) * u^(q+j)) * (a^(q-j)*b^j) := by
  rw [actionJetRow, show -a = (-1)*a by ring, show -b = (-1)*b by ring, mul_pow, mul_pow]
  ring

private theorem integrate_action_jet {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (A B : X → ℝ) (m : ℕ) (u : ℝ)
    (hi : ∀ r s, r + 2 * s ≤ m → Integrable (fun x ↦ (A x) ^ r * (B x) ^ s) μ) :
    (∫ x, physicalActionJet m (A x) (B x) u ∂μ) =
    ∑ q ∈ range (m+1), ∑ j ∈ range (q+1),
      if q+j ≤ m then
        (((-1 : ℝ)^(q-j) * (-1)^j * q.choose j / q.factorial) * u^(q+j)) *
          (∫ x, (A x)^(q-j)*(B x)^j ∂μ) else 0 := by
  let f (q j : ℕ) (x : X) :=
    if q+j ≤ m then actionJetRow (A x) (B x) q j * u^(q+j) else 0
  have hf (q j : ℕ) (hj : j ∈ range (q+1)) : Integrable (f q j) μ := by
    by_cases h : q+j ≤ m
    · have hjq : j ≤ q := by have := mem_range.mp hj; omega
      have hh : q-j+2*j ≤ m := by omega
      simpa only [f, ite_eq_left h, action_row_eq] using
        (hi (q-j) j hh).const_mul (((-1 : ℝ)^(q-j) * (-1)^j * q.choose j / q.factorial) * u^(q+j))
    · simpa only [f, ite_eq_right h, ← Pi.zero_def] using (integrable_zero X ℝ μ)
  change (∫ x, ∑ q ∈ range (m+1), ∑ j ∈ range (q+1), f q j x ∂μ) = _
  rw [integral_finsetSum _ (fun q _ ↦ integrable_finsetSum _ (fun j hj ↦ hf q j hj))]
  apply sum_congr rfl
  intro q _
  rw [integral_finsetSum _ (fun j hj ↦ hf q j hj)]
  apply sum_congr rfl
  intro j _
  by_cases h : q+j ≤ m
  · simp only [f, ite_eq_left h, action_row_eq, integral_const_mul]
  · simp only [f, ite_eq_right h, integral_zero]


variable {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
  {P : Measure Ω} {P' : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure P']

private theorem pair_posDef' (G : PairGraph) {α κ : ℝ} (hα : 0 < α) (hκ : 0 ≤ κ) :
    (pairStiffness G α κ).PosDef := by
  rw [pairStiffness_eq_harmonicGraphMatrix]
  exact RootDensity.harmonicGraphMatrix_posDef (pairSimpleGraph G) hα hκ

/-- Actual first three unnormalized conditional jets agree for the native
pair, without any additional treewidth graph-count premise. -/
theorem native_pair_three_observed_jet_cancel
    {α κ T : ℝ} (hα : 0 < α) (hκ : 0 ≤ κ) (hT : 0 < T)
    (R : GibbsQuarticPath P (pairStiffness .rook α κ) 0 0 T)
    (S : GibbsQuarticPath P' (pairStiffness .shrikhande α κ) 0 0 T)
    (hiR : R.InitialNoiseIndependent) (hiS : S.InitialNoiseIndependent)
    {H : ℝ≥0} (hH : 0 < H) (u : ℝ) :
    observedActionPolynomial (H := H) R 3 u = observedActionPolynomial S 3 u := by
  funext y
  unfold observedActionPolynomial
  rw [integrate_action_jet _ _ _ _ _ (fun r s _ ↦ (native_mixed_action_integral_words _
    (pair_posDef' .rook hα hκ) hT R hiR hH y r s).1),
    integrate_action_jet _ _ _ _ _ (fun r s _ ↦ (native_mixed_action_integral_words _
    (pair_posDef' .shrikhande hα hκ) hT S hiS hH y r s).1)]
  apply sum_congr rfl
  intro q _
  apply sum_congr rfl
  intro j hj
  by_cases h : q+j ≤ 3
  · have hjq := mem_range.mp hj
    simp only [ite_eq_left h]
    rw [native_pair_three_action_cancel (r := q-j) (s := j) (by omega)
      hα hκ hT R S hiR hiS hH y]
  · simp only [ite_eq_right h]

end C173.RookPath
