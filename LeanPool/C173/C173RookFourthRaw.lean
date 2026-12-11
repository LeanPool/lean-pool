/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module
public import LeanPool.C173.C173RookFourthMixedCancel
public import LeanPool.C173.C173RookThreeCenterJet
import Mathlib.Tactic.Ring

/-! # The native raw fourth path coefficient in the actual fixed window -/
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

/-- Literal conditional quartic-in-linear-action contribution, with its
Taylor factorial and the same original shifted harmonic kernel. -/
def observedFourthPure {H : ℝ≥0} {K : Matrix Site Site ℝ} {T : ℝ}
    (R : GibbsQuarticPath P K 0 0 T) (y : Call34.BrightPath H) : ℝ :=
  (∫ x, (physicalActionA K T H (extendPath H.coe_nonneg x))^4
    ∂Call34.shiftedDarkKernel (P.map (Call34.darkProject ∘ R.stateSegment H)) y) / 24

/-- Before normalization the only surviving fourth coefficient is the
difference of the physical four-center A⁴ contributions. The A² B
and B² contributions have at most three centers and cancel. -/
theorem native_pair_fourth_raw_polynomial
    {α κ T : ℝ} (hα : 0 < α) (hκ : 0 ≤ κ) (hT : 0 < T)
    (R : GibbsQuarticPath P (pairStiffness .rook α κ) 0 0 T)
    (S : GibbsQuarticPath P' (pairStiffness .shrikhande α κ) 0 0 T)
    (hiR : R.InitialNoiseIndependent) (hiS : S.InitialNoiseIndependent)
    {H : ℝ≥0} (hH : 0 < H) (u : ℝ) (y : Call34.BrightPath H) :
    observedActionPolynomial R 4 u y - observedActionPolynomial S 4 u y =
      u^4 * (observedFourthPure R y - observedFourthPure S y) := by
  have hEq (r s : ℕ) (h : r+s ≤ 3) :=
    native_pair_center_bounded_action_cancel h hα hκ hT R S hiR hiS hH y
  unfold observedActionPolynomial observedFourthPure
  rw [integrate_action_jet _ _ _ _ _ (fun r s _ ↦ (native_mixed_action_integral_words _
    (pair_posDef' .rook hα hκ) hT R hiR hH y r s).1),
    integrate_action_jet _ _ _ _ _ (fun r s _ ↦ (native_mixed_action_integral_words _
    (pair_posDef' .shrikhande hα hκ) hT S hiS hH y r s).1)]
  norm_num [Finset.sum_range_succ]
  have e00 := hEq 0 0 (by decide)
  have e10 := hEq 1 0 (by decide)
  have e01 := hEq 0 1 (by decide)
  have e20 := hEq 2 0 (by decide)
  have e11 := hEq 1 1 (by decide)
  have e02 := hEq 0 2 (by decide)
  have e30 := hEq 3 0 (by decide)
  have e21 := hEq 2 1 (by decide)
  norm_num at e00 e10 e01 e20 e11 e02 e30 e21
  rw [e00,e10,e01,e20,e11,e02,e30,e21]
  ring

end C173.RookPath
