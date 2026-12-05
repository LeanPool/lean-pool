/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C187.C187HilbertFormGraph
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Tactic

/-! Removing a bounded Borel cutoff of the signed configuration potential in the
oscillator form dual for each fixed state. The cutoff is made after summing pairs. -/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology

namespace C187.PassB

private theorem weightedTail_tendsto_zero {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {V u : X → ℝ} (hV : Measurable V)
    (hu : Integrable (fun x ↦ |V x| * u x ^ 2) μ) :
    Tendsto (fun n : ℕ ↦ ∫ x in {x | (n : ℝ) < |V x|}, |V x| * u x ^ 2 ∂μ)
      atTop (𝓝 0) := by
  let s (n : ℕ) : Set X := {x | (n : ℝ) < |V x|}
  have hm (n : ℕ) : MeasurableSet (s n) :=
    measurableSet_lt measurable_const (continuous_abs.measurable.comp hV)
  have ha : Antitone s := by
    intro i j hij x hx
    exact lt_of_le_of_lt (by exact_mod_cast hij : (i : ℝ) ≤ (j : ℝ)) hx
  have he : (⋂ n, s n) = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro x hx
    obtain ⟨n, hn⟩ := exists_nat_gt |V x|
    exact (not_lt_of_ge hn.le) (Set.mem_iInter.mp hx n)
  have ht := Antitone.tendsto_setIntegral hm ha (hu.integrableOn (s := s 0))
  simpa only [he, setIntegral_empty] using ht

/-- A weighted Young estimate, uniform in the second state on any set where
its full quadratic integral is bounded. -/
private theorem weightedTail_young {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {V u v : X → ℝ} (s : Set X) {a : ℝ} (ha : 0 < a)
    (hu : Integrable (fun x ↦ |V x| * u x ^ 2) μ)
    (hv : Integrable (fun x ↦ |V x| * v x ^ 2) μ) :
    (2 * a) * |∫ x in s, V x * u x * v x ∂μ| ≤
      (∫ x in s, |V x| * u x ^ 2 ∂μ) + a ^ 2 * (∫ x, |V x| * v x ^ 2 ∂μ) := by
  let μs := μ.restrict s
  have hu' : Integrable (fun x ↦ |V x| * u x ^ 2) μs := hu.restrict
  have hv' : Integrable (fun x ↦ |V x| * v x ^ 2) μs := hv.restrict
  have hpoint (x : X) : (2 * a) * |V x * u x * v x| ≤
      |V x| * u x ^ 2 + a ^ 2 * (|V x| * v x ^ 2) := by
    rw [abs_mul, abs_mul]
    calc
      _ = |V x| * (2 * a * |u x| * |v x|) := by ring
      _ ≤ |V x| * (|u x| ^ 2 + a ^ 2 * |v x| ^ 2) := by
        apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
        nlinarith only [sq_nonneg (|u x| - a * |v x|)]
      _ = _ := by rw [sq_abs, sq_abs]; ring
  calc
    _ ≤ (2 * a) * (∫ x, |V x * u x * v x| ∂μs) :=
      mul_le_mul_of_nonneg_left abs_integral_le_integral_abs (by positivity)
    _ = ∫ x, (2 * a) * |V x * u x * v x| ∂μs := (integral_const_mul _ _).symm
    _ ≤ ∫ x, (|V x| * u x ^ 2 + a ^ 2 * (|V x| * v x ^ 2)) ∂μs :=
      integral_mono_of_nonneg (ae_of_all _ fun x ↦ by positivity)
        (hu'.add (hv'.const_mul _)) (ae_of_all _ hpoint)
    _ = (∫ x in s, |V x| * u x ^ 2 ∂μ) + a ^ 2 * (∫ x in s, |V x| * v x ^ 2 ∂μ) := by
      rw [integral_add hu' (hv'.const_mul _), integral_const_mul]
    _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (setIntegral_le_integral hv (ae_of_all _ fun x ↦ by positivity)) (sq_nonneg a))

/-- Removing the tail of the full signed potential gives a uniformly small
residual on every bounded set of weighted test states. -/
theorem signedPotentialCutoff_residual {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {V u : X → ℝ} (hV : Measurable V)
    (hu : Integrable (fun x ↦ |V x| * u x ^ 2) μ) {K : ℝ} (hK : 0 ≤ K)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ v : X → ℝ,
      Integrable (fun x ↦ |V x| * v x ^ 2) μ → (∫ x, |V x| * v x ^ 2 ∂μ) ≤ K →
        |∫ x in {x | (n : ℝ) < |V x|}, V x * u x * v x ∂μ| < ε := by
  let a := ε / (K + 1)
  have ha : 0 < a := by dsimp [a]; positivity
  have hcap : a * K < ε := by
    have h : a * (K + 1) = ε := div_mul_cancel₀ _ (by positivity : K + 1 ≠ 0)
    nlinarith only [h, ha]
  have ht := (weightedTail_tendsto_zero hV hu).eventually_lt_const (mul_pos ha hε)
  filter_upwards [ht] with n hn
  intro v hv hvK
  have hy := weightedTail_young (V := V) (u := u) (v := v) {x | (n : ℝ) < |V x|} ha hu hv
  have hcap' := mul_lt_mul_of_pos_left hcap ha
  have hK' := mul_le_mul_of_nonneg_left hvK (sq_nonneg a)
  apply lt_of_mul_lt_mul_left (a := 2 * a) _ (by positivity)
  nlinarith only [hy, hn, hK', hcap']

end C187.PassB
