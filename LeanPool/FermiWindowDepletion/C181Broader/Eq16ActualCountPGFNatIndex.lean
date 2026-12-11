/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh contributors
-/
module
public import LeanPool.FermiWindowDepletion.C181Broader.Eq16OriginalCountPGFNativeSpectrum
public import Mathlib.Topology.Algebra.InfiniteSum.Group
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

/-! # Eq16 Actual Count PGF Nat Index -/

public section
noncomputable section
open Set Function MeasureTheory

namespace C181Broader

/-- Zero padding reindexes the *nonzero* native eigenvalues, without
discarding any active mode or introducing any extra nonzero mode. The same
observed Eq. (16) PGF including z=1 is retained. -/
theorem eq16_actual_count_pgf_nat_index {I : Type*} (lambda : I → ℝ)
    (hlambda₀ : ∀ i, 0 ≤ lambda i) (hlambda₁ : ∀ i, lambda i ≤ 1) (hlambda : Summable lambda)
    (ρ : Measure ℕ)
    (hPGF : ∀ z : ℝ, 0 ≤ z → z ≤ 1 → Integrable (fun k : ℕ => z^k) ρ ∧
      HasProd (fun i => (1 - lambda i) + z * lambda i) (∫ k : ℕ, z^k ∂ρ)) :
    IsProbabilityMeasure ρ ∧ ∃ emb : Function.support lambda ↪ ℕ,
      let p := Function.extend (fun i => emb i) (fun i : Function.support lambda => lambda i.val) 0
      Summable p ∧ (∀ i, 0 ≤ p i ∧ p i ≤ 1) ∧
      ∀ z : ℝ, 0 ≤ z → z ≤ 1 → Integrable (fun k : ℕ => z^k) ρ ∧
        HasProd (fun i => (1 - p i) + z * p i) (∫ k : ℕ, z^k ∂ρ) := by
  classical
  have hAtOne := hPGF 1 zero_le_one le_rfl
  have hInt1 : Integrable (fun _ : ℕ => (1 : ℝ)) ρ := by
    simpa only [one_pow] using hAtOne.1
  let : IsFiniteMeasure ρ := (integrable_const_iff_isFiniteMeasure (one_ne_zero : (1 : ℝ) ≠ 0)).1
    hInt1
  have hConst : (fun i => (1 - lambda i) + 1 * lambda i) = (fun _ : I => (1 : ℝ)) := by
    funext i
    simp only [one_mul, sub_add_cancel]
  have hProd1 := hAtOne.2
  rw [hConst] at hProd1
  have hReal : ρ.real univ = 1 := by
    have h := hProd1.unique (hasProd_one : HasProd (fun _ : I => (1 : ℝ)) 1)
    simpa only [one_pow, integral_const, smul_eq_mul, mul_one] using h
  have hPr : IsProbabilityMeasure ρ := by
    constructor
    rw [← ofReal_measureReal (μ := ρ) (s := univ), hReal, ENNReal.ofReal_one]
  let T := Function.support lambda
  let : Countable T := hlambda.countable_support.to_subtype
  obtain ⟨e, he⟩ := Countable.exists_injective_nat T
  let emb : T ↪ ℕ := ⟨e, he⟩
  let p := Function.extend e (fun i : T => lambda i.val) 0
  have hSub : HasSum (fun i : T => lambda i.val) (∑' i, lambda i) :=
    (hasSum_subtype_iff_of_support_subset (Set.Subset.refl T)).2 hlambda.hasSum
  have hs : Summable p := ((hasSum_extend_zero he).2 hSub).summable
  refine ⟨hPr, emb, hs, ?_, ?_⟩
  · intro n
    change 0 ≤ p n ∧ p n ≤ 1
    by_cases h : ∃ i : T, e i = n
    · obtain ⟨i, rfl⟩ := h
      rw [show p (e i) = lambda i.val from he.extend_apply _ _ _]
      exact ⟨hlambda₀ i.val, hlambda₁ i.val⟩
    · rw [show p n = 0 from Function.extend_apply' _ _ _ h]
      exact ⟨le_rfl, zero_le_one⟩
  · intro z hz₀ hz₁
    refine ⟨(hPGF z hz₀ hz₁).1, ?_⟩
    change HasProd (fun i => (1 - p i) + z * p i) _
    let φ (i : I) := (1 - lambda i) + z * lambda i
    have hS : Function.mulSupport φ ⊆ T := by
      intro i hi
      by_contra hh
      have hZero : lambda i = 0 := by
        by_contra hh'
        exact hh hh'
      exact hi (by simp [φ, hZero])
    have hSubProd : HasProd (fun i : T => (1 - lambda i.val) + z * lambda i.val)
        (∫ k : ℕ, z^k ∂ρ) :=
      (hasProd_subtype_iff_of_mulSupport_subset hS).2 (hPGF z hz₀ hz₁).2
    have hNat := (hasProd_extend_one he).2 hSubProd
    apply hNat.congr_fun
    intro n
    by_cases h : ∃ i : T, e i = n
    · obtain ⟨i, rfl⟩ := h
      rw [show p (e i) = lambda i.val from he.extend_apply _ _ _, he.extend_apply]
    · rw [show p n = 0 from Function.extend_apply' _ _ _ h,
        Function.extend_apply' _ _ _ h]
      simp

end C181Broader
