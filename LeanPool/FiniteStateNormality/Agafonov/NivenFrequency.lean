/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

module

public import LeanPool.FiniteStateNormality.Agafonov.NivenPhases

/-!
# Niven Frequency
-/

@[expose] public section

namespace Agafonov
open Filter Topology
open scoped BigOperators

/-- Niven's finite-family lemma in its actual asymptotic-total form. -/
theorem finite_frequency_tendsto_of_asymptotic_lower {ι : Type*} [Fintype ι]
    (f : ℕ → ι → ℝ) (p : ι → ℝ)
    (hsum : Tendsto (fun n => ∑ i, f n i) atTop (𝓝 (∑ i, p i)))
    (hlower : ∀ i : ι, ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → p i - ε < f n i) :
    ∀ i : ι, Tendsto (fun n => f n i) atTop (𝓝 (p i)) := by
  classical
  intro i
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  let C : ℝ := Fintype.card ι
  let δ : ℝ := ε / (C + 1)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hC1 : 0 < C + 1 := by linarith
  have hδ : 0 < δ := div_pos hε hC1
  have hδeq : δ * (C + 1) = ε := div_mul_cancel₀ _ (ne_of_gt hC1)
  have hCδ : C * δ < ε := by nlinarith
  have hδε : δ ≤ ε := by nlinarith [mul_nonneg hC (le_of_lt hδ)]
  choose N hN using fun j : ι => hlower j δ hδ
  obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp hsum δ hδ
  refine ⟨max (∑ j, N j) K, fun n hn => ?_⟩
  have hall (j : ι) : p j - δ < f n j := by
    apply hN j n
    exact le_trans (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j))
      (le_trans (le_max_left _ _) hn)
  have htotal : (∑ j, f n j) < (∑ j, p j) + δ := by
    have h := hK n (le_trans (le_max_right _ _) hn)
    rw [Real.dist_eq, abs_lt] at h
    linarith [h.2]
  have hcompare (j : ι) :
      (p j - δ) + (if j = i then f n i - (p j - δ) else 0) ≤ f n j := by
    by_cases hji : j = i
    · subst j; simp
    · simp only [hji, ↓reduceIte, add_zero]
      exact le_of_lt (hall j)
  have ht := Finset.sum_le_sum (fun j (_ : j ∈ (Finset.univ : Finset ι)) => hcompare j)
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at ht
  change (∑ j, p j) - C * δ + (f n i - (p i - δ)) ≤ ∑ j, f n j at ht
  rw [Real.dist_eq, abs_lt]
  constructor <;> nlinarith [hall i]

/-- For a sliding-normal stream it suffices to prove one-sided residue lower bounds. -/
theorem IsWeightedNormal.isWeightedBorelNormal_of_residue_lower {b : ℕ}
    {α : LetterDistribution b} {x : ℕ → Fin b} (hx : IsWeightedNormal α x)
    (hlower : ∀ w : List (Fin b), 0 < w.length → ∀ s : ℕ, s < w.length →
      ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
        α.wordMass w / w.length - ε < (residueBlockCount x w s n : ℝ) / n) :
    IsWeightedBorelNormal α x := by
  intro w hw s hs
  have hkR : (w.length : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hw
  have htotal : Tendsto
      (fun n => ∑ s : Fin w.length, (residueBlockCount x w s n : ℝ) / n)
      atTop (𝓝 (∑ _s : Fin w.length, α.wordMass w / w.length)) := by
    have hsum (n : ℕ) :
        (∑ s : Fin w.length, (residueBlockCount x w s n : ℝ) / n) =
          (blockCount x w n : ℝ) / n := by
      rw [← Finset.sum_range (fun s : ℕ => (residueBlockCount x w s n : ℝ) / n)]
      simp only [div_eq_mul_inv]
      rw [← Finset.sum_mul, ← Nat.cast_sum, sum_residueBlockCount x w hw n]
    simpa only [hsum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_div_cancel₀ _ hkR] using hx w
  exact finite_frequency_tendsto_of_asymptotic_lower _ _ htotal
    (fun s ε hε => hlower w hw s s.isLt ε hε) ⟨s, hs⟩

end Agafonov
