/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

module

public import LeanPool.FiniteStateNormality.Agafonov.WindowAverages

/-!
# Uniform Frequency
-/

@[expose] public section

namespace Agafonov
open Filter Topology
open scoped BigOperators

/-- For a finite family with fixed total, eventual upper frequency bounds force all limits. -/
theorem finite_frequency_tendsto_of_upper {ι : Type*} [Fintype ι]
    (f : ℕ → ι → ℝ) (p : ℝ)
    (hsum : ∀ n : ℕ, 1 ≤ n → ∑ i, f n i = (Fintype.card ι : ℝ) * p)
    (hupper : ∀ i : ι, ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → f n i < p + ε) :
    ∀ i : ι, Tendsto (fun n => f n i) atTop (𝓝 p) := by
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
  choose N hN using fun j : ι => hupper j δ hδ
  refine ⟨max (∑ j, N j) 1, fun n hn => ?_⟩
  have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
  have hall (j : ι) : f n j < p + δ := by
    apply hN j n
    exact le_trans (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j))
      (le_trans (le_max_left _ _) hn)
  have hcompare (j : ι) : f n j ≤
      (p + δ) + (if j = i then f n i - (p + δ) else 0) := by
    by_cases hji : j = i
    · subst j
      simp
    · simp only [hji, ↓reduceIte, add_zero]
      exact le_of_lt (hall j)
  have ht := Finset.sum_le_sum (fun j (_ : j ∈ (Finset.univ : Finset ι)) => hcompare j)
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at ht
  rw [hsum n hn1] at ht
  change C * p ≤ C * p + C * δ + (f n i - (p + δ)) at ht
  rw [Real.dist_eq, abs_lt]
  constructor <;> nlinarith [hall i]

/-- Failure of uniform convergence yields an excess at arbitrarily large times. -/
theorem exists_frequent_excess_of_not_uniform {ι : Type*} [Fintype ι]
    (f : ℕ → ι → ℝ) (p : ℝ)
    (hsum : ∀ n : ℕ, 1 ≤ n → ∑ i, f n i = (Fintype.card ι : ℝ) * p)
    (hbad : ¬ ∀ i : ι, Tendsto (fun n => f n i) atTop (𝓝 p)) :
    ∃ i : ι, ∃ ε : ℝ, 0 < ε ∧ ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ p + ε ≤ f n i := by
  classical
  by_contra h
  push Not at h
  exact hbad (finite_frequency_tendsto_of_upper f p hsum h)

/-- At each fixed length the occurrence counts partition the set of starting positions. -/
theorem sum_blockCount (b k n : ℕ) (x : ℕ → Fin b) :
    (∑ w : Fin k → Fin b, blockCount x (List.ofFn w) n) = n := by
  have h := windowSum_eq_blockCounts x k n (fun _ => (1 : ℝ))
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at h
  exact_mod_cast h.symm

/-- Uniform limits for all words of one prescribed length. -/
def WordFrequencyUniform {b : ℕ} (x : ℕ → Fin b) (k : ℕ) : Prop :=
  ∀ w : Fin k → Fin b,
    Tendsto (fun n : ℕ => (blockCount x (List.ofFn w) n : ℝ) / n)
      atTop (𝓝 (((b : ℝ)^k)⁻¹))

theorem isNormal_iff_all_word_frequencies {b : ℕ} (hb : 0 < b) (x : ℕ → Fin b) :
    IsNormal x ↔ ∀ k : ℕ, WordFrequencyUniform x k := by
  rw [isNormal_iff_blockFrequency_tendsto hb]
  constructor
  · intro h k w
    simpa using h (List.ofFn w)
  · intro h w
    simpa [List.ofFn_get] using h w.length w.get

theorem wordFrequencyUniform_zero {b : ℕ} (x : ℕ → Fin b) : WordFrequencyUniform x 0 := by
  intro w
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  refine ⟨1, fun n hn => ?_⟩
  have hn0 : (n : ℝ) ≠ 0 :=
    by exact_mod_cast (Nat.ne_zero_of_lt (Nat.lt_of_lt_of_le (by decide : 0 < 1) hn))
  simpa [blockCount, prefixList, hn0] using hε

theorem sum_wordFrequency {b : ℕ} (hb : 0 < b) (x : ℕ → Fin b) (k n : ℕ) (hn : 1 ≤ n) :
    (∑ w : Fin k → Fin b, (blockCount x (List.ofFn w) n : ℝ) / n) =
      (Fintype.card (Fin k → Fin b) : ℝ) * ((b : ℝ)^k)⁻¹ := by
  have hn0 : (n : ℝ) ≠ 0 :=
    by exact_mod_cast (Nat.ne_zero_of_lt (Nat.lt_of_lt_of_le (by decide : 0 < 1) hn))
  have hb0 : (b : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hb
  have hpow : (b : ℝ)^k ≠ 0 := pow_ne_zero _ hb0
  simp_rw [div_eq_mul_inv]
  rw [← Finset.sum_mul, ← Nat.cast_sum, sum_blockCount]
  simp [hpow, hn0]

theorem exists_excess_of_not_wordFrequencyUniform {b : ℕ} (hb : 0 < b)
    (x : ℕ → Fin b) (k : ℕ) (hbad : ¬ WordFrequencyUniform x k) :
    ∃ w : Fin k → Fin b, ∃ ε : ℝ, 0 < ε ∧ ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧
      ((b : ℝ)^k)⁻¹ + ε ≤ (blockCount x (List.ofFn w) n : ℝ) / n :=
  exists_frequent_excess_of_not_uniform
    (fun n w => (blockCount x (List.ofFn w) n : ℝ) / n) (((b : ℝ)^k)⁻¹)
    (sum_wordFrequency hb x k) hbad

/-- A shortest failing length has uniform shorter contexts and a word with recurrent excess. -/
theorem exists_shortest_excess {b : ℕ} (hb : 0 < b) (x : ℕ → Fin b)
    (hx : ¬ IsNormal x) :
    ∃ k : ℕ, 0 < k ∧ (∀ j : ℕ, j < k → WordFrequencyUniform x j) ∧
      ∃ w : Fin k → Fin b, ∃ ε : ℝ, 0 < ε ∧ ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧
        ((b : ℝ)^k)⁻¹ + ε ≤ (blockCount x (List.ofFn w) n : ℝ) / n := by
  classical
  have hex : ∃ k : ℕ, ¬ WordFrequencyUniform x k := by
    by_contra h
    push Not at h
    exact hx ((isNormal_iff_all_word_frequencies hb x).mpr h)
  let k := Nat.find hex
  have hbad : ¬ WordFrequencyUniform x k := Nat.find_spec hex
  have hk : 0 < k := by
    by_contra h
    have he : k = 0 := by omega
    exact hbad (by simpa [he] using wordFrequencyUniform_zero x)
  refine ⟨k, hk, ?_, exists_excess_of_not_wordFrequencyUniform hb x k hbad⟩
  intro j hj
  by_contra h
  exact Nat.find_min hex hj h

/-- A normal shorter context precedes a one-symbol extension with recurrent excess. -/
theorem exists_context_excess {b : ℕ} (hb : 0 < b) (x : ℕ → Fin b)
    (hx : ¬ IsNormal x) :
    ∃ m : ℕ, ∃ u : Fin m → Fin b, ∃ a : Fin b, ∃ ε : ℝ, 0 < ε ∧
      Tendsto (fun n : ℕ => (blockCount x (List.ofFn u) n : ℝ) / n)
        atTop (𝓝 (((b : ℝ)^m)⁻¹)) ∧
      ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ ((b : ℝ)^(m + 1))⁻¹ + ε ≤
        (blockCount x (List.ofFn u ++ [a]) n : ℝ) / n := by
  obtain ⟨k, hk, hshort, w, ε, hε, hrec⟩ := exists_shortest_excess hb x hx
  cases k with
  | zero => omega
  | succ m =>
    let u : Fin m → Fin b := fun j => w j.castSucc
    let a : Fin b := w (Fin.last m)
    refine ⟨m, u, a, ε, hε, hshort m (by omega) u, ?_⟩
    intro N
    obtain ⟨n, hn, he⟩ := hrec N
    refine ⟨n, hn, ?_⟩
    have hw : List.ofFn w = List.ofFn u ++ [a] := List.ofFn_succ_last
    simpa only [hw, Nat.succ_eq_add_one] using he

end Agafonov
