/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

module

public import LeanPool.FiniteStateNormality.Agafonov.WeightedTransition

/-! A least abnormal word has a normal, positive-mass shorter context and recurrent excess. -/

@[expose] public section


namespace Agafonov
open Filter Topology
open scoped BigOperators

/-- Failure of convergence for a finite probability family forces recurrent excess. -/
theorem exists_frequent_excess_of_not_weighted {ι : Type*} [Fintype ι]
    (f : ℕ → ι → ℝ) (p : ι → ℝ)
    (hsum : ∀ n : ℕ, 1 ≤ n → ∑ i, f n i = ∑ i, p i)
    (hbad : ¬ ∀ i, Tendsto (fun n => f n i) atTop (𝓝 (p i))) :
    ∃ i, ∃ ε : ℝ, 0 < ε ∧ ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ p i + ε ≤ f n i := by
  have hs (n : ℕ) (hn : 1 ≤ n) : (∑ i, (f n i - p i)) = (Fintype.card ι : ℝ) * 0 := by
    simp [Finset.sum_sub_distrib, hsum n hn]
  have hb : ¬ ∀ i, Tendsto (fun n => f n i - p i) atTop (𝓝 0) := by
    intro ht
    apply hbad
    intro i
    simpa using (ht i).add_const (p i)
  obtain ⟨i, ε, hε, hr⟩ := exists_frequent_excess_of_not_uniform _ 0 hs hb
  refine ⟨i, ε, hε, fun N => ?_⟩
  obtain ⟨n, hn, hf⟩ := hr N
  exact ⟨n, hn, by linarith⟩

/-- Limiting occurrence frequency prescribed by the weighted word law. -/
def WordFrequencyWeighted {b : ℕ} (α : LetterDistribution b) (x : ℕ → Fin b) (k : ℕ) : Prop :=
  ∀ w : Fin k → Fin b, Tendsto (fun n : ℕ => (blockCount x (List.ofFn w) n : ℝ) / n)
    atTop (𝓝 (α.wordMass (List.ofFn w)))

theorem isWeightedNormal_iff_all_word_frequencies {b : ℕ} (α : LetterDistribution b)
    (x : ℕ → Fin b) : IsWeightedNormal α x ↔ ∀ k, WordFrequencyWeighted α x k := by
  constructor
  · exact fun hx k w => hx (List.ofFn w)
  · intro h w
    simpa using h w.length w.get

theorem wordFrequencyWeighted_zero {b : ℕ} (α : LetterDistribution b) (x : ℕ → Fin b) :
    WordFrequencyWeighted α x 0 := by
  intro w
  simpa using wordFrequencyUniform_zero x w

theorem exists_weighted_context_excess {b : ℕ} (α : LetterDistribution b) (x : ℕ → Fin b)
    (hx : ¬ IsWeightedNormal α x) :
    ∃ m : ℕ, ∃ u : Fin m → Fin b, ∃ a : Fin b, ∃ ε : ℝ, 0 < ε ∧
      Tendsto (fun n : ℕ => (blockCount x (List.ofFn u) n : ℝ) / n)
        atTop (𝓝 (α.wordMass (List.ofFn u))) ∧
      ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ α.wordMass (List.ofFn u) * α.prob a + ε ≤
        (blockCount x (List.ofFn u ++ [a]) n : ℝ) / n := by
  classical
  have hex : ∃ k, ¬ WordFrequencyWeighted α x k := by
    by_contra h
    push Not at h
    exact hx ((isWeightedNormal_iff_all_word_frequencies α x).mpr h)
  let k := Nat.find hex
  have hbad : ¬ WordFrequencyWeighted α x k := Nat.find_spec hex
  have hk : 0 < k := by
    by_contra h
    have he : k = 0 := by omega
    exact hbad (by simpa [he] using wordFrequencyWeighted_zero α x)
  have hshort : ∀ j, j < k → WordFrequencyWeighted α x j := by
    intro j hj
    by_contra h
    exact Nat.find_min hex hj h
  clear_value k
  have hs (n : ℕ) (hn : 1 ≤ n) :
      (∑ w : Fin k → Fin b, (blockCount x (List.ofFn w) n : ℝ) / n) =
      ∑ w : Fin k → Fin b, α.wordMass (List.ofFn w) := by
    rw [α.sum_wordMass, ← Finset.sum_div, ← Nat.cast_sum, sum_blockCount]
    exact div_self (by exact_mod_cast (show n ≠ 0 by omega))
  obtain ⟨w, ε, hε, hr⟩ := exists_frequent_excess_of_not_weighted _ _ hs hbad
  cases k with
  | zero => omega
  | succ m =>
    let u : Fin m → Fin b := fun j => w j.castSucc
    let a : Fin b := w (Fin.last m)
    refine ⟨m, u, a, ε, hε, hshort m (by omega) u, ?_⟩
    intro N
    obtain ⟨n, hn, he⟩ := hr N
    refine ⟨n, hn, ?_⟩
    have hw : List.ofFn w = List.ofFn u ++ [a] := List.ofFn_succ_last
    simpa only [hw, LetterDistribution.wordMass_append, LetterDistribution.wordMass_cons,
      LetterDistribution.wordMass_nil, mul_one] using he

end Agafonov
