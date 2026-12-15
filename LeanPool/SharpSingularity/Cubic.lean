/-
Copyright (c) 2026 Yuhao Lei. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuhao Lei
-/

module

public import LeanPool.SharpSingularity.Main3
public import LeanPool.SharpSingularity.Twin.Lemma12
public import LeanPool.SharpSingularity.Stopping.Lemma31

/-!
# Theorem 1.1 for random cubic graphs: both statements

For the uniformly random simple cubic graph on `Fin n` (`n` even), with `X` the number of
pairs of twins:

* `twin_prob_cubic`: `n · P(X ≥ 1) → 8/9` (the twin count);
* `singular_twinFree_prob_cubic`: `n · P(det A_n = 0, X = 0) → 0`;
* `singular_prob_cubic` (in `Main3`): `n · P(det A_n = 0) → 8/9`;
* `stoppingSet_prob_cubic`: `n · P(∃ stopping set S, 3 ≤ |S| ≤ δn) → 0` for all small `δ`.
-/

@[expose] public section

namespace SharpSingularity

open Filter Topology

/-- The twin count for cubic graphs: `n · P(G_n has a pair of twins) → 8/9`. -/
theorem twin_prob_cubic :
    Tendsto (fun n : ℕ => (n : ℝ) * regProb n 3 HasTwins) (evenAtTop 3) (𝓝 (8 / 9)) := by
  have h := twinAsymptotic 3 le_rfl
  unfold TwinAsymptotic at h
  rw [twinConst_three] at h
  simpa using h

/-- **Theorem 1.1, first statement.** `n · P(det A_n = 0 and G_n has no twins) → 0`. -/
theorem singular_twinFree_prob_cubic :
    Tendsto (fun n : ℕ => (n : ℝ) * regProb n 3 (fun G => IsSingular G ∧ ¬ HasTwins G))
      (evenAtTop 3) (𝓝 0) := by
  have hsplit : ∀ n : ℕ, (n : ℝ) * regProb n 3 (fun G => IsSingular G ∧ ¬ HasTwins G) =
      (n : ℝ) * regProb n 3 IsSingular - (n : ℝ) * regProb n 3 HasTwins := by
    intro n
    rw [regProb_split (P := IsSingular) (Q := HasTwins) (fun G _ hG => isSingular_of_hasTwins hG)]
    ring
  simp_rw [hsplit]
  simpa using singular_prob_cubic.sub twin_prob_cubic

/-- **No small stopping sets in cubic graphs.** There is `δ₀ > 0` such that for every
`0 < δ ≤ δ₀`, `n · P(G_n has a stopping set S with 3 ≤ |S| ≤ δ n) → 0`. -/
theorem stoppingSet_prob_cubic :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
      Tendsto (fun n : ℕ => (n : ℝ) * regProb n 3 (fun G => HasSmallStopping G ⌊δ * n⌋₊))
        (evenAtTop 3) (𝓝 0) := by
  obtain ⟨δ₀, hδ₀, h⟩ := stoppingSetBound 3 le_rfl
  refine ⟨δ₀, hδ₀, fun δ hδ hδ' => ?_⟩
  have := h δ hδ hδ'
  unfold StoppingSetBound at this
  simpa using this

end SharpSingularity
