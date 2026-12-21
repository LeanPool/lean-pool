/-
Copyright (c) 2026 Linh V. H. Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Linh V. H. Le
-/
module

public import LeanPool.DensityLifting.Defs
public import LeanPool.DensityLifting.WeakDLI
public import LeanPool.DensityLifting.ContinuumEmbedding
public import LeanPool.DensityLifting.DyadicPermutation

/-!
# Solution: Disproof of Problem 3.26 and Characterization of Weak DLI

Das, Ghosh, and Aziz posed [Problem 3.26] in their paper on statistically
characterized subgroups. Linh V. H. Le’s disproof is Theorem 2 of [Le’s research note],
and the growth and null-lift characterizations are parts of Theorem 1 of that note.
The Lean development verifies these characterizations, the Cantor-series injection,
and uncountability. The exact continuum cardinality is a further argument in the note.

## Proof Architecture
1. **`WeakDLI`** — **Theorem 1, Parts 1 & 2:**
   - Exact characterization of failure of weak density-lifting invariance via
     uniform `g`-step exponential growth `N_k ≤ λ N_{k+g}` (`0 < λ < 1`) and
     uniform finite shift failure (`not_weaklyDLI_iff_exp_growth`,
     `not_weaklyDLI_iff_bounded_shift`).
   - Exact characterization of null-lift sets under failure of weak dli:
     `d(L(D)) = 0 ↔ w_k / N_{k+1} → 0` along `k ∈ D`
     (`hasDensityZero_liftedSet_iff_of_not_weaklyDLI`).
2. **`ContinuumEmbedding`** — **Theorem 1, Part 3:**
   - Telescoping Cantor-series embedding `cantorEmbed S D : (D → Bool) → AddCircle 1`
     into `t^s_{(d_n)}(𝕋) ∩ t_{(a_k)}(𝕋)` on any infinite `q`-divergent null-lift
     set `D` (`continuum_embedding_of_divergent_null_lift`).
3. **`DyadicPermutation`** — **Theorem 2:**
   - Explicit permutation `σ : ℕ≥1 → ℕ≥1` of the dyadic ratio set `{2^m : m ≥ 1}`
     (`sigma_bijOn`, `dyadicQ_bijOn`) satisfying `2 N_k < N_{k+2}` for all `k`
     (hence `¬ WeaklyDLI dyadicSeq` by Theorem 1(1)), while the mesoscopic set
     `D = {3j : j ∈ ℕ}` satisfies `q_{3j+1} → ∞` and `w_{3j}/N_{3j+1} → 0`
     (hence `d(L(D)) = 0` by Theorem 1(2) and uncountability of
     `t^s_{(d_n)}(𝕋)` by Theorem 1(3)).

[Le’s research note]: https://github.com/linh-math-proofs/das-ghosh-aziz-2501-13626-q326/blob/0cb712a6b386d5cb1a8cdd29a1b706413676c2e7/RESEARCH_NOTE.pdf
[Problem 3.26]: https://arxiv.org/html/2501.13626v2#S3.SS3
-/

@[expose] public section

namespace DasGhoshAziz2501Q326

/-! ## Statements Corresponding to Theorems 1 and 2 of Le’s Research Note -/

/-- **Theorem 1 (Growth Characterization of Weak DLI and Mesoscopic Continuum Criterion):**
1. Failure of weak dli is equivalent to uniform finite shift failure and to uniform
   `g`-step exponential growth `N_k ≤ λ N_{k+g}` (`0 < λ < 1`, `k ≥ k₀`).
2. Under failure of weak dli, `d(L(D)) = 0` holds iff `w_k / N_{k+1} → 0` along `D`.
3. Any infinite `q`-divergent null-lift set `D` yields an explicit injection
   `{0, 1}^D ↪ t^s_{(d_n)}(𝕋) ∩ t_{(a_k)}(𝕋)`, forcing `t^s_{(d_n)}(𝕋)` to be uncountable. -/
theorem theorem_1_summary (S : ArithmeticSequence) :
    (¬ WeaklyDLI S ↔
      ∃ g : ℕ, 1 ≤ g ∧ ∃ lam : ℝ, 0 < lam ∧ lam < 1 ∧
        ∃ k₀ : ℕ, ∀ k, k₀ ≤ k →
          (blockStart S.q k : ℝ) ≤ lam * (blockStart S.q (k + g) : ℝ)) ∧
    (¬ WeaklyDLI S ↔
      ∃ g : ℕ, 1 ≤ g ∧ ∀ A : Set ℕ, A.Infinite →
        ¬ ∀ m < g, HasDensityZero (liftedSet S (shiftedBack A m))) ∧
    (¬ WeaklyDLI S → ∀ D : Set ℕ,
      HasDensityZero (liftedSet S D) ↔
        ∀ ε : ℝ, 0 < ε → ∃ K : ℕ, ∀ k ∈ D, K ≤ k →
          ((S.q (k + 1) - 1 : ℕ) : ℝ) / (blockStart S.q (k + 1) : ℝ) < ε) ∧
    (∀ D : Set ℕ, D.Infinite →
      (∀ M : ℕ, ∃ K : ℕ, ∀ k ∈ D, K ≤ k → M ≤ S.q (k + 1)) →
      HasDensityZero (liftedSet S D) →
      Function.Injective (cantorEmbed S D) ∧
        (∀ s : D → Bool,
          cantorEmbed S D s ∈ StatisticallyCharacterized S ∩ Characterized S) ∧
        ¬ Countable {x : AddCircle (1 : ℝ) // x ∈ StatisticallyCharacterized S}) :=
  ⟨not_weaklyDLI_iff_exp_growth S,
   not_weaklyDLI_iff_bounded_shift S,
   hasDensityZero_liftedSet_iff_of_not_weaklyDLI S,
   fun _ hDinf hq hDzero => continuum_embedding_of_divergent_null_lift S hDinf hq hDzero⟩

/-- **Theorem 2 (Disproof of Problem 3.26 via Permutation of `{2^m : m ≥ 1}`):**
`dyadicSeq` permutes `{2^m : m ≥ 1}`, fails weak dli (`2 N_k < N_{k+2}` for all `k`),
and admits an injective embedding of `{0, 1}^{3ℕ}` into `t^s_{(d_n)}(𝕋) ∩ t_{(a_k)}(𝕋)`. -/
theorem theorem_2_summary :
    Set.BijOn dyadicSeq.q (Set.Ici 1) {m : ℕ | ∃ e : ℕ, 1 ≤ e ∧ m = 2 ^ e} ∧
      (∀ k : ℕ, 2 * blockStart dyadicSeq.q k < blockStart dyadicSeq.q (k + 2)) ∧
      ¬ WeaklyDLI dyadicSeq ∧
      Function.Injective (cantorEmbed dyadicSeq tripleSet) ∧
      (∀ s : tripleSet → Bool,
        cantorEmbed dyadicSeq tripleSet s ∈
          StatisticallyCharacterized dyadicSeq ∩ Characterized dyadicSeq) ∧
      ¬ Countable {x : AddCircle (1 : ℝ) // x ∈ StatisticallyCharacterized dyadicSeq} :=
  ⟨dyadicQ_bijOn,
   two_mul_blockStart_lt_add_two,
   dyadicSeq_counterexample.1,
   dyadicSeq_counterexample.2.1,
   dyadicSeq_counterexample.2.2.1,
   dyadicSeq_counterexample.2.2.2⟩

/-- There is an arithmetic sequence that fails weak density-lifting invariance and
whose statistically characterized set in the circle is uncountable. -/
theorem exists_not_weaklyDLI_uncountable :
    ∃ S : ArithmeticSequence, ¬ WeaklyDLI S ∧
      ¬ Countable {x : AddCircle (1 : ℝ) // x ∈ StatisticallyCharacterized S} :=
  ⟨dyadicSeq, dyadicSeq_counterexample.1, dyadicSeq_counterexample.2.2.2⟩

/-- The universal countability assertion in Problem 3.26 is false. -/
theorem not_mainStatement : ¬ MainStatement := by
  intro countable
  obtain ⟨S, hS, hUncountable⟩ := exists_not_weaklyDLI_uncountable
  exact hUncountable (countable S hS)

end DasGhoshAziz2501Q326
