/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

module

public import LeanPool.FiniteStateNormality.Agafonov.NivenConcentration
public import LeanPool.FiniteStateNormality.Agafonov.NivenBlocking

/-!
# Weighted Niven equivalence

For any probability vector on a finite alphabet, including zero probabilities,
sliding normality, aligned blocking normality, and Borel's all-phase version are
equivalent.  This proves the statements of HLMS Theorems 1.1, 7.11 and 7.12 with
explicit boundary, phase, and denominator conventions.  The forward proof repairs
the source's exceptional-phase gap using a common real lower observable derived
from finite-product variance.  The reverse proof uses exact product expectations.
-/

@[expose] public section


namespace Agafonov
open Filter Topology
open scoped BigOperators

/-- HLMS Theorem 7.11, with phase-uniform concentration and no full-support hypothesis. -/
theorem IsWeightedNormal.isWeightedBorelNormal {b : ℕ} {α : LetterDistribution b}
    {x : ℕ → Fin b} (hx : IsWeightedNormal α x) : IsWeightedBorelNormal α x :=
  hx.isWeightedBorelNormal_of_phaseApproximation (fun w hw => α.phaseApproximation w hw)

/-- Sliding normality implies simply normal aligned blocks of every positive length. -/
theorem IsWeightedNormal.isWeightedBlockingNormal {b : ℕ} {α : LetterDistribution b}
    {x : ℕ → Fin b} (hx : IsWeightedNormal α x) : IsWeightedBlockingNormal α x :=
  hx.isWeightedBorelNormal.isWeightedBlockingNormal

/-- HLMS Theorem 1.1: weighted sliding normality and aligned blocking normality. -/
theorem isWeightedNormal_iff_blocking {b : ℕ} (α : LetterDistribution b) (x : ℕ → Fin b) :
    IsWeightedNormal α x ↔ IsWeightedBlockingNormal α x :=
  ⟨IsWeightedNormal.isWeightedBlockingNormal, IsWeightedBlockingNormal.isWeightedNormal⟩

/-- Weighted sliding normality and Borel's original all-residue definition. -/
theorem isWeightedNormal_iff_borel {b : ℕ} (α : LetterDistribution b) (x : ℕ → Fin b) :
    IsWeightedNormal α x ↔ IsWeightedBorelNormal α x :=
  ⟨IsWeightedNormal.isWeightedBorelNormal, IsWeightedBorelNormal.isWeightedNormal⟩

/-- The third edge of the three-way equivalence. -/
theorem isWeightedBlockingNormal_iff_borel {b : ℕ}
    (α : LetterDistribution b) (x : ℕ → Fin b) :
    IsWeightedBlockingNormal α x ↔ IsWeightedBorelNormal α x :=
  ⟨fun hx => hx.isWeightedNormal.isWeightedBorelNormal,
    IsWeightedBorelNormal.isWeightedBlockingNormal⟩

/-- Every finite shift is blocking normal exactly when the stream is sliding normal. -/
theorem isWeightedNormal_iff_all_shifts_blocking {b : ℕ}
    (α : LetterDistribution b) (x : ℕ → Fin b) :
    IsWeightedNormal α x ↔ ∀ s : ℕ,
      IsWeightedBlockingNormal α (fun i => x (s + i)) := by
  rw [isWeightedNormal_iff_borel, isWeightedBorelNormal_iff_all_shifts_blocking]

/-- The contained-prefix sliding convention in Section 7 has the same equivalence. -/
theorem weighted_contained_iff_blocking {b : ℕ}
    (α : LetterDistribution b) (x : ℕ → Fin b) :
    (∀ w : List (Fin b), Tendsto (fun n : ℕ => (containedBlockCount x w n : ℝ) / n)
      atTop (𝓝 (α.wordMass w))) ↔ IsWeightedBlockingNormal α x := by
  rw [← isWeightedNormal_iff_contained, isWeightedNormal_iff_blocking]

/-- Each length has one convergence threshold valid simultaneously for all words.
This is the weighted form of the estimate used in Schnorr–Stimm (4.7). -/
theorem IsWeightedNormal.blocking_estimate {b : ℕ} {α : LetterDistribution b}
    {x : ℕ → Fin b} (hx : IsWeightedNormal α x) (k : ℕ) (hk : 0 < k)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ w : Fin k → Fin b,
      |(stepBlockCount x (List.ofFn w) k 0 n : ℝ) / n - α.wordMass (List.ofFn w)| < ε := by
  have hlim (w : Fin k → Fin b) :
      Tendsto (fun n : ℕ => (stepBlockCount x (List.ofFn w) k 0 n : ℝ) / n)
        atTop (𝓝 (α.wordMass (List.ofFn w))) := by
    simpa only [List.length_ofFn] using hx.isWeightedBlockingNormal (List.ofFn w) (by simpa using
      hk)
  choose N hN using fun w => Metric.tendsto_atTop.mp (hlim w) ε hε
  refine ⟨∑ w, N w, fun n hn w => ?_⟩
  have hnw : N w ≤ n := le_trans
    (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ w)) hn
  simpa only [Real.dist_eq] using hN w n hnw

/-- The hidden Niven step in Schnorr–Stimm Lemma 4.5, equation (4.7), now follows
from the repository's sliding definition rather than being silently assumed. -/
theorem IsNormal.schnorrStimm_equation_4_7 {b : ℕ} (hb : 0 < b)
    {x : ℕ → Fin b} (hx : IsNormal x) (k : ℕ) (hk : 0 < k)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ w : Fin k → Fin b,
      |(stepBlockCount x (List.ofFn w) k 0 n : ℝ) / n - ((b : ℝ) ^ k)⁻¹| < ε := by
  have hα := (isWeightedNormal_uniform_iff hb x).mpr hx
  simpa only [LetterDistribution.uniform_wordMass, List.length_ofFn] using
    hα.blocking_estimate k hk ε hε

/-- Uniform normality supplies blocking frequencies at every offset. -/
theorem IsNormal.stepBlockFrequency_tendsto {b : ℕ} (hb : 0 < b)
    {x : ℕ → Fin b} (hx : IsNormal x) (w : List (Fin b)) (hw : 0 < w.length) (s : ℕ) :
    Tendsto (fun n : ℕ => (stepBlockCount x w w.length s n : ℝ) / n)
      atTop (𝓝 (((b : ℝ) ^ w.length)⁻¹)) := by
  have hα := (isWeightedNormal_uniform_iff hb x).mpr hx
  have h := (isWeightedBorelNormal_iff_all_phases _ x).mp hα.isWeightedBorelNormal w hw s
  simpa only [LetterDistribution.uniform_wordMass] using h

end Agafonov
