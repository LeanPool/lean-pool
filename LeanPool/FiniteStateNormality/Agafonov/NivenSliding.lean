/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

module

public import LeanPool.FiniteStateNormality.Agafonov.NivenWindowCounting

/-!
# Niven Sliding
-/

@[expose] public section

namespace Agafonov
open Filter Topology
open scoped BigOperators

/-- The precise finite-product approximation needed by the sliding-to-residue
argument. This property is to be proved from finite-product concentration; it is
not a replacement definition of normality. The observable may be negative. -/
def WeightedPhaseApproximation {b : ℕ} (α : LetterDistribution b) (w : List (Fin b)) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ t : ℕ, w.length ≤ t ∧ ∃ F : List (Fin b) → ℝ,
    (∀ u : List (Fin b), u.length = t → ∀ s : ℕ, s < w.length →
      F u ≤ (finiteResidueCount w u s : ℝ)) ∧
    α.wordMass w / w.length - ε <
      (∑ u : Fin t → Fin b, α.wordMass (List.ofFn u) * F (List.ofFn u)) /
        (t - (w.length - 1) : ℕ)

/-- Concentration plus the exact sliding-window multiplicity count gives the
one-sided limit estimate, with all local phases controlled simultaneously. -/
theorem IsWeightedNormal.residue_lower_of_phaseApproximation {b : ℕ}
    {α : LetterDistribution b} {x : ℕ → Fin b} (hx : IsWeightedNormal α x)
    (w : List (Fin b)) (hw : 0 < w.length) (happrox : WeightedPhaseApproximation α w)
    (s : ℕ) (hs : s < w.length) (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      α.wordMass w / w.length - ε < (residueBlockCount x w s n : ℝ) / n := by
  obtain ⟨t, ht, F, hF, hmean⟩ := happrox (ε / 2) (half_pos hε)
  let L := t - (w.length - 1)
  have hL : 0 < L := by dsimp [L]; omega
  have hLR : 0 < (L : ℝ) := by exact_mod_cast hL
  let E : ℝ := ∑ u : Fin t → Fin b, α.wordMass (List.ofFn u) * F (List.ofFn u)
  have hlim : Tendsto
      (fun n : ℕ => ((∑ i ∈ Finset.range n, F (prefixList (fun j => x (i + j)) t)) / n) / L -
        (L : ℝ) / n)
      atTop (𝓝 (E / L)) := by
    simpa only [sub_zero] using ((hx.windowAverage_tendsto t F).div_const (L : ℝ)).sub
      (tendsto_const_div_atTop_nhds_zero_nat (L : ℝ))
  have htarget : α.wordMass w / w.length - ε < E / L := by
    dsimp [E, L]
    linarith
  have hevent := hlim.eventually (lt_mem_nhds htarget)
  obtain ⟨N, hN⟩ := eventually_atTop.mp hevent
  refine ⟨max N 1, fun n hn => ?_⟩
  have hnN : N ≤ n := le_trans (le_max_left _ _) hn
  have hnR : 0 < (n : ℝ) :=
    by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one (le_trans (le_max_right _ _) hn))
  have hbound := sliding_observable_le_residue x w hw t ht F hF hs n
  have hscaled :
      ((∑ i ∈ Finset.range n, F (prefixList (fun j => x (i + j)) t)) / n) / L - (L : ℝ) / n ≤
        (residueBlockCount x w s n : ℝ) / n := by
    apply (le_div_iff₀ hnR).mpr
    have hn0 : (n : ℝ) ≠ 0 := ne_of_gt hnR
    have hL0 : (L : ℝ) ≠ 0 := ne_of_gt hLR
    field_simp
    dsimp [L] at *
    nlinarith
  exact lt_of_lt_of_le (hN n hnN) hscaled

/-- The nontrivial sliding-to-Borel implication, separated from its finite-product input. -/
theorem IsWeightedNormal.isWeightedBorelNormal_of_phaseApproximation {b : ℕ}
    {α : LetterDistribution b} {x : ℕ → Fin b} (hx : IsWeightedNormal α x)
    (happrox : ∀ w : List (Fin b), 0 < w.length → WeightedPhaseApproximation α w) :
    IsWeightedBorelNormal α x := by
  apply hx.isWeightedBorelNormal_of_residue_lower
  intro w hw s hs ε hε
  exact hx.residue_lower_of_phaseApproximation w hw (happrox w hw) s hs ε hε

end Agafonov
