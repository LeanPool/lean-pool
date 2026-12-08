/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

module

public import LeanPool.FiniteStateNormality.Agafonov.Kamae1973.BinaryOneSiteMass
public import LeanPool.FiniteStateNormality.Agafonov.Kamae1973.SelectedRatioLimit

/-!
# Correlation contradicts collectivity

A positive one-site correlation gap forces the selected letter frequency to
have a cofinal subsequential limit strictly above its prescribed Bernoulli
mass.  This is the final numerical contradiction in Kamae (1973), Theorem 3,
pp. 139–140.
-/

@[expose] public section



namespace Agafonov.Kamae1973

open Filter Topology

/-- A positive correlation gap between a letter and membership in the selector
range prevents the selected sequence from having the prescribed one-letter
frequency.  This is the final contradiction in Kamae (1973), Theorem 3,
pp. 139–140. -/
theorem not_isCollective_of_correlated_pair {b : ℕ}
    (P : LetterDistribution b) (τ : ℕ → ℕ) (hτ : StrictMono τ)
    (x : ℕ → Fin b) (N : ℕ → ℕ) (hN : Tendsto N atTop atTop)
    (aStar : Fin b) (d c δ : ℝ)
    (hd : 0 < d) (hδ : 0 < δ)
    (hselected : Tendsto
      (fun k => empiricalLaw (rangeIndicator τ) (N k) 1 boolTrueWord)
      atTop (𝓝 d))
    (hpair : Tendsto
      (fun k => empiricalLaw
        (fun n => (x n, rangeIndicator τ n)) (N k) 1
        (fun _ => (aStar, true)))
      atTop (𝓝 c))
    (hcorr : P.prob aStar * d + δ ≤ c) :
    ¬ IsCollective P x τ := by
  intro hcollective
  have hselectedRatio :
      Tendsto
        (fun k =>
          (rangeOneCount τ (N k) : ℝ) / (N k : ℝ))
        atTop (𝓝 d) := by
    simpa only [rangeOneCount_ratio_eq_empiricalLaw] using hselected
  have hcountTop :
      Tendsto (fun k => rangeOneCount τ (N k)) atTop atTop :=
    rangeOneCount_subseq_tendsto_atTop τ N d hN hd hselectedRatio
  have hfrequency :
      Tendsto
        (fun k =>
          (wordCount (fun n => x (τ n)) [aStar]
              (rangeOneCount τ (N k)) : ℝ) /
            (rangeOneCount τ (N k) : ℝ))
        atTop (𝓝 (c / d)) :=
    selected_letter_frequency_tendsto
      τ hτ x aStar N hN c d hd hselected hpair
  have hwrong : c / d ≠ P.prob aStar := by
    apply ne_of_gt
    apply (lt_div_iff₀ hd).2
    linarith
  have hnot :
      ¬ Tendsto
        (fun M : ℕ =>
          (wordCount (fun n => x (τ n)) [aStar] M : ℝ) /
            (M : ℝ))
        atTop (𝓝 (P.prob aStar)) :=
    not_tendsto_of_subsequence_tendsto_ne
      (f := fun M : ℕ =>
        (wordCount (fun n => x (τ n)) [aStar] M : ℝ) /
          (M : ℝ))
      (m := fun k => rangeOneCount τ (N k))
      (p := P.prob aStar) (q := c / d)
      hcountTop hfrequency hwrong
  exact hnot (hcollective aStar)

end Agafonov.Kamae1973
