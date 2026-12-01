/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Semicanonical.CertificationScanRealization

/-! # Realize a high scan prefix, including a processed marginal endpoint -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- A high prefix either already stops or extends by one uniformly high
processed side. The extension keeps all earlier choices, and reapplies the
same initial minimum at the possibly changed first right-neighbour bit. -/
theorem exists_rank_certification_scan_of_high_prefix {m n r N : ℕ}
    {E : Fin N → Fin N → Prop} {lengths : Fin N → ℕ}
    {words : Finset (Fin N) → FreeGroup (Fin m)}
    {familyOcc : Finset (Fin N) → Fin N →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {familyRoots : Finset (Fin N) → Fin N → FreeGroup (Fin m)}
    {signedOcc : Finset (Fin N) → Fin N →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {signedRoots : Finset (Fin N) → Fin N → FreeGroup (Fin m)}
    {signedLeft signedRight : Finset (Fin N) → Fin N → List (Fin m × Bool)}
    {sideCores : Fin N → Bool → List (Fin m × Bool)}
    {sideCoreRoots : Fin N → Bool → FreeGroup (Fin m)}
    {cost : Fin N → Bool → Bool → Bool → ℚ}
    (hSigned : RankCertificationSignedFamilyHypotheses m n r N E lengths words familyOcc familyRoots
      signedOcc signedRoots signedLeft signedRight sideCores sideCoreRoots)
    (hTables : RankCertificationMeasureTablesHypotheses m n N lengths signedOcc cost)
    (a : ℕ) (ha : a + 1 < N) (b₁ : Bool) (threshold : ℕ → ℚ)
    (t : ℕ) (ht : 1 ≤ t) (hbound : a + t < N) (g : ℕ → Bool)
    (hfirst : g (a + 1) = b₁)
    (hbefore : ∀ p, p < a → g p = false)
    (hafter : ∀ p, a + t < p → g p = false)
    (hinitial : ∀ right,
      cost ⟨a + 1, ha⟩ (g a) b₁ right ≤
        cost ⟨a + 1, ha⟩ (!(g a)) b₁ right ∧
      (cost ⟨a + 1, ha⟩ (g a) b₁ right =
        cost ⟨a + 1, ha⟩ (!(g a)) b₁ right → g a = false))
    (hrows : ∀ q (_hq : 1 ≤ q) (hqt : q < t),
      cost ⟨a + q, by omega⟩ (g (a + q - 1)) (g (a + q)) (g (a + q + 1)) ≤ threshold q ∧
        threshold q < cost ⟨a + q, by omega⟩
          (g (a + q - 1)) (g (a + q)) (!(g (a + q + 1))))
    (hlastHigh : threshold t < cost ⟨a + t, hbound⟩ (g (a + t - 1)) (g (a + t)) false)
    (hendpoint : ∀ hnext : a + t + 1 < N,
      threshold t < cost ⟨a + t, hbound⟩ (g (a + t - 1)) (g (a + t)) true ∨
      ∀ l q, threshold (t + 1) < cost ⟨a + t + 1, hnext⟩ l true q) :
    ∃ (t' : ℕ) (g' : ℕ → Bool), (t' = t ∨ t' = t + 1) ∧
      ∃ hscan : RankCertificationScanWordHypotheses m n r N lengths words signedOcc signedRoots
        a t' ha b₁ threshold g' (Finset.univ.filter (fun i : Fin N => g' i.val = true))
          (words (Finset.univ.filter (fun i : Fin N => g' i.val = true))),
        threshold t' < ((signedOcc (Finset.univ.filter (fun i : Fin N => g' i.val = true))
          ⟨a + t', hscan.end_bound⟩).2.1.length : ℚ) /
            (lengths ⟨a + t', hscan.end_bound⟩ : ℚ) := by
  have hlast : g (a + t + 1) = false := hafter _ (by omega)
  have finish (hboth : ∀ _hnext : a + t + 1 < N,
      threshold t < cost ⟨a + t, hbound⟩ (g (a + t - 1)) (g (a + t)) true) :
      ∃ (t' : ℕ) (g' : ℕ → Bool), (t' = t ∨ t' = t + 1) ∧
        ∃ hscan : RankCertificationScanWordHypotheses m n r N lengths words signedOcc signedRoots
          a t' ha b₁ threshold g' (Finset.univ.filter (fun i : Fin N => g' i.val = true))
            (words (Finset.univ.filter (fun i : Fin N => g' i.val = true))),
          threshold t' < ((signedOcc (Finset.univ.filter (fun i : Fin N => g' i.val = true))
            ⟨a + t', hscan.end_bound⟩).2.1.length : ℚ) /
              (lengths ⟨a + t', hscan.end_bound⟩ : ℚ) := by
    have hscan := rank_certification_scan_word_of_choice_rows hSigned hTables
      a ha b₁ threshold t ht hbound g hfirst hbefore hafter (hinitial _) hrows
      (fun hnext => iff_of_false (not_le_of_gt hlastHigh) (not_le_of_gt (hboth hnext)))
    refine ⟨t, g, Or.inl rfl, hscan, ?_⟩
    rw [rank_certification_measure_of_choice hTables g ⟨a + t, hscan.end_bound⟩]
    simpa only [hlast] using hlastHigh
  by_cases hnext : a + t + 1 < N
  · rcases hendpoint hnext with hboth | hnextHigh
    · exact finish (fun _ => hboth)
    · by_cases hboth : threshold t < cost ⟨a + t, hbound⟩ (g (a + t - 1)) (g (a + t)) true
      · exact finish (fun _ => hboth)
      · let g' := Function.update g (a + t + 1) true
        have hkeep (p : ℕ) (hp : p ≠ a + t + 1) : g' p = g p :=
          Function.update_of_ne hp _ _
        have hown : g' (a + (t + 1)) = true := by
          simpa only [g', Nat.add_assoc] using Function.update_self (a + t + 1) true g
        have hfirst' : g' (a + 1) = b₁ := (hkeep _ (by omega)).trans hfirst
        have hbefore' : ∀ p, p < a → g' p = false :=
          fun p hp => (hkeep p (by omega)).trans (hbefore p hp)
        have hafter' : ∀ p, a + (t + 1) < p → g' p = false :=
          fun p hp => (hkeep p (by omega)).trans (hafter p (by omega))
        have hinitial' :
            cost ⟨a + 1, ha⟩ (g' a) b₁ (g' (a + 2)) ≤
              cost ⟨a + 1, ha⟩ (!(g' a)) b₁ (g' (a + 2)) ∧
            (cost ⟨a + 1, ha⟩ (g' a) b₁ (g' (a + 2)) =
              cost ⟨a + 1, ha⟩ (!(g' a)) b₁ (g' (a + 2)) → g' a = false) := by
          rw [hkeep a (by omega)]
          exact hinitial _
        have hrows' : ∀ q (_hq : 1 ≤ q) (hqt : q < t + 1),
            cost ⟨a + q, by omega⟩ (g' (a + q - 1)) (g' (a + q)) (g' (a + q + 1)) ≤ threshold q ∧
              threshold q < cost ⟨a + q, by omega⟩
                (g' (a + q - 1)) (g' (a + q)) (!(g' (a + q + 1))) := by
          intro q hq hqt
          by_cases hqt' : q < t
          · rw [hkeep (a + q - 1) (by omega), hkeep (a + q) (by omega),
              hkeep (a + q + 1) (by omega)]
            exact hrows q hq hqt'
          · have heq : q = t := by omega
            subst q
            have hupdated : g' (a + t + 1) = true := Function.update_self _ _ _
            rw [hkeep (a + t - 1) (by omega), hkeep (a + t) (by omega), hupdated]
            exact ⟨le_of_not_gt hboth, by simpa only [Bool.not_true] using hlastHigh⟩
        have hterminal' : ∀ _hnextNext : a + (t + 1) + 1 < N,
            (cost ⟨a + (t + 1), by omega⟩ (g' (a + (t + 1) - 1)) (g' (a + (t + 1))) false ≤
                threshold (t + 1) ↔
              cost ⟨a + (t + 1), by omega⟩ (g' (a + (t + 1) - 1)) (g' (a + (t + 1))) true ≤
                  threshold (t + 1)) := by
          intro _
          rw [hown]
          exact iff_of_false (not_le_of_gt (hnextHigh _ false)) (not_le_of_gt (hnextHigh _ true))
        have hscan := rank_certification_scan_word_of_choice_rows hSigned hTables
          a ha b₁ threshold (t + 1) (by omega) (by omega) g' hfirst' hbefore' hafter'
          hinitial' hrows' hterminal'
        refine ⟨t + 1, g', Or.inr rfl, hscan, ?_⟩
        rw [rank_certification_measure_of_choice hTables g' ⟨a + (t + 1), hscan.end_bound⟩, hown]
        exact hnextHigh _ _
  · exact finish (fun h => False.elim (hnext h))

end BurnsideX.Proof
