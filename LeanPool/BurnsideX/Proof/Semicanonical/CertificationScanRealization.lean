/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Semicanonical.CertificationScanWords

/-! # Realize supplied scalar scan rows on their actual signed family -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- A supplied finite choice history satisfying the exact scalar tests
has its actual canonical scan word and all its positioned toggle faces. -/
theorem rank_certification_scan_word_of_choice_rows {m n r N : ℕ}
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
    (hinitial :
      cost ⟨a + 1, ha⟩ (g a) b₁ (g (a + 2)) ≤
        cost ⟨a + 1, ha⟩ (!(g a)) b₁ (g (a + 2)) ∧
      (cost ⟨a + 1, ha⟩ (g a) b₁ (g (a + 2)) =
        cost ⟨a + 1, ha⟩ (!(g a)) b₁ (g (a + 2)) → g a = false))
    (hrows : ∀ q (_hq : 1 ≤ q) (hqt : q < t),
      cost ⟨a + q, by omega⟩ (g (a + q - 1)) (g (a + q)) (g (a + q + 1)) ≤ threshold q ∧
        threshold q < cost ⟨a + q, by omega⟩ (g (a + q - 1)) (g (a + q)) (!(g (a + q + 1))))
    (hterminal : ∀ _hnext : a + t + 1 < N,
      (cost ⟨a + t, hbound⟩ (g (a + t - 1)) (g (a + t)) false ≤ threshold t ↔
        cost ⟨a + t, hbound⟩ (g (a + t - 1)) (g (a + t)) true ≤ threshold t)) :
    RankCertificationScanWordHypotheses m n r N lengths words signedOcc signedRoots
      a t ha b₁ threshold g (Finset.univ.filter (fun i : Fin N => g i.val = true))
        (words (Finset.univ.filter (fun i : Fin N => g i.val = true))) := by
  classical
  let mask := Finset.univ.filter (fun i : Fin N => g i.val = true)
  have hcurrent (i : Fin N) := rank_certification_measure_of_choice hTables g i
  have htoggle (i k : Fin N) (hik : k.val = i.val + 1) :=
    rank_certification_measure_after_next_choice_toggle hTables g i k hik
  refine {
    end_pos := ht
    end_bound := hbound
    first := hfirst
    before := hbefore
    after := hafter
    mask_eq := rfl
    word_eq := rfl
    canonical := (hSigned.side mask ⟨a + 1, ha⟩).canonical
    ordered := hSigned.ordered mask
    toggle := ?_
    initial := ?_
    rows := ?_
    terminal := ?_ }
  · intro i
    have h := rank_certification_choice_update_is_turn hSigned g i
    dsimp only at h
    rw [choice_mask_update_toggle g i] at h
    exact h
  · dsimp only
    have hcur := hcurrent ⟨a + 1, ha⟩
    have hprev := rank_certification_measure_after_previous_choice_toggle hTables g
      ⟨a, by omega⟩ ⟨a + 1, ha⟩ rfl
    simp only [show a + 1 - 1 = a by omega, show a + 1 + 1 = a + 2 by omega,
      hfirst] at hcur hprev
    rw [hcur, hprev]
    exact hinitial
  · intro q hq hqt
    dsimp only
    rw [hcurrent ⟨a + q, by omega⟩,
      htoggle ⟨a + q, by omega⟩ ⟨a + q + 1, by omega⟩ rfl]
    exact hrows q hq hqt
  · intro hnext
    dsimp only
    rw [hcurrent ⟨a + t, hbound⟩,
      htoggle ⟨a + t, hbound⟩ ⟨a + t + 1, hnext⟩ rfl]
    have hlast : g (a + t + 1) = false := hafter _ (by omega)
    simpa only [hlast, Bool.not_false] using hterminal hnext

/-- A low prefix either already stops or extends by one uniformly low
original terminal side, without changing the processing mask. -/
theorem exists_rank_certification_scan_of_low_prefix {m n r N : ℕ}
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
    (hinitial :
      cost ⟨a + 1, ha⟩ (g a) b₁ (g (a + 2)) ≤
        cost ⟨a + 1, ha⟩ (!(g a)) b₁ (g (a + 2)) ∧
      (cost ⟨a + 1, ha⟩ (g a) b₁ (g (a + 2)) =
        cost ⟨a + 1, ha⟩ (!(g a)) b₁ (g (a + 2)) → g a = false))
    (hrows : ∀ q (_hq : 1 ≤ q) (hqt : q < t),
      cost ⟨a + q, by omega⟩ (g (a + q - 1)) (g (a + q)) (g (a + q + 1)) ≤ threshold q ∧
        threshold q < cost ⟨a + q, by omega⟩ (g (a + q - 1)) (g (a + q)) (!(g (a + q + 1))))
    (hlastLow : cost ⟨a + t, hbound⟩ (g (a + t - 1)) (g (a + t)) false ≤ threshold t)
    (hendpoint : ∀ hnext : a + t + 1 < N,
      cost ⟨a + t, hbound⟩ (g (a + t - 1)) (g (a + t)) true ≤ threshold t ∨
      ∀ l q, cost ⟨a + t + 1, hnext⟩ l false q ≤ threshold (t + 1)) :
    ∃ t', (t' = t ∨ t' = t + 1) ∧
      ∃ hscan : RankCertificationScanWordHypotheses m n r N lengths words signedOcc signedRoots
        a t' ha b₁ threshold g (Finset.univ.filter (fun i : Fin N => g i.val = true))
          (words (Finset.univ.filter (fun i : Fin N => g i.val = true))),
        ((signedOcc (Finset.univ.filter (fun i : Fin N => g i.val = true))
          ⟨a + t', hscan.end_bound⟩).2.1.length : ℚ) /
          (lengths ⟨a + t', hscan.end_bound⟩ : ℚ) ≤ threshold t' := by
  have hlast : g (a + t + 1) = false := hafter _ (by omega)
  have finish (hboth : ∀ _hnext : a + t + 1 < N,
      cost ⟨a + t, hbound⟩ (g (a + t - 1)) (g (a + t)) true ≤ threshold t) :
      ∃ t', (t' = t ∨ t' = t + 1) ∧
        ∃ hscan : RankCertificationScanWordHypotheses m n r N lengths words signedOcc signedRoots
          a t' ha b₁ threshold g (Finset.univ.filter (fun i : Fin N => g i.val = true))
            (words (Finset.univ.filter (fun i : Fin N => g i.val = true))),
          ((signedOcc (Finset.univ.filter (fun i : Fin N => g i.val = true))
            ⟨a + t', hscan.end_bound⟩).2.1.length : ℚ) /
            (lengths ⟨a + t', hscan.end_bound⟩ : ℚ) ≤ threshold t' := by
    have hscan := rank_certification_scan_word_of_choice_rows hSigned hTables
      a ha b₁ threshold t ht hbound g hfirst hbefore hafter hinitial hrows
        (fun hnext => iff_of_true hlastLow (hboth hnext))
    refine ⟨t, Or.inl rfl, hscan, ?_⟩
    rw [rank_certification_measure_of_choice hTables g ⟨a + t, hscan.end_bound⟩]
    simpa only [hlast] using hlastLow
  by_cases hnext : a + t + 1 < N
  · rcases hendpoint hnext with hboth | hnextLow
    · exact finish (fun _ => hboth)
    · by_cases hboth : cost ⟨a + t, hbound⟩ (g (a + t - 1)) (g (a + t)) true ≤ threshold t
      · exact finish (fun _ => hboth)
      · have hcurrentHigh := lt_of_not_ge hboth
        have hrows' : ∀ q (_hq : 1 ≤ q) (hqt : q < t + 1),
            cost ⟨a + q, by omega⟩ (g (a + q - 1)) (g (a + q)) (g (a + q + 1)) ≤ threshold q ∧
              threshold q < cost ⟨a + q, by omega⟩ (g (a + q - 1)) (g (a + q)) (!(g (a + q +
                  1))) := by
          intro q hq hqt
          by_cases hqt' : q < t
          · exact hrows q hq hqt'
          · have heq : q = t := by omega
            subst q
            simpa only [hlast, Bool.not_false] using And.intro hlastLow hcurrentHigh
        have hafter' : ∀ p, a + (t + 1) < p → g p = false :=
          fun p hp => hafter p (by omega)
        have hterminal' : ∀ _hnextNext : a + (t + 1) + 1 < N,
            (cost ⟨a + (t + 1), by omega⟩ (g (a + (t + 1) - 1)) (g (a + (t + 1))) false ≤
                threshold (t + 1) ↔
              cost ⟨a + (t + 1), by omega⟩ (g (a + (t + 1) - 1)) (g (a + (t + 1))) true ≤
                  threshold (t + 1)) := by
          intro _
          have hlast' : g (a + (t + 1)) = false := by simpa only [Nat.add_assoc] using hlast
          rw [hlast']
          exact iff_of_true (hnextLow _ false) (hnextLow _ true)
        have hscan := rank_certification_scan_word_of_choice_rows hSigned hTables
          a ha b₁ threshold (t + 1) (by omega) (by omega) g hfirst hbefore hafter'
            hinitial hrows' hterminal'
        refine ⟨t + 1, Or.inr rfl, hscan, ?_⟩
        rw [rank_certification_measure_of_choice hTables g ⟨a + (t + 1), hscan.end_bound⟩]
        have hlast' : g (a + (t + 1)) = false := by simpa only [Nat.add_assoc] using hlast
        rw [hlast']
        exact hnextLow _ _
  · exact finish (fun h => False.elim (hnext h))

end BurnsideX.Proof
