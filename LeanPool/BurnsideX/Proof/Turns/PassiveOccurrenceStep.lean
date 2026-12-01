/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Turns.FamilyOccurrenceStep

/-! # Transporting a passive marked occurrence without an upper length bound -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- One active turn transports a passive marked occurrence. Only the active
occurrence needs an upper bound: the passive one is protected by its long
core reserves or by an actual isolating gap. No family realization or
cross-face coherence is assumed in this local statement. -/
theorem exists_passive_occurrence_after_turn {ι : Type*} [LinearOrder ι]
    (m n : ℕ) (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (r : ℕ) (hr : 0 < r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ k, k ≤ r - 1 → RankCoreHypotheses m n k triangles)
    (E : ι → ι → Prop) (i j : ι) (hne : j ≠ i)
    (A B a b : FreeGroup (Fin m)) (hA : A ∈ canonicalWords n (r - 1))
    (ha : a ^ n ∈ relators n r) (hb : b ^ n ∈ relators n r)
    (L u R M z T P w Q : List (Fin m × Bool)) (K J d : ℕ)
    (hmaxU : IsMaximalRankOccurrence n r A L u R)
    (hmaxZ : IsMaximalRankOccurrence n r A M z T)
    (hu : u <+: (List.replicate K a.toWord).flatten)
    (hz : z <+: (List.replicate J b.toWord).flatten)
    (hulo : 16 * a.toWord.length ≤ u.length)
    (huhi : u.length ≤ (n - 46) * a.toWord.length)
    (hblen : b.toWord.length = d) (hdpos : 0 < d)
    (hcore : z = P ++ w ++ Q)
    (hzlong : E i j → 47 * b.toWord.length ≤ z.length)
    (horderRight : i < j → L.length < M.length)
    (horderLeft : j < i → M.length < L.length)
    (hreserveLeft : E i j → i < j → 31 * d ≤ P.length)
    (hreserveRight : E i j → j < i → 31 * d ≤ Q.length)
    (hisolatedRight : i < j → ¬E i j →
      IsRankIsolatedToRight n r A (L, u, R) (M, z, T))
    (hisolatedLeft : j < i → ¬E i j →
      IsRankIsolatedToRight n r A (M, z, T) (L, u, R))
    (hB : B = rankCanonicalForm n (r - 1)
      (FreeGroup.mk L * (a ^ n)⁻¹ * FreeGroup.mk u * FreeGroup.mk R)) :
    ∃ newOcc : List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool),
    ∃ newRoot : FreeGroup (Fin m), ∃ newLeft newRight : List (Fin m × Bool),
      RankTurnOccurrenceTransportHypotheses m n r E i j d B (M, z, T) b w P Q
        newOcc newRoot newLeft newRight := by
  classical
  have hhi30 : u.length ≤ (n - 30) * a.toWord.length :=
    huhi.trans (Nat.mul_le_mul_right a.toWord.length (by omega))
  rcases lt_trichotomy i j with hij | heq | hji
  · by_cases hedge : E i j
    · obtain ⟨C, M', P', b', N, _, hC, hnew, hb', hblen', hperiod, _, hchange, hchange'⟩ :=
        exists_rank_turn_with_protected_right_neighbour_core m n hm hn hbound r hr hprev
          A a b hA ha hb L u R M z T P w Q K J hmaxU hmaxZ hu hz hulo huhi
          (hzlong hedge) (horderRight hij) hcore
          (by simpa only [hblen] using hreserveLeft hedge hij)
      have hCB : C = B := hC.trans hB.symm
      rw [hCB] at hnew
      refine ⟨(M', P' ++ w ++ Q, T), b', P', Q,
        hnew, hb', ⟨N, hperiod⟩, hblen'.trans hblen, rfl,
        (fun hji => False.elim (lt_asymm hij hji)), (fun _ => ⟨rfl, rfl⟩),
        (fun hnot => False.elim (hnot hedge)), ?_, ?_⟩
      · simpa only [hblen] using hchange
      · simpa only [hblen] using hchange'
    · obtain ⟨_, _, gap, c, hc, hM, hR, hgap⟩ :=
        (isRankIsolatedToRight_iff n r A (L, u, R) (M, z, T)).mp (hisolatedRight hij hedge)
      dsimp only at hM hR
      obtain ⟨C, M', _, hC, hnew⟩ := exists_isolated_turn_preserving_right
        m n hm hn hbound r hr hprev A a c hA ha hc L u gap z T K
          (by simpa only [hR] using hmaxU) (by simpa only [hM] using hmaxZ)
          hu (by omega) hhi30 hgap
      have hCB : C = B := hC.trans (by simpa only [hR] using hB.symm)
      rw [hCB] at hnew
      exact ⟨(M', z, T), b, P, Q, hnew, hb, ⟨J, hz⟩, hblen, hcore,
        (fun hji => False.elim (lt_asymm hij hji)), (fun _ => ⟨rfl, rfl⟩),
        (fun _ => ⟨rfl, rfl, rfl, rfl⟩), by dsimp only; omega, by dsimp only; omega⟩
  · exact False.elim (hne heq.symm)
  · by_cases hedge : E i j
    · obtain ⟨C, Q', T', N, _, hC, hnew, hperiod, _, hchange, hchange'⟩ :=
        exists_rank_turn_with_protected_left_neighbour_core m n hm hn hbound r hr hprev
          A a b hA ha hb L u R M z T P w Q K J hmaxU hmaxZ hu hz hulo huhi
          (hzlong hedge) (horderLeft hji) hcore
          (by simpa only [hblen] using hreserveRight hedge hji)
      have hCB : C = B := hC.trans hB.symm
      rw [hCB] at hnew
      refine ⟨(M, P ++ w ++ Q', T'), b, P, Q',
        hnew, hb, ⟨N, hperiod⟩, hblen, rfl,
        (fun _ => ⟨rfl, rfl⟩), (fun hij => False.elim (lt_asymm hji hij)),
        (fun hnot => False.elim (hnot hedge)), ?_, ?_⟩
      · simpa only [hblen] using hchange
      · simpa only [hblen] using hchange'
    · obtain ⟨_, _, gap, c, hc, hL, hT, hgap⟩ :=
        (isRankIsolatedToRight_iff n r A (M, z, T) (L, u, R)).mp (hisolatedLeft hji hedge)
      dsimp only at hL hT
      obtain ⟨C, T', _, hC, hnew⟩ := exists_isolated_turn_preserving_left
        m n hm hn hbound r hr hprev A a c hA ha hc M z gap u R K
          (by simpa only [hT, List.append_assoc] using hmaxZ)
          (by simpa only [hL] using hmaxU) hu (by omega) hhi30 hgap
      have hCB : C = B := hC.trans (by simpa only [hL] using hB.symm)
      rw [hCB] at hnew
      exact ⟨(M, z, T'), b, P, Q, hnew, hb, ⟨J, hz⟩, hblen, hcore,
        (fun _ => ⟨rfl, rfl⟩), (fun hij => False.elim (lt_asymm hji hij)),
        (fun _ => ⟨rfl, rfl, rfl, rfl⟩), by dsimp only; omega, by dsimp only; omega⟩

end BurnsideX.Proof
