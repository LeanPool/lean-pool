/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Turns.Correspondence
public import LeanPool.BurnsideX.ART.Word.ProtectedCore

/-! # Actual turns preserve a reserved central trace in a neighbouring occurrence -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- A turn to the right preserves the fixed core and its entire starting
context when thirty-one periods were reserved after that core. The result
also retains the actual turn formula and quantitative neighbour bounds. -/
theorem exists_rank_turn_with_protected_left_neighbour_core (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (r : ℕ) (hr : 0 < r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ r - 1 → RankCoreHypotheses m n i triangles)
    (A a b : FreeGroup (Fin m)) (hA : A ∈ canonicalWords n (r - 1))
    (ha : a ^ n ∈ relators n r) (hb : b ^ n ∈ relators n r)
    (L u R M z T P w Q : List (Fin m × Bool)) (K J : ℕ)
    (hmaxU : IsMaximalRankOccurrence n r A L u R) (hmaxZ : IsMaximalRankOccurrence n r A M z T)
    (hu : u <+: (List.replicate K a.toWord).flatten) (hz : z <+: (List.replicate J
        b.toWord).flatten)
    (hulo : 16 * a.toWord.length ≤ u.length) (huhi : u.length ≤ (n - 46) * a.toWord.length)
    (hzlo : 47 * b.toWord.length ≤ z.length) (horder : M.length < L.length)
    (hcore : z = P ++ w ++ Q) (hreserve : 31 * b.toWord.length ≤ Q.length) :
    ∃ B : FreeGroup (Fin m), ∃ Q' T' : List (Fin m × Bool), ∃ N : ℕ,
      IsRankTurn n r A B ∧
      B = rankCanonicalForm n (r - 1) (FreeGroup.mk L * (a ^ n)⁻¹ * FreeGroup.mk u * FreeGroup.mk
          R) ∧
      IsMaximalRankOccurrence n r B M (P ++ w ++ Q') T' ∧
      P ++ w ++ Q' <+: (List.replicate N b.toWord).flatten ∧
      B.toWord = (M ++ P) ++ w ++ (Q' ++ T') ∧
      z.length < (P ++ w ++ Q').length + 31 * b.toWord.length ∧
      (P ++ w ++ Q').length < z.length + 31 * b.toWord.length := by
  obtain ⟨B, z', T', N, x, hturn, hforward, hnew, hperiod, hx, hx', _, hchange, hchange', htrace,
      _⟩ :=
    exists_rank_turn_with_left_correspondence m n hm hn hbound r hr hprev A a b hA ha hb
      L u R M z T K J hmaxU hmaxZ hu hz hulo huhi hzlo horder
  obtain ⟨Q', hcore'⟩ := exists_protected_middle_after_shared_prefix z z' P w Q x (31 *
      b.toWord.length)
    hcore hx hx' htrace hreserve
  have hword := ((isMaximalRankOccurrence_iff n r B M z' T').mp hnew).2.1
  refine ⟨B, Q', T', N, hturn, hforward, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [hcore'] using hnew
  · simpa only [hcore'] using hperiod
  · simpa only [hcore', List.append_assoc] using hword
  · simpa only [hcore'] using hchange
  · simpa only [hcore'] using hchange'

/-- A turn to the left preserves the fixed core and its entire ending
context when thirty-one periods were reserved before the core. The new
left-aligned period may rotate but retains the original period's length. -/
theorem exists_rank_turn_with_protected_right_neighbour_core (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (r : ℕ) (hr : 0 < r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ r - 1 → RankCoreHypotheses m n i triangles)
    (A a b : FreeGroup (Fin m)) (hA : A ∈ canonicalWords n (r - 1))
    (ha : a ^ n ∈ relators n r) (hb : b ^ n ∈ relators n r)
    (L u R M z T P w Q : List (Fin m × Bool)) (K J : ℕ)
    (hmaxU : IsMaximalRankOccurrence n r A L u R) (hmaxZ : IsMaximalRankOccurrence n r A M z T)
    (hu : u <+: (List.replicate K a.toWord).flatten) (hz : z <+: (List.replicate J
        b.toWord).flatten)
    (hulo : 16 * a.toWord.length ≤ u.length) (huhi : u.length ≤ (n - 46) * a.toWord.length)
    (hzlo : 47 * b.toWord.length ≤ z.length) (horder : L.length < M.length)
    (hcore : z = P ++ w ++ Q) (hreserve : 31 * b.toWord.length ≤ P.length) :
    ∃ B : FreeGroup (Fin m), ∃ M' P' : List (Fin m × Bool), ∃ c : FreeGroup (Fin m), ∃ N : ℕ,
      IsRankTurn n r A B ∧
      B = rankCanonicalForm n (r - 1) (FreeGroup.mk L * (a ^ n)⁻¹ * FreeGroup.mk u * FreeGroup.mk
          R) ∧
      IsMaximalRankOccurrence n r B M' (P' ++ w ++ Q) T ∧ c ^ n ∈ relators n r ∧
      c.toWord.length = b.toWord.length ∧ P' ++ w ++ Q <+: (List.replicate N c.toWord).flatten ∧
      B.toWord = (M' ++ P') ++ w ++ (Q ++ T) ∧
      z.length < (P' ++ w ++ Q).length + 31 * b.toWord.length ∧
      (P' ++ w ++ Q).length < z.length + 31 * b.toWord.length := by
  obtain ⟨B, M', z', c, N, x, hturn, hforward, hnew, hc, hclen, hperiod, hx, hx', _, hchange,
      hchange', htrace, _⟩ :=
    exists_rank_turn_with_right_correspondence m n hm hn hbound r hr hprev A a b hA ha hb
      L u R M z T K J hmaxU hmaxZ hu hz hulo huhi hzlo horder
  obtain ⟨P', hcore'⟩ := exists_protected_middle_after_shared_suffix z z' P w Q x (31 *
      b.toWord.length)
    hcore hx hx' htrace hreserve
  have hword := ((isMaximalRankOccurrence_iff n r B M' z' T).mp hnew).2.1
  refine ⟨B, M', P', c, N, hturn, hforward, ?_, hc, hclen, ?_, ?_, ?_, ?_⟩
  · simpa only [hcore'] using hnew
  · simpa only [hcore'] using hperiod
  · simpa only [hcore', List.append_assoc] using hword
  · simpa only [hcore'] using hchange
  · simpa only [hcore'] using hchange'

end BurnsideX.Proof
