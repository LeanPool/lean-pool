/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Turns.Isolation
public import LeanPool.BurnsideX.Proof.Turns.TypeTwo

/-! # Actual isolated turns preserve each other and commute -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- Turning the left occurrence leaves the right occurrence and its right
context intact when their gap contains a rank-r fifteenth power. -/
theorem exists_isolated_turn_preserving_right (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (r : ℕ) (hr : 0 < r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ r - 1 → RankCoreHypotheses m n i triangles)
    (A a c : FreeGroup (Fin m)) (hA : A ∈ canonicalWords n (r - 1))
    (ha : a ^ n ∈ relators n r) (hc : c ^ n ∈ relators n r)
    (L u M z R : List (Fin m × Bool)) (K : ℕ)
    (hmaxU : IsMaximalRankOccurrence n r A L u (M ++ z ++ R))
    (hmaxZ : IsMaximalRankOccurrence n r A (L ++ u ++ M) z R)
    (hu : u <+: (List.replicate K a.toWord).flatten)
    (hlo : 15 * a.toWord.length ≤ u.length)
    (hhi : u.length ≤ (n - 30) * a.toWord.length)
    (hgap : (List.replicate 15 c.toWord).flatten <:+: M) :
    ∃ B : FreeGroup (Fin m), ∃ L' : List (Fin m × Bool),
      IsRankTurn n r A B ∧
      B = rankCanonicalForm n (r - 1)
        (FreeGroup.mk L * (a ^ n)⁻¹ * FreeGroup.mk u * FreeGroup.mk (M ++ z ++ R)) ∧
      IsMaximalRankOccurrence n r B L' z R := by
  have hane : a.toWord ≠ [] := fun h =>
    (root_properties_of_pow_mem_relators n r (by omega) hr a ha).1.ne_one
      (FreeGroup.toWord_eq_nil_iff.mp h)
  obtain ⟨k, b, hb, hbshort, hdecomp⟩ := PowerRemainder.exists_of_prefix_power a.toWord u hane K hu
  let v := (a ^ n)⁻¹ * FreeGroup.mk u
  obtain ⟨B, p, q, d₁, d₂, d₃, e₁, e₂, e₃, v', hturn, hforward, _, hE, _, _, hR,
    _, hwordB, _⟩ := exists_type_two_rank_turn m n hm hn hbound r hr hprev
      a A v ha hA L u (M ++ z ++ R) b hmaxU k hb hbshort hdecomp hlo hhi rfl
  have hwordA := ((isMaximalRankOccurrence_iff n r A L u (M ++ z ++ R)).mp hmaxU).2.1
  obtain ⟨S, _, _, _, hnew⟩ := exists_unchanged_occurrence_beyond_isolating_gap m n hm hn hbound r
      hr hprev
    A B e₂ c (L ++ u) (p.toWord ++ d₃.toWord ++ v' ++ e₃.toWord) M z R q.toWord
    (by simpa only [List.append_assoc] using hwordA)
    (by simpa only [List.append_assoc] using hwordB) hR.symm hmaxZ hE.free.2.1 hc hgap
  refine ⟨B, p.toWord ++ d₃.toWord ++ v' ++ e₃.toWord ++ S, hturn, ?_, hnew⟩
  simpa only [v, mul_assoc] using hforward

/-- The symmetric statement, proved using the other correcting side rather
than imposing a new symmetry assumption on selected triangles. -/
theorem exists_isolated_turn_preserving_left (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (r : ℕ) (hr : 0 < r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ r - 1 → RankCoreHypotheses m n i triangles)
    (A b c : FreeGroup (Fin m)) (hA : A ∈ canonicalWords n (r - 1))
    (hb : b ^ n ∈ relators n r) (hc : c ^ n ∈ relators n r)
    (L u M z R : List (Fin m × Bool)) (K : ℕ)
    (hmaxU : IsMaximalRankOccurrence n r A L u (M ++ z ++ R))
    (hmaxZ : IsMaximalRankOccurrence n r A (L ++ u ++ M) z R)
    (hz : z <+: (List.replicate K b.toWord).flatten)
    (hlo : 15 * b.toWord.length ≤ z.length)
    (hhi : z.length ≤ (n - 30) * b.toWord.length)
    (hgap : (List.replicate 15 c.toWord).flatten <:+: M) :
    ∃ B : FreeGroup (Fin m), ∃ R' : List (Fin m × Bool),
      IsRankTurn n r A B ∧
      B = rankCanonicalForm n (r - 1)
        (FreeGroup.mk (L ++ u ++ M) * (b ^ n)⁻¹ * FreeGroup.mk z * FreeGroup.mk R) ∧
      IsMaximalRankOccurrence n r B L u R' := by
  have hbne : b.toWord ≠ [] := fun h =>
    (root_properties_of_pow_mem_relators n r (by omega) hr b hb).1.ne_one
      (FreeGroup.toWord_eq_nil_iff.mp h)
  obtain ⟨k, d, hd, hdshort, hdecomp⟩ := PowerRemainder.exists_of_prefix_power b.toWord z hbne K hz
  let v := (b ^ n)⁻¹ * FreeGroup.mk z
  obtain ⟨B, p, q, d₁, d₂, d₃, e₁, e₂, e₃, v', hturn, hforward, hD, _, _, hL, _,
    _, hwordB, _⟩ := exists_type_two_rank_turn m n hm hn hbound r hr hprev
      b A v hb hA (L ++ u ++ M) z R d hmaxZ k hd hdshort hdecomp hlo hhi rfl
  have hwordA := ((isMaximalRankOccurrence_iff n r A L u (M ++ z ++ R)).mp hmaxU).2.1
  obtain ⟨S, _, _, _, hnew⟩ := exists_unchanged_occurrence_before_isolating_gap m n hm hn hbound r
      hr hprev
    A B d₁ c L u M (z ++ R) p.toWord (d₃.toWord ++ v' ++ e₃.toWord ++ q.toWord)
    (by simpa only [List.append_assoc] using hwordA)
    (by simpa only [List.append_assoc] using hwordB) hL.symm
    (by simpa only [List.append_assoc] using hmaxU) hD.free.1 hc hgap
  refine ⟨B, S ++ (d₃.toWord ++ v' ++ e₃.toWord ++ q.toWord), hturn, ?_, hnew⟩
  simpa only [v, mul_assoc] using hforward

end BurnsideX.Proof
