/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Turns.TypeTwo
public import LeanPool.BurnsideX.Proof.Turns.InfluenceRight

/-! # Constructing a turn together with its neighbour correspondence -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- The n−46 upper bound ensures that the actual Type-2 output retains at
least sixteen periods. All context and period witnesses are kept together. -/
theorem exists_long_type_two_rank_turn (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (r : ℕ) (hr : 0 < r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ r - 1 → RankCoreHypotheses m n i triangles)
    (a A : FreeGroup (Fin m)) (ha : a ^ n ∈ relators n r)
    (hA : A ∈ canonicalWords n (r - 1)) (L u R : List (Fin m × Bool))
    (hmax : IsMaximalRankOccurrence n r A L u R)
    (K : ℕ) (hu : u <+: (List.replicate K a.toWord).flatten)
    (hlo : 16 * a.toWord.length ≤ u.length)
    (hhi : u.length ≤ (n - 46) * a.toWord.length) :
    ∃ B p q d₁ d₂ d₃ e₁ e₂ e₃ : FreeGroup (Fin m), ∃ v' : List (Fin m × Bool),
      IsRankTurn n r A B ∧
      B = rankCanonicalForm n (r - 1) (FreeGroup.mk L * (a ^ n)⁻¹ * FreeGroup.mk u * FreeGroup.mk
          R) ∧
      IsCanonicalTriangle n (r - 1) d₁ d₂ d₃ ∧ IsCanonicalTriangle n (r - 1) e₁ e₂ e₃ ∧
      L = p.toWord ++ d₁.toWord ∧ R = e₂.toWord ++ q.toWord ∧
      ((a ^ n)⁻¹ * FreeGroup.mk u).toWord = d₂.toWord ++ v' ++ e₁.toWord ∧
      B.toWord = p.toWord ++ d₃.toWord ++ v' ++ e₃.toWord ++ q.toWord ∧
      16 * a.toWord.length ≤ v'.length ∧ u <+: (List.replicate n a.toWord).flatten ∧
      (n - 30) * a.toWord.length < u.length + v'.length := by
  have hhi30 : u.length ≤ (n - 30) * a.toWord.length :=
    hhi.trans (Nat.mul_le_mul_right a.toWord.length (by omega))
  obtain ⟨B, p, q, d₁, d₂, d₃, e₁, e₂, e₃, v', hturn, hforward, hD, hE, _, hL, hR, hvword, hwordB,
      hloss⟩ :=
    exists_type_two_rank_turn_of_length_bounds m n hm hn hbound r hr hprev
      a A ((a ^ n)⁻¹ * FreeGroup.mk u) ha hA L u R hmax K hu (by omega) hhi30 rfl
  have hulen : u.length ≤ n * a.toWord.length :=
    hhi.trans (Nat.mul_le_mul_right a.toWord.length (Nat.sub_le n 46))
  have hcyc := (root_properties_of_pow_mem_relators n r (by omega) hr a ha).2
  have hsum := (complement_prefix_and_length a hcyc n u K hu hulen
    ((a ^ n)⁻¹ * FreeGroup.mk u) rfl).2
  have hn46 : n * a.toWord.length = (n - 46) * a.toWord.length + 46 * a.toWord.length := by
    rw [← Nat.add_mul, Nat.sub_add_cancel (show 46 ≤ n by omega)]
  have hn30 : n * a.toWord.length = (n - 30) * a.toWord.length + 30 * a.toWord.length := by
    rw [← Nat.add_mul, Nat.sub_add_cancel (show 30 ≤ n by omega)]
  refine ⟨B, p, q, d₁, d₂, d₃, e₁, e₂, e₃, v', hturn, ?_, hD, hE, hL, hR, hvword, hwordB,
    by omega, prefix_replicate_of_prefix_length_le a.toWord u K n hu hulen, by omega⟩
  simpa only [mul_assoc] using hforward

/-- A bounded turn constructs the corresponding occurrence on its left,
with the original starting context and aligned root. -/
theorem exists_rank_turn_with_left_correspondence (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (r : ℕ) (hr : 0 < r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ r - 1 → RankCoreHypotheses m n i triangles)
    (A a b : FreeGroup (Fin m)) (hA : A ∈ canonicalWords n (r - 1))
    (ha : a ^ n ∈ relators n r) (hb : b ^ n ∈ relators n r)
    (L u R M z T : List (Fin m × Bool)) (K J : ℕ)
    (hmaxU : IsMaximalRankOccurrence n r A L u R) (hmaxZ : IsMaximalRankOccurrence n r A M z T)
    (hu : u <+: (List.replicate K a.toWord).flatten) (hz : z <+: (List.replicate J
        b.toWord).flatten)
    (hulo : 16 * a.toWord.length ≤ u.length) (huhi : u.length ≤ (n - 46) * a.toWord.length)
    (hzlo : 47 * b.toWord.length ≤ z.length) (horder : M.length < L.length) :
    ∃ B : FreeGroup (Fin m), ∃ z' T' : List (Fin m × Bool), ∃ N : ℕ, ∃ x : List (Fin m × Bool),
      IsRankTurn n r A B ∧
      B = rankCanonicalForm n (r - 1) (FreeGroup.mk L * (a ^ n)⁻¹ * FreeGroup.mk u * FreeGroup.mk
          R) ∧
      IsMaximalRankOccurrence n r B M z' T' ∧ z' <+: (List.replicate N b.toWord).flatten ∧
      x <+: z ∧ x <+: z' ∧ 16 * b.toWord.length ≤ x.length ∧
      z.length < z'.length + 31 * b.toWord.length ∧ z'.length < z.length + 31 * b.toWord.length ∧
      z.length < x.length + 31 * b.toWord.length ∧ z'.length < x.length + 31 * b.toWord.length := by
  obtain ⟨B, p, q, d₁, d₂, d₃, e₁, e₂, e₃, v', hturn, hforward, hD, hE, hL, hR,
    hvword, hwordB, hvlong, huN, _⟩ := exists_long_type_two_rank_turn m n hm hn hbound r hr hprev
      a A ha hA L u R hmaxU K hu hulo huhi
  have hwordA := ((isMaximalRankOccurrence_iff n r A L u R).mp hmaxU).2.1
  obtain ⟨z', T', N, x, hnew, hperiod, hx, hx', hxlong, _, hlen, hlen', htrace, htrace'⟩ :=
    exists_left_corresponding_occurrence_of_type_two m n hm hn hbound r hr hprev
      A B a ((a ^ n)⁻¹ * FreeGroup.mk u) p q d₁ d₂ d₃ e₁ e₂ e₃ b hA ha hb hD hE u v' M z T J
      (by simpa only [hL, hR, List.append_assoc] using hwordA) hwordB
      (by simpa only [hL, hR] using hmaxU) hmaxZ huN hz rfl hvword hulo hvlong
      hzlo (by simpa only [← hL] using horder)
  exact ⟨B, z', T', N, x, hturn, hforward, hnew, hperiod, hx, hx', hxlong, hlen, hlen', htrace,
      htrace'⟩

/-- The corresponding constructed right neighbour retains its right context
and a long suffix. Its new aligned period has the old period's length. -/
theorem exists_rank_turn_with_right_correspondence (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (r : ℕ) (hr : 0 < r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ r - 1 → RankCoreHypotheses m n i triangles)
    (A a b : FreeGroup (Fin m)) (hA : A ∈ canonicalWords n (r - 1))
    (ha : a ^ n ∈ relators n r) (hb : b ^ n ∈ relators n r)
    (L u R M z T : List (Fin m × Bool)) (K J : ℕ)
    (hmaxU : IsMaximalRankOccurrence n r A L u R) (hmaxZ : IsMaximalRankOccurrence n r A M z T)
    (hu : u <+: (List.replicate K a.toWord).flatten) (hz : z <+: (List.replicate J
        b.toWord).flatten)
    (hulo : 16 * a.toWord.length ≤ u.length) (huhi : u.length ≤ (n - 46) * a.toWord.length)
    (hzlo : 47 * b.toWord.length ≤ z.length) (horder : L.length < M.length) :
    ∃ B : FreeGroup (Fin m), ∃ L' z' : List (Fin m × Bool), ∃ c : FreeGroup (Fin m), ∃ N : ℕ,
    ∃ x : List (Fin m × Bool), IsRankTurn n r A B ∧
      B = rankCanonicalForm n (r - 1) (FreeGroup.mk L * (a ^ n)⁻¹ * FreeGroup.mk u * FreeGroup.mk
          R) ∧
      IsMaximalRankOccurrence n r B L' z' T ∧ c ^ n ∈ relators n r ∧ c.toWord.length =
          b.toWord.length ∧
      z' <+: (List.replicate N c.toWord).flatten ∧ x <:+ z ∧ x <:+ z' ∧ 16 * b.toWord.length ≤
          x.length ∧
      z.length < z'.length + 31 * b.toWord.length ∧ z'.length < z.length + 31 * b.toWord.length ∧
      z.length < x.length + 31 * b.toWord.length ∧ z'.length < x.length + 31 * b.toWord.length := by
  obtain ⟨B, p, q, d₁, d₂, d₃, e₁, e₂, e₃, v', hturn, hforward, hD, hE, hL, hR,
    hvword, hwordB, hvlong, huN, _⟩ := exists_long_type_two_rank_turn m n hm hn hbound r hr hprev
      a A ha hA L u R hmaxU K hu hulo huhi
  have hwordA := ((isMaximalRankOccurrence_iff n r A L u R).mp hmaxU).2.1
  obtain ⟨L', z', c, N, x, hnew, hc, hclen, hperiod, hx, hx', hxlong, _, hlen, hlen', htrace,
      htrace'⟩ :=
    exists_right_corresponding_occurrence_of_type_two m n hm hn hbound r hr hprev
      A B a ((a ^ n)⁻¹ * FreeGroup.mk u) p q d₁ d₂ d₃ e₁ e₂ e₃ b hA ha hb hD hE u v' M z T J
      (by simpa only [hL, hR, List.append_assoc] using hwordA) hwordB
      (by simpa only [hL, hR] using hmaxU) hmaxZ huN hz rfl hvword hulo hvlong
      hzlo (by simpa only [← hL] using horder)
  exact ⟨B, L', z', c, N, x, hturn, hforward, hnew, hc, hclen, hperiod, hx, hx', hxlong, hlen,
      hlen', htrace, htrace'⟩

end BurnsideX.Proof
