/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module
public import LeanPool.BurnsideX.Proof.Turns.FamilyInterface

public import LeanPool.BurnsideX.Proof.Turns.MixedIsolation

/-! # A stable middle turn constructs the required separating gap -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- The stable upper bound pays for zero, one, or two interacting neighbours.
An already isolated outer occurrence can be short; an interacting one must
have at least forty-seven periods. The actual middle turn and the separating
output gap are constructed together. Take q=15 for isolation, or q=45 and
k≥1 for strong isolation. -/
theorem exists_stable_middle_turn_with_isolating_gap (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (r : ℕ) (hr : 0 < r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ r - 1 → RankCoreHypotheses m n i triangles)
    (A a b c : FreeGroup (Fin m)) (hA : A ∈ canonicalWords n (r - 1))
    (ha : a ^ n ∈ relators n r) (hb : b ^ n ∈ relators n r) (hc : c ^ n ∈ relators n r)
    (L₁ u₁ R₁ L₂ u₂ R₂ L₃ u₃ R₃ : List (Fin m × Bool)) (K₁ K₂ K₃ k q l t : ℕ)
    (h₁ : IsMaximalRankOccurrence n r A L₁ u₁ R₁)
    (h₂ : IsMaximalRankOccurrence n r A L₂ u₂ R₂)
    (h₃ : IsMaximalRankOccurrence n r A L₃ u₃ R₃)
    (hp₁ : u₁ <+: (List.replicate K₁ a.toWord).flatten)
    (hp₂ : u₂ <+: (List.replicate K₂ b.toWord).flatten)
    (hp₃ : u₃ <+: (List.replicate K₃ c.toWord).flatten)
    (horder₁ : L₁.length < L₂.length) (horder₂ : L₂.length < L₃.length)
    (hlo : 16 * b.toWord.length ≤ u₂.length)
    (hhi : u₂.length ≤ (n - (60 + 31 * k)) * b.toWord.length) (hk : k ≤ 2)
    (hleft : (l = 0 ∧ ∃ M : List (Fin m × Bool), ∃ d : FreeGroup (Fin m),
        d ^ n ∈ relators n r ∧ L₂ = L₁ ++ u₁ ++ M ∧ R₁ = M ++ u₂ ++ R₂ ∧
          (List.replicate 15 d.toWord).flatten <:+: M) ∨
      (l = 16 * b.toWord.length ∧ 47 * a.toWord.length ≤ u₁.length))
    (hright : (t = 0 ∧ ∃ M : List (Fin m × Bool), ∃ d : FreeGroup (Fin m),
        d ^ n ∈ relators n r ∧ L₃ = L₂ ++ u₂ ++ M ∧ R₂ = M ++ u₃ ++ R₃ ∧
          (List.replicate 15 d.toWord).flatten <:+: M) ∨
      (t = 16 * b.toWord.length ∧ 47 * c.toWord.length ≤ u₃.length))
    (hloss : l + t = 16 * k * b.toWord.length) (hq : 0 < q) (hqbound : q ≤ 30 + 15 * k) :
    ∃ B : FreeGroup (Fin m), ∃ u₁' R₁' L₃' u₃' M : List (Fin m × Bool), ∃ d : FreeGroup (Fin m),
      IsRankTurn n r A B ∧
      B = rankCanonicalForm n (r - 1) (FreeGroup.mk L₂ * (b ^ n)⁻¹ * FreeGroup.mk u₂ *
          FreeGroup.mk R₂) ∧
      IsMaximalRankOccurrence n r B L₁ u₁' R₁' ∧ IsMaximalRankOccurrence n r B L₃' u₃' R₃ ∧
      L₃' = L₁ ++ u₁' ++ M ∧ R₁' = M ++ u₃' ++ R₃ ∧
      d ^ n ∈ relators n r ∧ d.toWord.length = b.toWord.length ∧
      (List.replicate q d.toWord).flatten <:+: M := by
  have hhi46 : u₂.length ≤ (n - 46) * b.toWord.length :=
    hhi.trans (Nat.mul_le_mul_right b.toWord.length (by omega))
  obtain ⟨B, p, s, d₁, d₂, d₃, e₁, e₂, e₃, v', hturn, hforward, hD, hE, hL, hR,
    hvword, hwordB, hvlong, huN, hbudget⟩ := exists_long_type_two_rank_turn m n hm hn hbound r hr
        hprev
      b A hb hA L₂ u₂ R₂ h₂ K₂ hp₂ hlo hhi46
  have hseed := rank_turn_seed_budget_of_stability n k b.toWord.length u₂.length v'.length l t q
    hbound hk hhi hbudget hloss hqbound
  obtain ⟨u₁', R₁', L₃', u₃', M, d, hnew₁, hnew₃, hM, hR₁', hd, hdlen, hpower⟩ :=
    exists_gap_after_type_two_with_boundary_allowances m n hm hn hbound r hr hprev
      A B a b c p s d₁ d₂ d₃ e₁ e₂ e₃ hA ha hb hc hD hE
      L₁ u₁ R₁ L₂ u₂ R₂ L₃ u₃ R₃ v' K₁ K₃ q l t h₁ h₂ h₃ hp₁ huN hp₃ horder₁ horder₂
      hL hR hvword hwordB hlo hvlong hleft hright hq hseed
  exact ⟨B, u₁', R₁', L₃', u₃', M, d, hturn, hforward, hnew₁, hnew₃, hM, hR₁', hd, hdlen, hpower⟩

end BurnsideX.Proof
