/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Turns.InfluenceRight
public import LeanPool.BurnsideX.Proof.Turns.CorrespondenceOrder
public import LeanPool.BurnsideX.Proof.Turns.EndpointUniqueness
public import LeanPool.BurnsideX.Proof.Turns.MaximalOrder

/-! # The actual prolonged complement remains between its corresponding neighbours -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- A corresponding old left neighbour starts before the designated maximal
complement. Its actual retained trace fixes this order even when a supplied
correspondence witness was chosen independently in the same output word. -/
theorem left_corresponding_occurrence_start_lt_complement
    (m n : ℕ) (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (r : ℕ) (hr : 0 < r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ r - 1 → RankCoreHypotheses m n i triangles)
    (A B a V p q d₁ d₂ d₃ e₁ e₂ e₃ b c : FreeGroup (Fin m))
    (hA : A ∈ canonicalWords n (r - 1))
    (ha : a ^ n ∈ relators n r) (hb : b ^ n ∈ relators n r) (hc : c ^ n ∈ relators n r)
    (hD : IsCanonicalTriangle n (r - 1) d₁ d₂ d₃)
    (hE : IsCanonicalTriangle n (r - 1) e₁ e₂ e₃)
    (u v' L z R M v₁ v₂ T : List (Fin m × Bool)) (K J : ℕ)
    (hwordA : A.toWord = p.toWord ++ d₁.toWord ++ u ++ e₂.toWord ++ q.toWord)
    (hwordB : B.toWord = p.toWord ++ d₃.toWord ++ v' ++ e₃.toWord ++ q.toWord)
    (hmaxU : IsMaximalRankOccurrence n r A (p.toWord ++ d₁.toWord) u (e₂.toWord ++ q.toWord))
    (hmaxZ : IsMaximalRankOccurrence n r A L z R)
    (hu : u <+: (List.replicate n a.toWord).flatten)
    (hz : z <+: (List.replicate K b.toWord).flatten)
    (hV : V = (a ^ n)⁻¹ * FreeGroup.mk u)
    (hVword : V.toWord = d₂.toWord ++ v' ++ e₁.toWord)
    (huLong : 16 * a.toWord.length ≤ u.length)
    (hvLong : 16 * a.toWord.length ≤ v'.length)
    (hzLong : 47 * b.toWord.length ≤ z.length)
    (hcentral : IsMaximalRankOccurrence n r B M (v₁ ++ v' ++ v₂) T)
    (hcentralPeriod : v₁ ++ v' ++ v₂ <+: (List.replicate J c.toWord).flatten)
    (hclen : c.toWord.length = a.toWord.length)
    (horder : L.length < (p.toWord ++ d₁.toWord).length)
    (hcap : p.toWord ++ d₃.toWord = M ++ v₁)
    (hshort : v₁.length < 15 * a.toWord.length)
    (Y : List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool))
    (hY : IsMaximalRankOccurrence n r B Y.1 Y.2.1 Y.2.2)
    (hYstart : Y.1 = L) : Y.1.length < M.length := by
  obtain ⟨z', R', N, x, hnew, hperiod, _, hx, hxlong, hxouter, _, _, _, _⟩ :=
    exists_left_corresponding_occurrence_of_type_two m n hm hn hbound r hr hprev
      A B a V p q d₁ d₂ d₃ e₁ e₂ e₃ b hA ha hb hD hE u v' L z R K
      hwordA hwordB hmaxU hmaxZ hu hz hV hVword huLong hvLong hzLong horder
  have hcaplen := congrArg List.length hcap
  simp only [List.length_append] at hcaplen
  have hbefore := hcentral.starts_before_of_long_prefix_before_short_cap
    m n hm hn hbound r hr hprev B M (v₁ ++ v' ++ v₂) T L z' R' x hnew
      c b hc hb J N v₁.length hcentralPeriod hperiod hx hxlong
      (by rw [hclen]; omega) (by simp only [List.length_append]; omega) (by omega)
  have hsame : (L, z', R') = Y :=
    maximalRankOccurrence_start_injOn n r B hnew hY (by
      change L.length = Y.1.length
      rw [hYstart])
  have hstart := congrArg (fun t : List (Fin m × Bool) × List (Fin m × Bool) × List
      (Fin m × Bool) =>
    t.1.length) hsame
  change L.length = Y.1.length at hstart
  rwa [hstart] at hbefore

/-- The corresponding old right neighbour starts after the designated maximal
complement. The endpoint-aligned retained suffix first proves strict order of
ends, and maximality converts that to strict order of starts. -/
theorem complement_start_lt_right_corresponding_occurrence
    (m n : ℕ) (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (r : ℕ) (hr : 0 < r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ r - 1 → RankCoreHypotheses m n i triangles)
    (A B a V p q d₁ d₂ d₃ e₁ e₂ e₃ b c : FreeGroup (Fin m))
    (hA : A ∈ canonicalWords n (r - 1))
    (ha : a ^ n ∈ relators n r) (hb : b ^ n ∈ relators n r) (hc : c ^ n ∈ relators n r)
    (hD : IsCanonicalTriangle n (r - 1) d₁ d₂ d₃)
    (hE : IsCanonicalTriangle n (r - 1) e₁ e₂ e₃)
    (u v' L z R M v₁ v₂ T : List (Fin m × Bool)) (K J : ℕ)
    (hwordA : A.toWord = p.toWord ++ d₁.toWord ++ u ++ e₂.toWord ++ q.toWord)
    (hwordB : B.toWord = p.toWord ++ d₃.toWord ++ v' ++ e₃.toWord ++ q.toWord)
    (hmaxU : IsMaximalRankOccurrence n r A (p.toWord ++ d₁.toWord) u (e₂.toWord ++ q.toWord))
    (hmaxZ : IsMaximalRankOccurrence n r A L z R)
    (hu : u <+: (List.replicate n a.toWord).flatten)
    (hz : z <+: (List.replicate K b.toWord).flatten)
    (hV : V = (a ^ n)⁻¹ * FreeGroup.mk u)
    (hVword : V.toWord = d₂.toWord ++ v' ++ e₁.toWord)
    (huLong : 16 * a.toWord.length ≤ u.length)
    (hvLong : 16 * a.toWord.length ≤ v'.length)
    (hzLong : 47 * b.toWord.length ≤ z.length)
    (hcentral : IsMaximalRankOccurrence n r B M (v₁ ++ v' ++ v₂) T)
    (hcentralPeriod : v₁ ++ v' ++ v₂ <+: (List.replicate J c.toWord).flatten)
    (hclen : c.toWord.length = a.toWord.length)
    (horder : (p.toWord ++ d₁.toWord).length < L.length)
    (hcap : e₃.toWord ++ q.toWord = v₂ ++ T)
    (hshort : v₂.length < 15 * a.toWord.length)
    (Y : List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool))
    (hY : IsMaximalRankOccurrence n r B Y.1 Y.2.1 Y.2.2)
    (hYsuffix : Y.2.2 = R) : M.length < Y.1.length := by
  obtain ⟨L', z', b', N, x, hnew, hb', hb'len, hperiod, _, hx, hxlong, hxouter, _, _, _, _⟩ :=
    exists_right_corresponding_occurrence_of_type_two m n hm hn hbound r hr hprev
      A B a V p q d₁ d₂ d₃ e₁ e₂ e₃ b hA ha hb hD hE u v' L z R K
      hwordA hwordB hmaxU hmaxZ hu hz hV hVword huLong hvLong hzLong horder
  have hcaplen := congrArg List.length hcap
  simp only [List.length_append] at hcaplen
  have hend := hcentral.ends_after_of_long_suffix_after_short_cap
    m n hm hn hbound r hr hprev B M (v₁ ++ v' ++ v₂) T L' z' R x hnew
      c b' hc hb' J N v₂.length hcentralPeriod hperiod hx
      (by simpa only [hb'len] using hxlong)
      (by rw [hclen]; omega) (by simp only [List.length_append]; omega) (by omega)
  have hbefore := hcentral.start_lt_of_end_lt B M (v₁ ++ v' ++ v₂) T L' z' R hnew hend
  have hsame : (L', z', R) = Y :=
    maximalRankOccurrence_suffixLength_injOn n r B hnew hY (by
      change R.length = Y.2.2.length
      rw [hYsuffix])
  have hstart := congrArg (fun t : List (Fin m × Bool) × List (Fin m × Bool) × List
      (Fin m × Bool) =>
    t.1.length) hsame
  change L'.length = Y.1.length at hstart
  rwa [hstart] at hbefore

end BurnsideX.Proof
