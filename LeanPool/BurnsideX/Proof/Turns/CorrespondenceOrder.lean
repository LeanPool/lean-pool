/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Turns.TraceTransport
public import LeanPool.BurnsideX.Proof.Turns.Inversion

/-! # Ordering corresponding neighbours relative to a prolonged complement -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- A sixteen-period prefix trace lying before the end of a shorter-than-
sixteen-period cap must start before the central maximal occurrence. If it
started inside that occurrence, the shared trace would identify period
lengths, contradicting the cap bound. -/
theorem IsMaximalRankOccurrence.starts_before_of_long_prefix_before_short_cap (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (r : ℕ) (hr : 0 < r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ r - 1 → RankCoreHypotheses m n i triangles)
    (A : FreeGroup (Fin m)) (L w R M z T x : List (Fin m × Bool))
    (hcenter : IsMaximalRankOccurrence n r A L w R)
    (hneighbour : IsMaximalRankOccurrence n r A M z T)
    (a b : FreeGroup (Fin m)) (ha : a ^ n ∈ relators n r) (hb : b ^ n ∈ relators n r)
    (K J cap : ℕ) (hw : w <+: (List.replicate K a.toWord).flatten)
    (hz : z <+: (List.replicate J b.toWord).flatten) (hx : x <+: z)
    (hxlong : 16 * b.toWord.length ≤ x.length)
    (hcap : cap < 16 * a.toWord.length) (hcaplen : cap ≤ w.length)
    (hbefore : M.length + x.length ≤ L.length + cap) : M.length < L.length := by
  by_contra hnot
  have hword := ((isMaximalRankOccurrence_iff n r A M z T).mp hneighbour).2.1
  have hcenterword := ((isMaximalRankOccurrence_iff n r A L w R).mp hcenter).2.1
  have hxperiod := hx.trans hz
  obtain ⟨y, hy⟩ := hx
  have htraceword : A.toWord = M ++ x ++ (y ++ T) := by
    simpa only [← hy, List.append_assoc] using hword
  have hxcenter : x <:+: w := isInfix_of_literal_interval_containment A.toWord M x (y ++ T)
    L w R htraceword hcenterword (by omega) (by omega)
  have hlen := rank_period_length_eq_of_long_overlap m n hm hn hbound r hr hprev
    b a hb ha x J K hxperiod
      (hxcenter.trans hw.isInfix) hxlong
  rw [hlen] at hcap
  omega

/-- The right-end version, obtained by reversing both positioned occurrences
and their correctly aligned periods. -/
theorem IsMaximalRankOccurrence.ends_after_of_long_suffix_after_short_cap (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (r : ℕ) (hr : 0 < r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ r - 1 → RankCoreHypotheses m n i triangles)
    (A : FreeGroup (Fin m)) (L w R M z T x : List (Fin m × Bool))
    (hcenter : IsMaximalRankOccurrence n r A L w R)
    (hneighbour : IsMaximalRankOccurrence n r A M z T)
    (a b : FreeGroup (Fin m)) (ha : a ^ n ∈ relators n r) (hb : b ^ n ∈ relators n r)
    (K J cap : ℕ) (hw : w <+: (List.replicate K a.toWord).flatten)
    (hz : z <+: (List.replicate J b.toWord).flatten) (hx : x <:+ z)
    (hxlong : 16 * b.toWord.length ≤ x.length)
    (hcap : cap < 16 * a.toWord.length) (hcaplen : cap ≤ w.length)
    (hafter : T.length + x.length ≤ R.length + cap) :
    L.length + w.length < M.length + z.length := by
  obtain ⟨a', K', ha', ha'len, hw'⟩ := exists_inverse_rank_fractional_prefix m n hm hn hbound r hr
      hprev a ha w K hw
  obtain ⟨b', J', hb', hb'len, hz'⟩ := exists_inverse_rank_fractional_prefix m n hm hn hbound r hr
      hprev b hb z J hz
  have hinverse := hcenter.inv m n hm hn hbound r hprev
  have horder := hinverse.starts_before_of_long_prefix_before_short_cap
    m n hm hn hbound r hr hprev A⁻¹ (FreeGroup.invRev R) (FreeGroup.invRev w) (FreeGroup.invRev L)
      (FreeGroup.invRev T) (FreeGroup.invRev z) (FreeGroup.invRev M) (FreeGroup.invRev x)
      (hneighbour.inv m n hm hn hbound r hprev) a' b' ha' hb' K' J' cap hw' hz' (invRev_isSuffix hx)
      (by simpa only [hb'len, FreeGroup.invRev_length] using hxlong)
      (by simpa only [ha'len] using hcap) (by simpa only [FreeGroup.invRev_length] using hcaplen)
      (by simpa only [FreeGroup.invRev_length] using hafter)
  have htotal₁ := congrArg List.length (((isMaximalRankOccurrence_iff n r A L w R).mp hcenter).2.1)
  have htotal₂ := congrArg List.length (((isMaximalRankOccurrence_iff n r A M z T).mp
      hneighbour).2.1)
  simp only [List.length_append, FreeGroup.invRev_length] at horder htotal₁ htotal₂
  omega

end BurnsideX.Proof
