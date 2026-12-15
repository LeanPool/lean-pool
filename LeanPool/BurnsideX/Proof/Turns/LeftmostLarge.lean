/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Turns.LargeOccurrence
public import LeanPool.BurnsideX.Proof.Turns.TraceTransport
public import LeanPool.BurnsideX.Proof.Turns.EndpointExtensions

/-! # Selecting the first large occurrence leaves a bounded left context -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- Select the least starting position of a large maximal occurrence.
Its whole left context is bounded at the same threshold, since any long
fractional trace there extends to an earlier large maximal occurrence. -/
theorem HasLargeRankPower.exists_leftmost_maximal_occurrence (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (r : ℕ) (hr : 0 < r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ r - 1 → RankCoreHypotheses m n i triangles)
    (θ : ℚ) (hθ : 16 ≤ θ) (A : FreeGroup (Fin m)) (hlarge : HasLargeRankPower n r θ A) :
    ∃ L u R : List (Fin m × Bool), ∃ a : FreeGroup (Fin m), ∃ K : ℕ,
      IsMaximalRankOccurrence n r A L u R ∧ a ^ n ∈ relators n r ∧
      u <+: (List.replicate K a.toWord).flatten ∧ θ * a.toWord.length < (u.length : ℚ) ∧
      ¬HasLargeRankPower n r θ (FreeGroup.mk L) := by
  classical
  let P : ℕ → Prop := fun i => ∃ L u R : List (Fin m × Bool),
    ∃ a : FreeGroup (Fin m), ∃ K : ℕ, L.length = i ∧ IsMaximalRankOccurrence n r A L u R ∧
      a ^ n ∈ relators n r ∧ u <+: (List.replicate K a.toWord).flatten ∧
      θ * a.toWord.length < (u.length : ℚ)
  have hex : ∃ i, P i := by
    obtain ⟨L, u, R, a, K, hmax, ha, hu, hmeasure⟩ := hlarge.exists_maximal_occurrence
      m n hm hn hbound r hr hprev θ hθ A
    exact ⟨L.length, L, u, R, a, K, rfl, hmax, ha, hu, hmeasure⟩
  obtain ⟨L, u, R, a, K, hL, hmax, ha, hu, hmeasure⟩ := Nat.find_spec hex
  refine ⟨L, u, R, a, K, hmax, ha, hu, hmeasure, ?_⟩
  intro hbad
  obtain ⟨N, x, U, c, J, hxMax, hc, hx, hlargeX⟩ := hbad.exists_maximal_occurrence
    m n hm hn hbound r hr hprev θ hθ (FreeGroup.mk L)
  have hLword : (FreeGroup.mk L).toWord = L := by
    rw [FreeGroup.toWord_mk, hmax.reduced_parts.1.reduce_eq]
  have hxword : L = N ++ x ++ U := by
    simpa only [hLword] using ((isMaximalRankOccurrence_iff n r (FreeGroup.mk L) N x U).mp
        hxMax).2.1
  have htrace : A.toWord = N ++ x ++ (U ++ u ++ R) := by
    simpa only [hxword, List.append_assoc] using ((isMaximalRankOccurrence_iff n r A L u R).mp
        hmax).2.1
  have hxlong : 16 * c.toWord.length ≤ x.length := by
    have hq := (mul_le_mul_of_nonneg_right hθ (Nat.cast_nonneg c.toWord.length)).trans hlargeX.le
    exact_mod_cast hq
  obtain ⟨M, v, T, d, I, hnewMax, hd, hv, hdlen, hstart, _, hxv⟩ :=
    exists_maximalRankOccurrence_containing_same_period_length m n hm hn hbound r hr hprev
      A N x (U ++ u ++ R) htrace c hc J hx hxlong
  have hnewLarge : θ * d.toWord.length < (v.length : ℚ) := by
    rw [hdlen]
    exact hlargeX.trans_le (Nat.cast_le.mpr hxv.length_le)
  have hmin := Nat.find_min' hex (show P M.length from ⟨M, v, T, d, I, rfl, hnewMax, hd, hv,
      hnewLarge⟩)
  have hcpos : 0 < c.toWord.length := List.length_pos_iff.mpr (fun h =>
    (root_properties_of_pow_mem_relators n r (by omega) hr c hc).1.ne_one
        (FreeGroup.toWord_eq_nil_iff.mp h))
  have hlen := congrArg List.length hxword
  simp only [List.length_append] at hlen
  omega

end BurnsideX.Proof
