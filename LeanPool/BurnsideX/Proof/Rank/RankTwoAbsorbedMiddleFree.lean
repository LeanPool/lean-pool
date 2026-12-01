/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Rank.PeriodicRunWindows
public import LeanPool.BurnsideX.Proof.Semicanonical.RankTwoMiddleShape

/-! Two actual rank-one correction pieces have at most four constant runs.
A primitive rank-two period is nonconstant, so its fifteenth power cannot
lie in their concatenation. The actual run witnesses are required. -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

theorem rank_two_power_fifteen_not_in_two_two_run_pieces
    {m n : ℕ} (hn : 0 < n) (D E : List (Fin m × Bool))
    (hD : ∃ c d : Fin m × Bool, ∃ K L : ℕ,
      D = List.replicate K c ++ List.replicate L d)
    (hE : ∃ c d : Fin m × Bool, ∃ K L : ℕ,
      E = List.replicate K c ++ List.replicate L d)
    (b : FreeGroup (Fin m)) (hb : b ^ n ∈ relators n 2) :
    ¬(List.replicate 15 b.toWord).flatten <:+: D ++ E := by
  intro hPower
  have hPrimitive := (root_properties_of_pow_mem_relators n 2 hn (by omega) b hb).1
  have hAbsent := relator_not_mem_earlier_of_definition n 2 hn (by omega) (b ^ n) hb
  change b ^ n ∉ (⋃ i ≤ 1, relators n i) at hAbsent
  have hNonconstant := primitive_word_not_constant_of_pow_absent n 1 le_rfl b hPrimitive hAbsent
  have hPositive : 0 < b.toWord.length := List.length_pos_iff.mpr (fun h =>
    hPrimitive.ne_one (FreeGroup.toWord_eq_nil_iff.mp h))
  have hCount := power_exponent_lt_twice_block_count b.toWord 15 [D, E] hPositive
    (by simp) (by
      intro F hF x hx hxF
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
      rcases hF with rfl | rfl
      · obtain ⟨c, d, K, L, hWord⟩ := hD
        exact two_constant_runs_overlap_lt_two_periods b.toWord x 15 K L c d
          hNonconstant hx (by simpa only [hWord] using hxF)
      · obtain ⟨c, d, K, L, hWord⟩ := hE
        exact two_constant_runs_overlap_lt_two_periods b.toWord x 15 K L c d
          hNonconstant hx (by simpa only [hWord] using hxF))
    (by simpa only [List.flatten_cons, List.flatten_nil, List.append_nil] using hPower)
  norm_num at hCount

end BurnsideX.Proof
