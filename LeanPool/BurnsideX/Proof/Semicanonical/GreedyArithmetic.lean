/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Parameters

/-!
# Uniform cost drop in the two greedy-turn cases

The paper's estimates give a drop greater than 22 for τ = 15. Retaining this
margin, rather than only strict rational decrease, justifies the termination
measure in `Semicanonical.Termination`.
-/

@[expose] public section

namespace BurnsideX.Proof

/-- The strict 280 surcharge inequality already gives unit descent at the
paper's threshold; no arbitrary rational epsilon has to be selected. -/
theorem greedy_free_middle_drop (n : ℕ) (hbound : 491 ≤ n)
    (u dA dB : ℚ) (hu : (n : ℚ) / 2 + 9 * 15 < u)
    (hcost : dB + u < dA + 280) : dB + 1 ≤ dA := by
  have hhalf : (146 : ℚ) ≤ (n : ℚ) / 2 := by
    apply (le_div_iff₀ zero_lt_two).mpr
    have h : ((146 * 2 : ℕ) : ℚ) ≤ (n : ℚ) :=
      Nat.cast_le.mpr ((Nat.le_add_right 292 199).trans hbound)
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using h
  have hmin : (281 : ℚ) ≤ (n : ℚ) / 2 + 9 * 15 := by
    have hSum : (281 : ℚ) = 146 + 9 * 15 := by
      simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using
        congrArg (fun k : ℕ => (k : ℚ)) (show 281 = 146 + 9 * 15 from rfl)
    exact hSum.le.trans (add_le_add hhalf le_rfl)
  have hsum : dB + 281 < dA + 280 :=
    (add_lt_add_of_le_of_lt (le_refl dB) (hmin.trans_lt hu)).trans hcost
  have hUnit : (1 : ℚ) + 280 = 281 := (Nat.cast_add (R := ℚ) 1 280).symm
  rw [← hUnit, ← add_assoc] at hsum
  exact (lt_of_add_lt_add_right hsum).le

/-- A central-weight loss greater than 240 pays for a surcharge below 218. -/
theorem greedy_retained_cost_drop (u v dA dB : ℚ) (hgap : (240 : ℚ) < u - v)
    (hcost : dB + u < dA + (v + 218)) : dB + 1 ≤ dA := by
  have hcentral : v + 240 < u := by
    simpa only [add_comm] using (lt_sub_iff_add_lt).mp hgap
  have hsum : dB + (v + 240) < dA + (v + 218) :=
    (add_lt_add_of_le_of_lt (le_refl dB) hcentral).trans hcost
  have hsub := sub_lt_sub_right hsum (v + 218)
  have hleft : dB + (v + 240) - (v + 218) = dB + 22 := by ring
  have hright : dA + (v + 218) - (v + 218) = dA := by ring
  rw [hleft, hright] at hsub
  exact (add_le_add (le_refl dB) (by norm_num : (1 : ℚ) ≤ 22)).trans hsub.le

/-- The full surviving central contribution is affordable: its complement
budget and the greedy threshold leave a gap greater than 240, while the
noncentral surcharge is strictly below 218. -/
theorem greedy_retained_middle_drop (n u v dA dB : ℚ)
    (hu : n / 2 + 9 * 15 < u) (huv : u + v < n + 30)
    (hcost : dB + u < dA + (v + 218)) : dB + 1 ≤ dA := by
  have hdouble : n + 270 < u + u := by
    convert add_lt_add hu hu using 1; ring
  have hgap : (240 : ℚ) < u - v := by
    have h := sub_lt_sub hdouble huv
    convert h using 1 <;> ring
  exact greedy_retained_cost_drop u v dA dB hgap hcost

end BurnsideX.Proof
