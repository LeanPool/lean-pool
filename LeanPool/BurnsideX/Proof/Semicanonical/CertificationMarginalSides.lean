/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Semicanonical.CertificationMarginalReserve

/-! # Uniformly short and high orientations of a marginal eligible label -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

section

variable {m n N : ℕ} {lengths : Fin N → ℕ}
  {signedOcc : Finset (Fin N) → Fin N →
    List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
  {cost : Fin N → Bool → Bool → Bool → ℚ}
  (h : RankCertificationMeasureTablesHypotheses m n N lengths signedOcc cost)

include h

/-- If an actual configuration of a side has measure below 78, every
configuration of that orientation is below 140, and every opposite configuration
is above n−169. Anchor at the genuinely sub-78 configuration; a weaker bound
on the side's current length would lose the needed threshold margin. -/
theorem rank_certification_marginal_side_bounds
    (j : Fin N) (l own q : Bool) (hsmall : cost j l own q < 78) :
    (∀ l' q', cost j l' own q' < 140) ∧
      ∀ l' q', (n : ℚ) - 169 < cost j l' (!own) q' := by
  obtain ⟨hShort, hLong⟩ := rank_certification_marginal_side_bounds_of_coupled_reserve
    h h.coupled_reserve j l own q hsmall
  have h139 : (139 : ℚ) ≤ 140 :=
    (Nat.cast_le (α := ℚ)).mpr (Nat.le_succ 139)
  exact ⟨fun l' q' => (hShort l' q').trans_le h139, hLong⟩

/-- Throughout the paper's threshold interval, the marginal orientation
is uniformly low and its opposite uniformly high. This is the quantitative
input for inserting or deleting an eligible terminal label. -/
theorem rank_certification_marginal_side_threshold_bounds
    (j : Fin N) (l own q : Bool) (hsmall : cost j l own q < 78)
    (threshold : ℚ) (hlow : 140 ≤ threshold) (hhigh : threshold ≤ (n : ℚ) - 169) :
    (∀ l' q', cost j l' own q' < threshold) ∧
      ∀ l' q', threshold < cost j l' (!own) q' := by
  exact rank_certification_marginal_side_threshold_bounds_of_coupled_reserve h h.coupled_reserve
    j l own q hsmall threshold ((Nat.cast_le (α := ℚ)).mpr (Nat.le_succ 139) |>.trans hlow) hhigh

end

end BurnsideX.Proof
