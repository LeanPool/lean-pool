/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideART for Lean Pool.

module

public import LeanPool.BurnsideX.ART.Word.Powers
public import LeanPool.BurnsideX.ART.Word.PowerRemainder

/-! # A short final piece cannot hide a whole extra period -/

@[expose] public section

namespace ART

/-- If the right piece has length at most one period, an occurrence of
p+1 full copies leaves p full initial copies in the left piece. -/
theorem not_replicate_infix_append_of_short_right {α : Type*}
    (a D X : List α) (p : ℕ) (hp : 0 < p) (ha : a ≠ [])
    (hD : ¬(List.replicate p a).flatten <:+: D) (hX : X.length ≤ a.length) :
    ¬(List.replicate (p + 1) a).flatten <:+: D ++ X := by
  have hapos : 0 < a.length := List.length_pos_iff.mpr ha
  have hpre : (List.replicate p a).flatten <+:
      (List.replicate (p + 1) a).flatten := flatten_replicate_prefix a (by omega)
  intro hsub
  rcases List.infix_append_iff.mp hsub with hleft | hright | hcross
  · exact hD (hpre.isInfix.trans hleft)
  · have hlen := hright.length_le
    rw [PowerRemainder.length_flatten_replicate] at hlen
    have htwo := Nat.mul_le_mul_right a.length (show 2 ≤ p + 1 by omega)
    omega
  · obtain ⟨u, v, hword, huD, hvX⟩ := hcross
    have hlen := congrArg List.length hword
    simp only [List.length_append, PowerRemainder.length_flatten_replicate,
      Nat.add_mul, Nat.one_mul] at hlen
    have hvlen := hvX.length_le
    have hwhole : u <+: (List.replicate (p + 1) a).flatten := ⟨v, hword.symm⟩
    have hle : (List.replicate p a).flatten.length ≤ u.length := by
      rw [PowerRemainder.length_flatten_replicate]
      omega
    exact hD ((List.prefix_of_prefix_length_le hpre hwhole hle).isInfix.trans huD.isInfix)

end ART
