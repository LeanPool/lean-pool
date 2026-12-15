/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideART for Lean Pool.

module

public import LeanPool.BurnsideX.ART.Word.Powers

/-!
# Word: Bounds

Part of the phase-one ART formalization. See `Infinitude.md` for obligations
and source correspondence.
-/

@[expose] public section

namespace ART

/-- Bounds on factors shared with a fixed ambient word add across a seam. -/
theorem infix_length_lt_append {α : Type*} (X Y V : List α) (p q : ℕ)
    (hX : ∀ u, u <:+: X → u <:+: V → u.length < p)
    (hY : ∀ u, u <:+: Y → u <:+: V → u.length < q)
    (u : List α) (hword : u <:+: X ++ Y) (hV : u <:+: V) :
    u.length < p + q := by
  rcases List.infix_append_iff.mp hword with hx | hy | hcross
  · exact (hX u hx hV).trans_le (Nat.le_add_right p q)
  · exact (hY u hy hV).trans_le (Nat.le_add_left q p)
  · obtain ⟨u₁, u₂, hsplit, h₁, h₂⟩ := hcross
    have hu₁ : u₁ <:+: V := by
      rw [hsplit] at hV
      exact List.infix_append_left.trans hV
    have hu₂ : u₂ <:+: V := by
      rw [hsplit] at hV
      exact List.infix_append_right.trans hV
    have hlen₁ := hX u₁ h₁.isInfix hu₁
    have hlen₂ := hY u₂ h₂.isInfix hu₂
    rw [hsplit, List.length_append]
    omega

/-- If three pieces exclude p, q, and s copies of a period, any factor of their
concatenation with that period is shorter than (p+q+s+3) periods. The one-period
allowance in each piece accounts for an arbitrary starting phase. -/
theorem periodic_factor_length_lt_three_parts {α : Type*} (a X Y Z : List α)
    (p q s k : ℕ)
    (hX : ¬(List.replicate p a).flatten <:+: X)
    (hY : ¬(List.replicate q a).flatten <:+: Y)
    (hZ : ¬(List.replicate s a).flatten <:+: Z)
    (u : List α) (hword : u <:+: X ++ Y ++ Z)
    (hu : u <:+: (List.replicate k a).flatten) :
    u.length < ((p + 1) + (q + 1) + (s + 1)) * a.length := by
  have hbound (W : List α) (t : ℕ) (hW : ¬(List.replicate t a).flatten <:+: W)
      (v : List α) (hvW : v <:+: W) (hvp : v <:+: (List.replicate k a).flatten) :
      v.length < (t + 1) * a.length := by
    by_contra hlen
    exact hW ((replicate_infix_of_long_factor a t k v hvp (le_of_not_gt hlen)).trans hvW)
  have hXY (v : List α) (hv : v <:+: X ++ Y)
      (hvp : v <:+: (List.replicate k a).flatten) :
      v.length < (p + 1) * a.length + (q + 1) * a.length :=
    infix_length_lt_append X Y _ _ _ (hbound X p hX) (hbound Y q hY) v hv hvp
  have htotal := infix_length_lt_append (X ++ Y) Z _ _ _ hXY (hbound Z s hZ) u hword hu
  simpa only [Nat.add_mul] using htotal

/-- If two fixed-context periodic descriptions agree with arbitrarily many
b-periods, every finite b-power occurs inside a v-power. Bounding the two fixed
ends leaves a long shared periodic factor in the middle. -/
theorem exists_power_infix_of_unbounded_periodic_words {α : Type*}
    (b v L R E F : List α) (hb : b ≠ [])
    (hshape : ∀ B : ℕ, ∃ K N : ℕ, B ≤ K ∧
      L ++ (List.replicate K b).flatten ++ R = E ++ (List.replicate N v).flatten ++ F)
    (q : ℕ) : ∃ N : ℕ, (List.replicate q b).flatten <:+: (List.replicate N v).flatten := by
  classical
  by_contra hnot
  have hno : ∀ N : ℕ, ¬(List.replicate q b).flatten <:+: (List.replicate N v).flatten := by
    simpa only [not_exists] using hnot
  let B := (E.length + 1) + (q + 1) * b.length + (F.length + 1)
  obtain ⟨K, N, hK, heq⟩ := hshape B
  let Z := (List.replicate K b).flatten
  have hE (u : List α) (hu : u <:+: E) (_hz : u <:+: Z) : u.length < E.length + 1 :=
    Nat.lt_succ_of_le hu.length_le
  have hF (u : List α) (hu : u <:+: F) (_hz : u <:+: Z) : u.length < F.length + 1 :=
    Nat.lt_succ_of_le hu.length_le
  have hV (u : List α) (hu : u <:+: (List.replicate N v).flatten) (hz : u <:+: Z) :
      u.length < (q + 1) * b.length := by
    by_contra hlen
    exact hno N ((replicate_infix_of_long_factor b q K u hz (le_of_not_gt hlen)).trans hu)
  have hEV (u : List α) (hu : u <:+: E ++ (List.replicate N v).flatten) (hz : u <:+: Z) :
      u.length < (E.length + 1) + (q + 1) * b.length :=
    infix_length_lt_append E (List.replicate N v).flatten Z _ _ hE hV u hu hz
  have hZword : Z <:+: E ++ (List.replicate N v).flatten ++ F := ⟨L, R, heq⟩
  have htotal := infix_length_lt_append (E ++ (List.replicate N v).flatten) F Z _ _
    hEV hF Z hZword (List.infix_refl _)
  have hlen : Z.length = K * b.length := by
    simp only [Z, List.length_flatten, List.map_replicate, List.sum_replicate,
      nsmul_eq_mul, Nat.cast_id]
  have hpos : 1 ≤ b.length := List.length_pos_iff.mpr hb
  have hmul : K ≤ K * b.length := by simpa only [Nat.mul_one] using Nat.mul_le_mul_left K hpos
  change Z.length < B at htotal
  omega

end ART
