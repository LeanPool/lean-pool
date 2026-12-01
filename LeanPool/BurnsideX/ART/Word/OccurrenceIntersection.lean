/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideART for Lean Pool.

module

public import LeanPool.BurnsideX.ART.Word.OccurrenceContainment

/-! # The positioned intersection with a middle word -/

@[expose] public section

namespace ART

/-- Taking a prefix, a following slice, and the remaining suffix recovers
the original list. Endpoints beyond the word are handled by the existing
take/drop conventions. -/
theorem take_slice_drop_eq {α : Type*} (w : List α) (lo hi : ℕ) (hlo : lo ≤ hi) :
    w.take lo ++ (w.drop lo).take (hi - lo) ++ w.drop hi = w := by
  have hdrop : (w.drop lo).drop (hi - lo) = w.drop hi := by
    rw [List.drop_drop]
    congr 1
    omega
  calc
    _ = w.take lo ++ ((w.drop lo).take (hi - lo) ++ (w.drop lo).drop (hi - lo)) := by
      rw [hdrop, List.append_assoc]
    _ = w.take lo ++ w.drop lo := by rw [List.take_append_drop]
    _ = w := List.take_append_drop lo w

/-- When an occurrence meets the closed interval of Q in w=PQR, split it
at the actual intersection endpoints. The middle piece lies in Q, and the
two endpoint equations retain its position in the ambient word. -/
theorem exists_positioned_middle_intersection {α : Type*}
    (w L u R P Q S : List α)
    (hword : w = L ++ u ++ R) (hcontext : w = P ++ Q ++ S)
    (hleft : P.length ≤ L.length + u.length)
    (hright : L.length ≤ P.length + Q.length) :
    ∃ x y z : List α, u = x ++ y ++ z ∧ y <:+: Q ∧
      L.length + x.length = max L.length P.length ∧
      L.length + x.length + y.length = min (L.length + u.length) (P.length + Q.length) := by
  let lo := max L.length P.length
  let hi := min (L.length + u.length) (P.length + Q.length)
  let y := (w.drop lo).take (hi - lo)
  have hlohi : lo ≤ hi := by dsimp only [lo, hi]; omega
  have hlen := congrArg List.length hword
  simp only [List.length_append] at hlen
  have hhiw : hi ≤ w.length := by dsimp only [hi]; omega
  have hlow : lo ≤ w.length := hlohi.trans hhiw
  have hprefixlen : (w.take lo).length = lo := by
    simp only [List.length_take, min_eq_left hlow]
  have hylen : y.length = hi - lo := by
    simp only [y, List.length_take, List.length_drop, min_eq_left (show hi - lo ≤ w.length -
        lo by omega)]
  have hslice : w = w.take lo ++ y ++ w.drop hi := (take_slice_drop_eq w lo hi hlohi).symm
  obtain ⟨x, z, hx, _, hu⟩ := exists_pieces_of_literal_interval_containment
    w (w.take lo) y (w.drop hi) L u R hslice hword
      (by rw [hprefixlen]; dsimp only [lo]; omega)
      (by rw [hprefixlen, hylen]; dsimp only [hi] at *; omega)
  have hyQ : y <:+: Q := isInfix_of_literal_interval_containment
    w (w.take lo) y (w.drop hi) P Q S hslice hcontext
      (by rw [hprefixlen]; dsimp only [lo]; omega)
      (by rw [hprefixlen, hylen]; dsimp only [hi] at *; omega)
  have hxlen := congrArg List.length hx
  simp only [List.length_append, hprefixlen] at hxlen
  refine ⟨x, y, z, hu, hyQ, hxlen.symm, ?_⟩
  rw [hxlen.symm, hylen]
  omega

/-- The positioned intersection also gives literal outside fragments in the
two outside contexts. An occurrence starting or ending inside the middle has
an empty fragment on that side. -/
theorem exists_positioned_three_intersection {α : Type*}
    (w L u R P Q S : List α)
    (hword : w = L ++ u ++ R) (hcontext : w = P ++ Q ++ S)
    (hleft : P.length ≤ L.length + u.length)
    (hright : L.length ≤ P.length + Q.length) :
    ∃ x y z : List α, u = x ++ y ++ z ∧ x <:+: P ∧ y <:+: Q ∧ z <:+: S ∧
      L.length + x.length = max L.length P.length ∧
      L.length + x.length + y.length = min (L.length + u.length) (P.length + Q.length) := by
  obtain ⟨x, y, z, hu, hy, hxpos, hypos⟩ := exists_positioned_middle_intersection
    w L u R P Q S hword hcontext hleft hright
  have hulen := congrArg List.length hu
  have hwlen := congrArg List.length hword
  have hclen := congrArg List.length hcontext
  simp only [List.length_append] at hulen hwlen hclen
  have hx : x <:+: P := by
    by_cases hstart : L.length ≤ P.length
    · apply isInfix_of_literal_interval_containment w L x (y ++ z ++ R) [] P (Q ++ S)
        (by simpa only [hu, List.nil_append, List.append_assoc] using hword)
        (by simpa only [List.nil_append, List.append_assoc] using hcontext)
        (by simp only [List.length_nil]; omega)
      simp only [List.length_nil, Nat.zero_add]
      omega
    · have hzero : x = [] := List.length_eq_zero_iff.mp (by omega)
      rw [hzero]
      exact List.nil_infix
  have hz : z <:+: S := by
    by_cases hend : P.length + Q.length ≤ L.length + u.length
    · apply isInfix_of_literal_interval_containment w (L ++ x ++ y) z R (P ++ Q) S []
        (by simpa only [hu, List.append_assoc] using hword)
        (by simpa only [List.append_nil] using hcontext)
        (by simp only [List.length_append]; omega)
      simp only [List.length_append]
      omega
    · have hzero : z = [] := List.length_eq_zero_iff.mp (by omega)
      rw [hzero]
      exact List.nil_infix
  exact ⟨x, y, z, hu, hx, hy, hz, hxpos, hypos⟩

end ART
