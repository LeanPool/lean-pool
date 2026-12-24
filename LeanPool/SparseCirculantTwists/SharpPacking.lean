/-
Copyright (c) 2026 Ting-Chun Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ting-Chun Huang
-/
module

public import LeanPool.SparseCirculantTwists.SharpPrime

/-! Packing gives a multiplicative improvement for each fixed odd prime. -/

@[expose] public section

noncomputable section
namespace Twist.Sharp
variable {p k : ℕ} [Fact p.Prime]

private theorem cos_interval (i j : Fin ((p + 3) / 4)) :
    0 < Real.cos (angle ((i.val : ZMod p) - (j.val : ZMod p))) := by
  have hp := (Fact.out : p.Prime).pos
  have hi : i.val < (p + 3) / 4 := i.isLt
  have hj : j.val < (p + 3) / 4 := j.isLt
  have h : 4 * (((i.val : ZMod p) * 1).val) / p =
      4 * (((j.val : ZMod p) * 1).val) / p := by
    rw [mul_one, mul_one, ZMod.val_natCast_of_lt (by omega),
       ZMod.val_natCast_of_lt (by omega), Nat.div_eq_of_lt (by omega), Nat.div_eq_of_lt (by omega)]
  simpa only [twist, mul_one] using cos_pos_of_box h

/-- T is an oriented generating set. If one representative per pair
is used, the degree is twice its size for odd prime p. -/
theorem packing_prime {T : Finset (Cube p k)} (hc : (cayley T).Connected)
    (hn : ∀ χ : Cube p k →+ ZMod (Fintype.card (Cube p k)), χ ≠ 0 → ¬CharStable T χ) :
    p ^ k * ((p + 3) / 4) ^ T.card ≤ p ^ T.card := by
  let A := Cube p k × (↥T → Fin ((p + 3) / 4))
  let f (z : A) (a : ↥T) : ZMod p := dot z.1 a.val + (z.2 a).val
  have hinj : Function.Injective f := by
    rintro ⟨x, i⟩ ⟨y, j⟩ he
    have e (a : ↥T) : dot x a.val + (i a).val = dot y a.val + (j a).val := congrFun he a
    have ex : x = y := by
      by_contra hxy
      have hk : 0 < k := Nat.pos_of_ne_zero fun h => hxy (by
        subst k
        exact Subsingleton.elim _ _)
      have hm : p ∣ Fintype.card (Cube p k) := by
        rw [card]
        exact dvd_pow_self p hk.ne'
      obtain ⟨d, hd⟩ := hm
      let χ := (inflate hd).comp (dot (x - y))
      have hχ : χ ≠ 0 := by
        intro h
        apply dot_nonzero (sub_ne_zero.mpr hxy)
        apply AddMonoidHom.ext
        intro u
        apply inflate_injective hd
        exact (DFunLike.congr_fun h u).trans (map_zero _).symm
      have hpos (a : Cube p k) (ha : a ∈ T) : 0 < Real.cos (charAngle χ a) := by
        let z : ↥T := ⟨a, ha⟩
        have hz : dot (x - y) a = (j z).val - (i z).val := by
          have h' : dot (x - y) a = dot x a - dot y a := by
            simp [dot, sub_mul, Finset.sum_sub_distrib]
          rw [h', sub_eq_sub_iff_add_eq_add]
          exact (e z).trans (add_comm _ _)
        change 0 < Real.cos (angle (inflate hd (dot (x - y) a)))
        rw [angle_inflate, hz]
        exact cos_interval (j z) (i z)
      apply hn χ hχ
      apply char_stable_of_positive hc
      intro u v huv
      unfold charAngle
      rcases huv.2 with h | h
      · rw [periodic_sub _ Real.cos_add_two_pi, ← map_sub]
        exact hpos _ h
      · rw [← Real.cos_neg, neg_sub, periodic_sub _ Real.cos_add_two_pi, ← map_sub]
        exact hpos _ h
    subst y
    congr 1
    funext a
    have h := congrArg ZMod.val (add_left_cancel (e a))
    have hi := (i a).isLt
    have hj := (j a).isLt
    rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at h
    exact Fin.ext h
  have hle := Fintype.card_le_of_injective f hinj
  simpa only [A, Fintype.card_prod, Fintype.card_fun, Fintype.card_coe,
    Fintype.card_fin, ZMod.card, card] using hle

end Twist.Sharp
