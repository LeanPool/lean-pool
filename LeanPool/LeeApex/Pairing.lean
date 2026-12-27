/-
Copyright (c) 2026 Bernardo Quintero. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bernardo Quintero
-/

module

public import LeanPool.LeeApex.Fees
public import LeanPool.LeeApex.Swap
public import LeanPool.LeeApex.Means

/-! Pair each ordered edge with its reversal in the first and fifth positions.
The two ratios of four - degrees cancel. -/

@[expose] public section

noncomputable section
namespace Apex

variable {n : ℕ}

private theorem price_nonneg (G : Host n) (j : ℕ) {X : ℝ} (hx : 0 < X) (a x y z w : Fin n) :
    0 ≤ price G j X a x y z w := by
  exact add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg
    (mul_nonneg (by positivity) (div_nonneg (score_nonneg ..) (L_nonneg ..)))
    (fee_nonneg G hx.le ..)) (fee_nonneg G hx.le ..)) (fee_nonneg G hx.le ..))
    (toll_nonneg ..)) (toll_nonneg ..)) (toll_nonneg ..)

private theorem swapped {G : Host n} {a x y z w : Fin n} (he : E G a x y (z, w)) :
    E G w x y (z, a) := by
  have e : ({w, x, y, z, a} : Finset (Fin n)) = {a, x, y, z, w} := by
    ext; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
  exact (show ({w, x, y, z, a} : Finset (Fin n)) ∈ G by rw [e]; exact he)

private theorem onset {G : Host n} {a x y z w : Fin n} (he : E G a x y (z, w)) :
    0 < L G a x y z := by
  rw [← L_rotate]
  exact L_pos (G := G) (a := w) (x := x) (y := y) (p := (z, a)) (swapped he)

private theorem orientation {G : Host n} {a x y z w : Fin n} {X : ℝ} (j : ℕ) (hx : 0 < X)
    (he : E G a x y (z, w)) (ho : loss G j a x y z w < 1) :
    L G w x y z / L G a x y z ≤ (price G j X a x y z w / 7) ^ 7 := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr a.pos
  have hl := onset he
  rw [← L_rotate G x y z w]
  have hb := normalized j hx he ho
  have hu : 0 ≤ (n : ℝ) ^ 7 / X ^ 2 * unitScore G j a x y z :=
    mul_nonneg (by positivity) (div_nonneg (score_nonneg ..) (L_nonneg ..))
  calc
    _ = ((n : ℝ) ^ 7 / X ^ 2 / L G a x y z) * (L G x y z w * (X ^ 2 / (n : ℝ) ^ 7)) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hb (by positivity)
    _ = _ := by
      exact (show _ = (n : ℝ) ^ 7 / X ^ 2 * unitScore G j a x y z *
        fee G X a x y * fee G X a x z * fee G X a y z *
        toll G j a x y z w * toll G (3 * j) a x z y w * toll G (5 * j) a y z x w from
          by unfold unitScore; ring)
    _ ≤ _ := mean_seven hu (fee_nonneg G hx.le ..) (fee_nonneg G hx.le ..)
      (fee_nonneg G hx.le ..) (toll_nonneg ..) (toll_nonneg ..) (toll_nonneg ..)

theorem paired {G : Host n} {a x y z w : Fin n} {X : ℝ} (j : ℕ) (hx : 0 < X)
    (he : E G a x y (z, w)) :
    14 * (1 - loss G j a x y z w - loss G j w x y z a) ≤
      price G j X a x y z w + price G j X w x y z a := by
  have hp := price_nonneg G j hx a x y z w
  have hq := price_nonneg G j hx w x y z a
  have ll := loss_nonneg G j a x y z w
  have lr := loss_nonneg G j w x y z a
  by_cases ho : loss G j a x y z w < 1
  · by_cases hr : loss G j w x y z a < 1
    · have hl := onset he
      have hw := onset (swapped he)
      have hprod := mul_le_mul (orientation j hx he ho) (orientation j hx (swapped he) hr)
        (div_nonneg hl.le hw.le) (by positivity)
      have hs : L G w x y z / L G a x y z * (L G a x y z / L G w x y z) = 1 := by field_simp
      rw [hs] at hprod
      linarith only [ll, lr, pair_mean hp hq hprod]
    · linarith
  · linarith

theorem paired_sum {G : Host n} {X : ℝ} (j : ℕ) (hx : 0 < X) :
    7 * mass G ≤ bill G (price G j X) + 14 * bill G (loss G j) := by
  let F : Cost n := fun a x y z w => price G j X a x y z w + 14 * loss G j a x y z w
  have hb : bill G (fun _ _ _ _ _ => 14) ≤
      bill G (fun a x y z w => F a x y z w + F w x y z a) := by
    apply bill_le
    intro a x y z w he
    unfold F
    linarith only [paired j hx he]
  rw [bill_const, bill_add G F, bill_swap G F, show bill G F =
      bill G (price G j X) + 14 * bill G (loss G j) by
        unfold F; rw [bill_add, bill_mul]] at hb
  linarith

end Apex
