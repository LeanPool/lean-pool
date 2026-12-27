/-
Copyright (c) 2026 Bernardo Quintero. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bernardo Quintero
-/

module

public import LeanPool.LeeApex.Grid

/-! The three intersections of blocks in distinct parts force a single block. -/

@[expose] public section

namespace Apex.Grid
open Finset

variable {k m r : ℕ} {p q s : Param k m} {i j l : Fin 4}

private def val (u : Vec k m) (x : Fin k) : ℤ := (u x).val

private theorem norm_eq {u : Vec k m} (hu : sq u = r) : ∑ x, val u x ^ 2 = (r : ℤ) := by
  rw [← hu, sq, Nat.cast_sum]
  simp only [Nat.cast_pow, val]

private theorem equal_slopes {u v w : Vec k m} {a b : ℤ}
    (hu : sq u = r) (hv : sq v = r) (hw : sq w = r) (ha : a ≠ 0) (hb : b ≠ 0)
    (h : ∀ x, a * val u x + b * val v x = (a + b) * val w x) : u = v := by
  have hid : a * b * (∑ x, (val u x - val v x) ^ 2) =
      (a + b) * (a * (∑ x, val u x ^ 2) + b * (∑ x, val v x ^ 2)) -
      (a + b) ^ 2 * (∑ x, val w x ^ 2) := by
    rw [mul_sum, mul_sum, mul_sum, ← sum_add_distrib, mul_sum, mul_sum,
      ← sum_sub_distrib]
    refine sum_congr rfl fun x _ => ?_
    rw [← mul_pow, ← h x]
    ring
  rw [norm_eq hu, norm_eq hv, norm_eq hw] at hid
  have hz : ∑ x, (val u x - val v x) ^ 2 = 0 := by
    apply mul_left_cancel₀ (mul_ne_zero ha hb)
    rw [hid]
    ring
  have hp := (sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp hz
  funext x
  exact Fin.ext (Int.natCast_inj.mp (sub_eq_zero.mp (sq_eq_zero_iff.mp (hp x (mem_univ _)))))

private theorem coord_eq_int (he : point p i = point q i) (x : Fin k) :
    val p.1 x + (i.val : ℤ) * val p.2 x = val q.1 x + (i.val : ℤ) * val q.2 x := by
  unfold val
  exact_mod_cast eq_coord he x

private theorem meet (hp : p ∈ params k m r) (hq : q ∈ params k m r)
    (hs : s ∈ params k m r) (hij : i ≠ j) (hjl : j ≠ l)
    (hi : point p i = point q i) (hj : point p j = point s j)
    (hl : point q l = point s l) : p = s := by
  have hd : p.2 = s.2 := by
    refine equal_slopes (a := (j.val : ℤ) - i.val) (b := (l.val : ℤ) - j.val)
      (mem_params.mp hp) (mem_params.mp hs) (mem_params.mp hq) ?_ ?_ ?_
    · exact sub_ne_zero.mpr (fun he => hij.symm (Fin.ext (Int.natCast_inj.mp he)))
    · exact sub_ne_zero.mpr (fun he => hjl.symm (Fin.ext (Int.natCast_inj.mp he)))
    intro x
    linarith only [coord_eq_int hi x, coord_eq_int hj x, coord_eq_int hl x]
  refine Prod.ext ?_ hd
  funext x
  have h := eq_coord hj x
  rw [hd] at h
  exact Fin.ext (Nat.add_right_cancel h)

theorem rigid (hp : p ∈ params k m r) (hq : q ∈ params k m r) (hs : s ∈ params k m r)
    (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l)
    (hi : point p i = point q i) (hj : point p j = point s j)
    (hl : point q l = point s l) : p = q ∧ p = s :=
  ⟨meet hp hs hq hij.symm hil hj hi hl.symm, meet hp hq hs hij hjl hi hj hl⟩

end Apex.Grid
