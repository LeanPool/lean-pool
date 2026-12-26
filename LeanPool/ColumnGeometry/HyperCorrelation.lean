/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.ColumnGeometry.SmallDirection

/-!
# Overlaps within a hyperplane

An exterior derivative recovers the restriction to the hyperplane as a quadratic
function. Its weight forces trivial periods and determines every nonzero overlap.
-/

@[expose] public section

namespace LeanPool.ColumnGeometry.Obstruction
open Low Finset

noncomputable section

open scoped Classical in
/-- A cubic Boolean function of weight 28 supported in a hyperplane of order 64
has precisely 12 ordered overlaps for each nonzero translation in that hyperplane. -/
theorem hyper_correlation {G : Type} [AddCommGroup G] [Fintype G]
    (e : ∀ x : G, x + x = 0) (size : Fintype.card G = 128)
    (f : G → Bool) (q : cube f) (w : wt univ f = 28)
    (H : Finset G) (hc : closed H) (hn : H.card = 64)
    (inside : ∀ x, f x = true → x ∈ H)
    (x : G) (hx : x ∈ H) (nz : x ≠ 0) :
    (∑ y : G, bit (f y) * bit (f (y + x))) = 12 := by
  obtain ⟨t, ht⟩ : ∃ t : G, t ∉ H := by
    by_contra! h
    have hu : H = univ := by ext y; simp [h y]
    rw [hu, card_univ, size] at hn
    contradiction
  have outside (y : G) (hy : y ∉ H) : f y = false := by
    cases hv : f y with
    | false => rfl
    | true => exact (hy (inside y hv)).elim
  -- A derivative in an exterior direction restricts to the original function on H.
  let g := D f t
  have restr (y : G) (hy : y ∈ H) : g y = f y := by
    have hyt : y + t ∉ H := by
      intro h
      apply ht
      simpa only [add_comm y t, Low.inv e] using hc.2 _ h _ hy
    simp [g, D, outside _ hyt]
  have wg : wt H g = 28 := by
    rw [← w]
    unfold wt
    calc
      _ = ∑ y ∈ H, bit (f y) := sum_congr rfl fun y hy => by rw [restr y hy]
      _ = _ := sum_subset (subset_univ _) fun y _ hy => by simp [outside _ hy, bit]
  -- The quadratic weight identity leaves room only for the zero period.
  have sm : 2 * wt H g < (H.card : ℤ) := by omega
  have rad := quadraticEq e H hc g (q t) sm
  rw [hn, wg] at rad
  have one : (Per H g).card = 1 := by
    norm_num at rad
    omega
  have np : x ∉ Per H g := by
    obtain ⟨a, ha⟩ := card_eq_one.mp one
    have h0 := (perClosed H hc g).1
    rw [ha, mem_singleton] at h0
    rwa [ha, mem_singleton, ← h0]
  have pos := mt (per H g x hx).mpr np
  have half := affine e H hc (D g x) (q t x) pos ((dbl e H hc g x hx).trans_lt sm)
  have bx : ∀ a b, bit (xor a b) = bit a + bit b - 2 * (bit a * bit b) := by decide
  have sh := shift e H hc (fun y => bit (g y)) x hx
  unfold wt at half wg
  simp only [D, bx, sum_sub_distrib, sum_add_distrib, ← mul_sum, sh] at half
  calc
    _ = ∑ y ∈ H, bit (f y) * bit (f (y + x)) :=
      (sum_subset (subset_univ _) fun y _ hy => by simp [outside _ hy, bit]).symm
    _ = ∑ y ∈ H, bit (g y) * bit (g (y + x)) :=
      sum_congr rfl fun y hy => by rw [restr _ hy, restr _ (hc.2 _ hy _ hx)]
    _ = 12 := by omega

end

end LeanPool.ColumnGeometry.Obstruction
