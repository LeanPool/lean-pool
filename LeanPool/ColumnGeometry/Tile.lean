/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.ColumnGeometry.Derivative
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Periods of low-weight quadratic functions

A count of translates controls the size of the period set.
-/

@[expose] public section

namespace LeanPool.ColumnGeometry.Low
open Finset

noncomputable section

variable {G : Type} [AddCommGroup G]

variable (e : ∀ x : G, x + x = 0)

include e

open scoped Classical in
theorem tile (H : Finset G) (hc : closed H) (S : Finset G)
    (st : ∀ x ∈ S, ∀ y ∈ H, x + y ∈ S) :
    ∃ R : Finset G, R ⊆ S ∧ ∀ g : G → ℤ,
      ∑ x ∈ S, g x = ∑ r ∈ R, ∑ y ∈ H, g (r + y) := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases z : S = ∅
    · exact ⟨∅, by simp, by simp [z]⟩
    obtain ⟨a, ha⟩ := nonempty_iff_ne_empty.mpr z
    let B := H.image (fun y => a + y)
    have hB : B ⊆ S := by
      intro x hx
      obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
      exact st _ ha _ hy
    have h0 : a ∈ B := mem_image.mpr ⟨0, hc.1, add_zero _⟩
    have hs : S \ B ⊂ S := ⟨sdiff_subset, fun l => (mem_sdiff.mp (l ha)).2 h0⟩
    have k : ∀ x ∈ S \ B, ∀ y ∈ H, x + y ∈ S \ B := by
      intro x hx y hy
      obtain ⟨i, j⟩ := mem_sdiff.mp hx
      refine mem_sdiff.mpr ⟨st _ i _ hy, fun q => j ?_⟩
      obtain ⟨b, hb, h⟩ := mem_image.mp q
      exact mem_image.mpr ⟨b + y, hc.2 _ hb _ hy, by rw [← add_assoc, h, inv e]⟩
    obtain ⟨R, sub, eq⟩ := ih _ hs k
    refine ⟨insert a R, insert_subset ha (Subset.trans sub hs.1), fun g => ?_⟩
    have na : a ∉ R := fun l => (mem_sdiff.mp (sub l)).2 h0
    have hsum : ∑ x ∈ B, g x = ∑ y ∈ H, g (a + y) :=
      sum_image (fun _ _ _ _ h => add_left_cancel h)
    rw [sum_insert na, ← eq, ← hsum, add_comm, sum_sdiff hB]

open scoped Classical in
theorem perDvd (H : Finset G) (hc : closed H) (f : G → Bool) :
    ((Per H f).card : ℤ) ∣ H.card ∧ ((Per H f).card : ℤ) ∣ wt H f := by
  obtain ⟨R, sub, eq⟩ := tile e _ (perClosed H hc f) H
    (fun x hx y hy => hc.2 x hx y (mem_filter.mp hy).1)
  constructor
  · exact ⟨R.card, by simpa [mul_comm] using eq (fun _ => 1)⟩
  · unfold wt
    rw [eq (fun x => bit (f x))]
    apply dvd_sum
    intro r hr
    have t : ∑ y ∈ Per H f, bit (f (r + y)) = ∑ _ ∈ Per H f, bit (f r) :=
      sum_congr rfl fun y hy => by rw [(mem_filter.mp hy).2 r (sub hr)]
    rw [t, sum_const, nsmul_eq_mul]
    exact dvd_mul_right _ _

open scoped Classical in
theorem quadraticEq (H : Finset G) (hc : closed H) (f : G → Bool) (q : quad f)
    (small : 2 * wt H f < H.card) :
    ((H.card : ℤ) - 2 * wt H f) ^ 2 = H.card * (Per H f).card := by
  have eq : ∑ u ∈ H, 2 * wt H (D f u) =
      ∑ u ∈ H, ((H.card : ℤ) - if u ∈ Per H f then (H.card : ℤ) else 0) := by
    apply sum_congr rfl
    intro u hu
    simp only [per H f u hu]
    split
    · omega
    · exact (affine e H hc _ (q u) (by assumption)
        ((dbl e H hc f u hu).trans_lt small)).trans (by simp)
  rw [← mul_sum, sum_sub_distrib, sum_const, nsmul_eq_mul, sum_ite,
    show H.filter (fun u => u ∈ Per H f) = Per H f from by ext; simp [Per],
    sum_const, nsmul_eq_mul] at eq
  have a : ∑ u ∈ H, wt H (D f u) = H.card * (wt H f + wt H f) - 2 * wt H f * wt H f :=
    avg e H hc f f
  rw [a] at eq
  simp at eq
  linarith

omit e in
open scoped Classical in
private theorem gap (n w p : ℤ) (size : n = 64 ∨ n = 256) (pos : 0 < w)
    (small : 8 * w < 3 * n) (a : p ∣ n) (b : p ∣ w) (eq : (n - 2 * w) ^ 2 = n * p) :
    4 * w = n ∧ 4 * p = n := by
  obtain ⟨k, h⟩ := dvd_sub a (dvd_mul_of_dvd_right b 2)
  have hp : 0 < p := by nlinarith
  have r : (n - 2 * w) * k = n := by
    apply mul_right_cancel₀ (ne_of_gt hp)
    have m := congrArg (fun x => (n - 2 * w) * x) h
    linarith
  have t : k = 2 ∨ k = 3 := by
    have : 1 < k := by by_contra! j; nlinarith
    have : k < 4 := by by_contra! j; nlinarith
    omega
  rcases t with rfl | rfl <;> omega

open scoped Classical in
theorem low (H : Finset G) (hc : closed H) (f : G → Bool) (q : quad f)
    (size : (H.card : ℤ) = 64 ∨ (H.card : ℤ) = 256)
    (pos : 0 < wt H f) (small : 8 * wt H f < 3 * (H.card : ℤ)) :
    4 * wt H f = H.card ∧ 4 * ((Per H f).card : ℤ) = H.card := by
  obtain ⟨a, b⟩ := perDvd e H hc f
  exact gap _ _ _ size pos small a b (quadraticEq e H hc f q (by omega))

end

end LeanPool.ColumnGeometry.Low
