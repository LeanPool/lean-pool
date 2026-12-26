/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.ColumnGeometry.Split28

/-!
# Comparing cubic slices of size 32

The distance between two translates is a quadratic weight. Averaging this distance
produces a common direction in which three slices of weight four are invariant.
-/

@[expose] public section

namespace LeanPool.ColumnGeometry.Low.Cubic28
open Finset

noncomputable section

variable {G : Type} [AddCommGroup G]

variable (e : ∀ x : G, x + x = 0)

include e

open scoped Classical in
theorem minQuad32 (H : Finset G) (hc : closed H) (size : H.card = 32)
    (f : G → Bool) (q : quad f) : wt H f = 0 ∨ 8 ≤ wt H f := by
  have pos := positive H f
  by_contra! bad
  have m := (low28 e H hc _ q (by omega) (by omega) (by omega)).1
  omega

open scoped Classical in
theorem minCube32 (H : Finset G) (hc : closed H) (size : H.card = 32)
    (f : G → Bool) (q : cube f) : wt H f = 0 ∨ 4 ≤ wt H f := by
  by_contra! bad
  have c : ∀ x ∈ H, f x = f 0 := by
    intro x hx
    have b := dbl e H hc f x hx
    have h := minQuad32 e H hc size _ (q x)
    have z : wt H (D f x) = 0 := by omega
    simpa [D, eq_comm (a := f 0)] using (zero _ _).mp z 0 hc.1
  have r : wt H f = ∑ _ ∈ H, bit (f 0) := sum_congr rfl fun x hx => by rw [c x hx]
  cases z : f 0 <;> simp [z, bit, size] at r <;> omega

variable (H : Finset G) (hc : closed H) (size : H.card = 32)
  (f : G → Bool) (q : cube f)

include hc size q

open scoped Classical in
theorem whenEmpty (a b : G) (z : wt H (tr f a) = 0) :
    wt H (tr f b) = 0 ∨ 8 ≤ wt H (tr f b) := by
  obtain ⟨g, t, gdef, _, _⟩ := mixed e H hc f q a b 0 hc.1
  have eq (x) (hx : x ∈ H) : g x = tr f b x := by
    simp [gdef, (zero _ _).mp z x hx]
  have w : wt H (tr f b) = wt H g := sum_congr rfl fun x hx => by rw [eq x hx]
  rw [w]
  exact minQuad32 e H hc size _ t

open scoped Classical in
/-- Two weight-four slices of a cubic agree under some translation
outside any two prescribed directions. The average mixed distance is seven,
and all nonzero distances are at least eight. -/
theorem matchSlices (a b : G) (wa : wt H (tr f a) = 4) (wb : wt H (tr f b) = 4)
    (u : G) :
    ∃ d ∈ H, d ≠ 0 ∧ d ≠ u ∧ ∀ x ∈ H, tr f b (x + d) = tr f a x := by
  let S : Finset G := {0, u}
  let m (v : G) := wt H (fun x => xor (tr f a x) (tr f b (x + v)))
  have avgM : ∑ v ∈ H, m v = 224 := by
    have z := avg e H hc (tr f a) (tr f b)
    rw [wa, wb, size] at z
    exact z
  by_contra! bad
  have t : (∑ _ ∈ H \ S, (8 : ℤ)) ≤ ∑ v ∈ H \ S, m v := by
    apply sum_le_sum
    intro v hv
    obtain ⟨h1, h2⟩ := mem_sdiff.mp hv
    have hh : v ≠ 0 ∧ v ≠ u := by simpa [S] using h2
    obtain ⟨g, t, gdef, _, _⟩ := mixed e H hc f q a b v h1
    unfold m
    rw [← gdef]
    rcases minQuad32 e H hc size g t with z | z
    · obtain ⟨x, hx, ne⟩ := bad v h1 hh.1 hh.2
      have xz := (zero _ _).mp z x hx
      rw [gdef] at xz
      exact (ne ((by decide : ∀ i j : Bool, xor i j = false → j = i) _ _ xz)).elim
    · exact z
  have bound : ∑ v ∈ H \ S, m v ≤ ∑ v ∈ H, m v :=
    sum_le_sum_of_subset_of_nonneg sdiff_subset (fun _ _ _ => positive _ _)
  have sc : S.card ≤ 2 := by
    calc
      _ ≤ ({u} : Finset G).card + 1 := card_insert_le _ _
      _ = 2 := by simp
  have sub := card_le_card (inter_subset_right (s₁ := H) (s₂ := S))
  have num := card_sdiff_add_card_inter H S
  rw [avgM] at bound
  rw [sum_const, nsmul_eq_mul] at t
  omega

open scoped Classical in
theorem commonShift (a b c u : G) (wa : wt H (tr f a) = 4)
    (wb : wt H (tr f b) = 4) (wc : wt H (tr f c) = 4) :
    ∃ d ∈ H, d ≠ 0 ∧ d ≠ u ∧
      ∀ r ∈ ({a, b, c} : Finset G), ∀ x ∈ H, tr f r (x + d) = tr f r x := by
  obtain ⟨d, hd, d0, du, ad⟩ := matchSlices e H hc size f q a a wa wa u
  have move (r : G) (wr : wt H (tr f r) = 4) (x : G) (hx : x ∈ H) :
      tr f r (x + d) = tr f r x := by
    obtain ⟨v, hv, _, _, eq⟩ := matchSlices e H hc size f q a r wa wr u
    have t (y : G) (hy : y ∈ H) : tr f r y = tr f a (y + v) := by
      simpa only [inv e] using eq (y + v) (hc.2 _ hy _ hv)
    rw [t _ (hc.2 _ hx _ hd), t _ hx, add_right_comm, ad _ (hc.2 _ hx _ hv)]
  refine ⟨d, hd, d0, du, ?_⟩
  intro r hr
  simp only [mem_insert, mem_singleton] at hr
  rcases hr with rfl | rfl | rfl
  · exact ad
  · exact move _ wb
  · exact move _ wc

end

end LeanPool.ColumnGeometry.Low.Cubic28
