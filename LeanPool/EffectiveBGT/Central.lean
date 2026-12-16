/-
Copyright (c) 2026 Anish Gupta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anish Gupta
-/
-- Modified by Lean Pool contributors for integration and proof maintenance.
module

public import LeanPool.EffectiveBGT.Powers

/-! # Central in the approximate-group development -/

@[expose] public noncomputable section
namespace BGT.Local.Chart
variable {G : Type} {L : Local G} {C : Chart L}

open Classical in
/-- A nontrivial group element with the data for separating out its cyclic direction. -/
structure Direction (C : Chart L) where
  /-- The local element giving the direction. -/
  u : G
  ne : u ≠ L.e
  minimal : ∀ x, x ≠ L.e → C.d u ≤ C.d x
  small : C.d u ≤ 1 / 10000

open Classical in
theorem direction_of_small (C : Chart L) {x : G} (ne : x ≠ L.e) (hx : C.d x ≤ 1 / 10000) :
    ∃ U : C.Direction, C.d U.u ≤ C.d x := by
  have := C.finite
  have : Fintype G := Fintype.ofFinite G
  let B := Finset.univ.filter (fun y => y ≠ L.e)
  obtain ⟨u, hu, min⟩ := Finset.exists_min_image B C.d
    ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ne⟩⟩
  have b := min x (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ne⟩)
  exact ⟨⟨u, (Finset.mem_filter.mp hu).2,
    fun y hy => min y (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩), b.trans hx⟩, b⟩

namespace Direction
variable (U : C.Direction)

open Classical in
theorem pos : 0 < C.d U.u := (C.nn _).lt_of_ne (Ne.symm (mt (C.zero _).mp U.ne))

open Classical in
theorem central {u x : G} (e : C.d u = C.d U.u) (hx : C.d x ≤ 1 / 1000) :
    L.total u x = L.total x u := by
  obtain ⟨z, m, b⟩ := C.bracket u x (by linarith [U.small])
  have ez : z = L.e := by
    by_contra ne
    have ub := mul_le_mul_of_nonneg_left hx U.pos.le
    rw [e] at b
    linarith only [ub, b, U.minimal z ne, U.pos]
  rw [ez] at m
  exact L.unique m (L.right _)

open Classical in
theorem power_central {k : ℤ} {x : G} (le : C.bill U.u k ≤ 1 / 100)
    (hx : C.d x ≤ 1 / 1000) : L.total (L.zpower U.u k) x = L.total x (L.zpower U.u k) := by
  have aux (u : G) (e : C.d u = C.d U.u) (n : ℕ) (b : (n : ℝ) * C.d u ≤ 1 / 100) :
      L.total (L.val (List.replicate n u)) x = L.total x (L.val (List.replicate n u)) := by
    induction n with
    | zero => exact (L.total_eq (L.left _)).trans (L.total_eq (L.right _)).symm
    | succ n ih =>
      rw [Nat.cast_succ, add_mul, one_mul] at b
      have p := C.nn u
      have f := C.short (List.replicate n u) (by rw [weightSum_replicate]; linarith)
      rw [weightSum_replicate] at f
      have d := U.small
      rw [List.replicate_succ]
      change L.total (L.total u (L.val (List.replicate n u))) x = L.total x (L.total u (L.val
          (List.replicate n u)))
      rw [C.assoc (by linarith), ih (by linarith), ← C.assoc (by linarith),
        U.central e hx, C.assoc (by linarith)]
  unfold zpower block
  apply aux
  · split <;> simp [C.inv]
  · rw [Nat.cast_natAbs, Int.cast_abs]
    split <;> simpa only [C.inv, bill] using le

open Classical in
/-- Equality in the central quotient, also used to compare products
that temporarily leave the ball of chosen representatives. -/
def Related (x y : G) : Prop :=
  ∃ k : ℤ, C.bill U.u k ≤ 1 / 100 ∧ L.total x (L.zpower U.u k) = y

open Classical in
theorem refl (x : G) : U.Related x x :=
  ⟨0, by simp, by rw [zpower_zero, L.total_eq (L.right _)]⟩

open Classical in
theorem symm {x y : G} (hx : C.d x ≤ 1 / 1000) (r : U.Related x y) : U.Related y x := by
  obtain ⟨k, b, rfl⟩ := r
  have p := C.power_le (b.trans (by norm_num))
  have p' := C.power_le (u := U.u) (k := -k) (by rw [bill_neg]; linarith)
  rw [bill_neg] at p'
  refine ⟨-k, by rwa [bill_neg],?_⟩
  rw [C.assoc (by linarith), C.power_add (by rw [bill_neg]; linarith), add_neg_cancel,
    zpower_zero, L.total_eq (L.right _)]

open Classical in
theorem related_cost {x y : G} {k : ℤ} (hx : C.d x ≤ 1 / 1000) (hy : C.d y ≤ 1 / 1000)
    (le : C.bill U.u k ≤ 1 / 10) (e : L.total x (L.zpower U.u k) = y) :
    C.bill U.u k ≤ 3 * (C.d x + C.d y) := by
  have p := C.power_le (le.trans (by norm_num))
  have b := C.total_le (x := L.inv x) (y := y) (by rw [C.inv]; linarith)
  rw [C.inv] at b
  have q : L.total (L.inv x) y = L.zpower U.u k := by
    rw [← e, C.left_undo (by linarith)]
  rw [q] at b
  linarith only [C.power_ge (le.trans (by norm_num)), b, C.nn x, C.nn y]

open Classical in
theorem trans {x y z : G} (hx : C.d x ≤ 1 / 1000) (_hy : C.d y ≤ 1 / 1000)
    (hz : C.d z ≤ 1 / 1000) (a : U.Related x y) (b : U.Related y z) : U.Related x z := by
  obtain ⟨k, bk, ek⟩ := a
  obtain ⟨l, bl, el⟩ := b
  have p := C.power_le (bk.trans (by norm_num))
  have q := C.power_le (bl.trans (by norm_num))
  have e : L.total x (L.zpower U.u (k + l)) = z := by
    rw [← C.power_add (by linarith), ← C.assoc (by linarith), ek, el]
  have s := U.related_cost hx hz (by linarith [C.bill_add U.u k l]) e
  exact ⟨k + l, by linarith, e⟩

open Classical in
theorem inv_related {x y : G} (hx : C.d x ≤ 1 / 1000) (r : U.Related x y) :
    U.Related (L.inv x) (L.inv y) := by
  obtain ⟨k, b, rfl⟩ := r
  have p := C.power_le (b.trans (by norm_num))
  refine ⟨-k, by rwa [bill_neg],?_⟩
  rw [C.inv_total (by linarith), C.power_neg (by linarith),
    U.power_central (by rw [bill_neg]; exact b) (by rw [C.inv]; exact hx)]

open Classical in
theorem mul_right {x y z : G} (hx : C.d x ≤ 1 / 1000) (hz : C.d z ≤ 1 / 1000)
    (r : U.Related x y) : U.Related (L.total x z) (L.total y z) := by
  obtain ⟨k, b, rfl⟩ := r
  have p := C.power_le (b.trans (by norm_num))
  refine ⟨k, b,?_⟩
  rw [C.assoc (by linarith), ← U.power_central b hz, ← C.assoc (by linarith)]

open Classical in
theorem mul_left {x y z : G} (hx : C.d x ≤ 1 / 1000) (hz : C.d z ≤ 1 / 1000)
    (r : U.Related x y) : U.Related (L.total z x) (L.total z y) := by
  obtain ⟨k, b, rfl⟩ := r
  have p := C.power_le (b.trans (by norm_num))
  exact ⟨k, b, C.assoc (by linarith)⟩

open Classical in
theorem mul_small {x y : G} (hx : C.d x ≤ 1 / 10000) (hy : C.d y ≤ 1 / 10000) :
    C.d (L.total x y) ≤ 1 / 1000 :=
  (C.total_le (by linarith)).trans (by linarith)

open Classical in
theorem mul_related {x y a b : G} (hx : C.d x ≤ 1 / 10000) (hy : C.d y ≤ 1 / 10000)
    (ha : C.d a ≤ 1 / 10000) (hb : C.d b ≤ 1 / 10000) (r : U.Related x a) (s : U.Related y b) :
    U.Related (L.total x y) (L.total a b) :=
  U.trans (mul_small hx hy) (mul_small ha hy) (mul_small ha hb)
    (U.mul_right (by linarith) (by linarith) r) (U.mul_left (by linarith) (by linarith) s)

end Direction
end BGT.Local.Chart
