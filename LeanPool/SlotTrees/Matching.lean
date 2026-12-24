/-
Copyright (c) 2026 Artem Ripatti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Artem Ripatti
-/
module

public import LeanPool.SlotTrees.Tree
public import LeanPool.SlotTrees.Ranks

/-!
# The obstruction

No constraint relates the three injections in a matching beyond numerical
feasibility. Part A and the hypotheses of Part B follow by counting the
rounded labels. Only the duration column needs exact divisibility.
-/
@[expose] public section

namespace SlotTree
open ThreeLists Finset
noncomputable section

variable {R : Rows} {k r t j q : ℕ}

namespace ThreeLists.Matching
variable {P : ThreeLists k} (M : Matching P r)

open scoped Classical in
/-- The slot specified by one matched start, duration, and finish. -/
def row (i : Fin r) : Slot :=
  ⟨P.start (M.x i), P.duration (M.y i), P.finish (M.z i), M.fits i⟩

open scoped Classical in
/-- The job list associated with the matching. -/
def jobs := List.ofFn M.row

open scoped Classical in
@[simp] theorem length : M.jobs.length = r := by simp [jobs]

open scoped Classical in
theorem bound (p : Slot → Prop) (u : Fin k → Prop) (f : Fin r ↪ Fin k)
    (test : ∀ i, p (M.row i) → u (f i)) :
    count M.jobs p ≤ #{i | u i} := by
  rw [count_indices]
  let e := finCongr M.length
  apply card_le_card_of_injOn (fun i => f (e i)) _ (f.injective.comp e.injective).injOn
  intro i hi
  refine mem_filter.mpr ⟨mem_univ _, test (e i) ?_⟩
  have eq : M.jobs.get i = M.row (e i) := by
    have f (i : Fin (List.ofFn M.row).length) :
        (List.ofFn M.row).get i = M.row ⟨i.val, by simpa using i.isLt⟩ := by
      rw [List.get_eq_getElem, List.getElem_ofFn]
    exact f i
  rw [← eq]
  exact (mem_filter.mp hi).2
end ThreeLists.Matching

section
variable (ht : 0 < t) (h : R.length = k * t) (M : Matching (merge ht h) r)

open scoped Classical in
theorem late_bound (z : ℕ) :
    t * count M.jobs (late z) < count R (late z) + t := by
  let p := fun e : ℕᵒᵈ => z < OrderDual.ofDual e
  have h₁ := M.bound (late z) (fun i => p (first ht h ends i)) M.z (fun _ x => x)
  exact lt_of_le_of_lt (Nat.mul_le_mul_left _ h₁)
    (round_up ht h ends p (fun _ _ hle ha => ha.trans_le hle))

open scoped Classical in
theorem overlap (treeCap : ∀ z, count R (live z) ≤ j * t + 1)
    (height : j + q = j * t) (few : k < r + q) (z : ℕ) :
    count M.jobs (live z) ≤ j * t := by
  have sub := M.bound (early z) (fun i => first ht h Slot.start i ≤ z) M.x (fun _ x => x)
  have he : t * count M.jobs (early z) < count R (early z) + t :=
    lt_of_le_of_lt (Nat.mul_le_mul_left _ sub)
      (round_up ht h Slot.start (· ≤ z) (fun _ _ hu hv => hu.trans hv))
  have hl := late_bound ht h M z
  have hr := sweep R z
  rw [h] at hr
  have hs := congrArg (t * ·) (sweep M.jobs z)
  rw [M.length, Nat.mul_add, Nat.mul_add] at hs
  have hm := Nat.mul_le_mul_left t (show k + 1 ≤ r + q from few)
  rw [Nat.mul_add, Nat.mul_add, Nat.mul_one, Nat.mul_comm t k] at hm
  have hc := treeCap z
  rw [Nat.mul_comm j] at hc
  rw [← height]
  by_contra! hbad
  have hh := Nat.mul_le_mul_left t (show j + q + 1 ≤ count M.jobs (live z) from hbad)
  rw [Nat.mul_add, Nat.mul_add, Nat.mul_one] at hh
  omega

open scoped Classical in
theorem split_length (l : ℕ) (S : Rows) :
    count S (fun x => x.duration < l) + count S (long l) = S.length := by
  induction S with
  | nil => simp
  | cons x S ih =>
    simp only [count_cons, List.length_cons]
    rw [show long l x = (l ≤ x.duration) from rfl]
    split_ifs <;> omega

open scoped Classical in
theorem short_bound (l : ℕ) (mult : t ∣ count R (long l)) :
    t * count M.jobs (fun x => x.duration < l) ≤ count R (fun x => x.duration < l) := by
  have sub := M.bound (fun x => x.duration < l) (fun i => first ht h Slot.duration i < l)
    M.y (fun _ x => x)
  have hs : t * count M.jobs (fun x => x.duration < l) < count R (fun x => x.duration < l) + t :=
    lt_of_le_of_lt (Nat.mul_le_mul_left _ sub)
      (round_up ht h Slot.duration (· < l) (fun _ _ hu hv => hu.trans_lt hv))
  obtain ⟨b, hb⟩ := mult
  have sum := split_length l R
  rw [h, hb, Nat.mul_comm k] at sum
  by_contra! bad
  let s := count M.jobs (fun x => x.duration < l)
  have hs' : t * s + t * b > t * k := by unfold s; omega
  rw [← Nat.mul_add] at hs'
  have step := Nat.mul_le_mul_left t (show k + 1 ≤ s + b from Nat.lt_of_mul_lt_mul_left hs')
  rw [Nat.mul_add, Nat.mul_add, Nat.mul_one] at step
  unfold s at step
  omega

open scoped Classical in
theorem root_view (few : k < r + q) (mult : ∀ l, t ∣ count R (long l)) (w : ℕ) :
    View t q M.jobs R 0 0 w := by
  constructor
  · intro l y _ _ _ _
    have hl := late_bound ht h M y
    have hs := short_bound ht h M l (mult l)
    have hR := split_length l R
    rw [h, Nat.mul_comm k] at hR
    have hJ := split_length l M.jobs
    rw [M.length] at hJ
    have hu : count M.jobs (long l) ≤ count M.jobs (late y) +
        count M.jobs (available l y) := by
      apply split_le
      unfold long late available
      intros; omega
    have hw := Nat.mul_le_mul_left t hu
    rw [Nat.mul_add] at hw
    have hv := congrArg (t * ·) hJ
    rw [Nat.mul_add] at hv
    have hm := Nat.mul_le_mul_left t (show k + 1 ≤ r + q from few)
    rw [Nat.mul_add, Nat.mul_add, Nat.mul_one] at hm
    rw [Nat.mul_add]
    omega
  · intro p _
    exact (M.bound _ (fun i => p (first ht h Slot.start i)) M.x
      (fun _ x => x)).trans (subset_count ht h _ p)

end

open scoped Classical in
/-- The lower-bound direction of the grouping theorem, for every t ≥ 2.
Use q = j*(t-1). The hypothesis j+q = j*t keeps the algebra linear. -/
theorem obstruction (ht : 0 < t) (hq : 0 < q) (height : j + q = j * t) :
    ∃ k, ∃ P : ThreeLists k, k * t = slots (1 + t * (j * t + 1)) (j * t + 1) (t * q) ∧
      P.Plan t ∧ P.deficit q := by
  obtain ⟨w, _, hw⟩ := build ht hq (j * t) (j * t + 1) 0 0
  obtain ⟨R, hn, T⟩ := hw 0
  obtain ⟨k, hk⟩ := T.blocks 0
  rw [count_all (R := R) (p := long 0) (fun x _ => Nat.zero_le x.duration), Nat.mul_comm] at hk
  refine ⟨k, merge ht hk, ?_, plan ht hk, ?_⟩
  · simpa only [hk, Nat.zero_add] using hn
  · intro r M
    by_contra! few
    have cap := overlap ht hk M T.overlap height few
    obtain ⟨y, _, _, hp⟩ := T.force M.jobs (root_view ht hk M few T.blocks _) cap
      (by simp [count_zero (R := M.jobs) (p := before 0 0)
          (fun x _ h => (Nat.not_lt_zero _) h.2)])
    exact (Nat.not_succ_le_self _) (hp.trans
      ((count_le fun _ _ h => h.1).trans (cap y)))

end
end SlotTree
