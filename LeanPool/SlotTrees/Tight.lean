/-
Copyright (c) 2026 Artem Ripatti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Artem Ripatti
-/
module

public import LeanPool.SlotTrees.Matching

/-!
# Sharpness for the slot tree

Give each request the start and duration of the same (increasing)
rank. Sort deadlines *decreasingly* and skip q requests, assigning
request i+q to deadline i. No expansion of a column is allowed.
-/

@[expose] public section

namespace SlotTree
open ThreeLists Finset
noncomputable section

variable {α : Type} [LinearOrder α] {R Q : Rows} {n t q j : ℕ}

open scoped Classical in
private theorem rank_iff (S : Rows) (f : Slot → α) (p : α → Prop)
    (down : ∀ a b, a ≤ b → p b → p a) (i : Fin S.length) :
    i.val < count S (fun x => p (f x)) ↔ p (f (S.get (ranks S f i))) := by
  let e := ranks S f
  have hh : count S (fun x => p (f x)) = #{u | p (f (S.get (e u)))} := by
    rw [count_indices]
    symm
    apply card_bij' (fun u _ => e u) (fun u _ => e.symm u)
    · intro u hu
      exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hu).2⟩
    · intro u hu
      exact mem_filter.mpr ⟨mem_univ _, by simpa using (mem_filter.mp hu).2⟩
    · exact fun _ _ => e.symm_apply_apply _
    · exact fun _ _ => e.apply_symm_apply _
  rw [hh]
  exact Fin.lt_card_filter_univ_iff_apply_of_imp _
    (fun _ _ h => down _ _ (Tuple.monotone_sort (f ∘ S.get) h))

open scoped Classical in
private theorem by_rank (ht : 0 < t) (h : R.length = Q.length * t)
    (f : Slot → ℕ)
    (dom : ∀ z, t * count Q (fun x => f x ≤ z) ≤ count R (fun x => f x ≤ z))
    (i : Fin Q.length) :
    first ht h f ((ranks Q f).symm i) ≤ f (Q.get i) := by
  let p := fun u => u ≤ f (Q.get i)
  have down : ∀ a b, a ≤ b → p b → p a := fun _ _ h g => h.trans g
  let j := (ranks Q f).symm i
  have hj : j.val < count Q (fun x => p (f x)) :=
    (rank_iff Q f p down j).mpr (by simp [j, p])
  let u := finCongr h.symm (finProdFinEquiv (j, (⟨0, ht⟩ : Fin t)))
  apply (rank_iff R f p down u).mp
  change 0 + t * j.val < _
  rw [Nat.zero_add]
  exact (Nat.mul_lt_mul_of_pos_left hj ht).trans_le (dom _)

open scoped Classical in
private theorem deadline (ht : 0 < t) (h : R.length = Q.length * t)
    (req : Requests t n 0 0 R Q) (bound : n * (t - 1) < t * (q + 1))
    (i j : Fin Q.length) (hj : i.val = j.val + q) :
    (Q.get (ranks Q ends i)).finish ≤ (merge ht h).finish j := by
  let z := (Q.get (ranks Q ends i)).finish
  by_cases hz : z = 0
  · change z ≤ _; omega
  let p := fun u : ℕᵒᵈ => z - 1 < OrderDual.ofDual u
  have down : ∀ a b, a ≤ b → p b → p a := fun _ _ h g => g.trans_le h
  have hi : i.val < count Q (late (z - 1)) :=
    (rank_iff Q ends p down i).mpr (show z - 1 < z by omega)
  let u := finCongr h.symm (finProdFinEquiv (j, (⟨0, ht⟩ : Fin t)))
  suffices hv : u.val < count R (late (z - 1)) by
    have := (rank_iff R ends p down u).mp hv
    change z - 1 < (merge ht h).finish j at this
    change z ≤ _
    omega
  have complement (A : Rows) :
      count A (fun x => x.finish ≤ z - 1) + count A (late (z - 1)) = A.length := by
    induction A with
    | nil => simp
    | cons x A ih =>
      rw [count_cons, count_cons, List.length_cons]
      rw [show late (z - 1) x = (z - 1 < x.finish) from rfl]
      split_ifs <;> omega
  have e := (req.event Slot.finish (fun x => ⟨le_trans (Nat.le_add_right _ _) x.fits, le_rfl⟩)
    (z - 1)).2
  have a := complement R
  have b := congrArg (t * ·) (complement Q)
  rw [Nat.mul_add, req.total] at b
  have g := Nat.mul_le_mul_left t (show j.val + (q + 1) ≤ count Q (late (z - 1)) by omega)
  rw [Nat.mul_add] at g
  change 0 + t * j.val < _
  omega

open scoped Classical in
theorem match_requests (ht : 0 < t) (h : R.length = Q.length * t)
    (req : Requests t n 0 0 R Q) (bound : n * (t - 1) < t * (q + 1)) :
    Nonempty ((merge ht h).Matching (Q.length - q)) := by
  let u : Fin (Q.length - q) ↪ Fin Q.length :=
    ⟨fun i => ⟨i.val + q, by omega⟩, fun i j he => Fin.ext
      (Nat.add_right_cancel (congrArg Fin.val he))⟩
  let v : Fin (Q.length - q) ↪ Fin Q.length :=
    ⟨fun i => ⟨i.val, by omega⟩, fun i j he => Fin.ext (congrArg (@Fin.val Q.length) he)⟩
  let a := u.trans (ranks Q ends).toEmbedding
  have starts (i) := by_rank ht h Slot.start (fun z => by
    have := (req.event Slot.start (fun x => ⟨le_rfl, (Nat.le_add_right _ _).trans x.fits⟩) z).1
    simpa only [Nat.add_zero] using this) i
  have lengths (i) := by_rank ht h Slot.duration (fun z => by
    have := req.lengths z
    simp only [ite_self, Nat.add_zero] at this
    exact this.le) i
  refine ⟨a.trans (ranks Q Slot.start).symm.toEmbedding,
          a.trans (ranks Q Slot.duration).symm.toEmbedding, v, ?_⟩
  intro i
  exact (Nat.add_le_add (starts (a i)) (lengths (a i))).trans
    ((Q.get (a i)).fits.trans (deadline ht h req bound (u i) (v i) rfl))

open scoped Classical in
/-- Lower and upper bounds hold for the same three lists. -/
theorem sharp {N : ℕ} (ht : 0 < t) (height : j + q = j * t)
    (tree : Builds t q (j * t) (j * t + 1) 0 N) :
    ∃ k, ∃ P : ThreeLists k, k * t = N ∧
      P.Plan t ∧ P.deficit q ∧ Nonempty (P.Matching (k - q)) := by
  obtain ⟨w, _, hw⟩ := tree 0
  obtain ⟨R, hn, T⟩ := hw 0
  obtain ⟨Q, req⟩ := T.requests ht
  have hk : R.length = Q.length * t := by
    rw [Nat.mul_comm, req.total, Nat.add_zero]
  have bound : (j * t + 1) * (t - 1) < t * (q + 1) := by
    have hq' := congrArg (· * t) height
    rw [Nat.add_mul] at hq'
    rw [Nat.mul_sub, Nat.add_mul, Nat.mul_one, Nat.one_mul, Nat.mul_add, Nat.mul_one,
      Nat.mul_comm t q]
    omega
  refine ⟨Q.length, merge ht hk, ?_, plan ht hk, ?_, match_requests ht hk req bound⟩
  · exact hk.symm.trans hn
  · intro r M
    by_contra! few
    have cap := overlap ht hk M T.overlap height few
    obtain ⟨y, _, _, hp⟩ := T.force M.jobs (root_view ht hk M few T.blocks _) cap
      (by simp [count_zero (R := M.jobs) (p := before 0 0)
          (fun x _ h => (Nat.not_lt_zero _) h.2)])
    exact (Nat.not_succ_le_self _) (hp.trans
      ((count_le fun _ _ h => h.1).trans (cap y)))

open scoped Classical in
/-- Theorem 7, with equality in the branching prescription. -/
theorem grouping (ht : 0 < t) (hq : 0 < q) (height : j + q = j * t) :
    ∃ k, ∃ P : ThreeLists k, k * t = slots (1 + t * (j * t + 1)) (j * t + 1) (t * q) ∧
      P.Plan t ∧ P.deficit q ∧ Nonempty (P.Matching (k - q)) := by
  apply sharp ht height
  simpa only [Nat.zero_add] using build ht hq (j * t) (j * t + 1) 0

end
end SlotTree
