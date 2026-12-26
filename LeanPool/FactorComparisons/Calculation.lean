/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.FactorComparisons.Rows
public import LeanPool.FactorComparisons.Language

/-!
# Counting distinct outputs with a sparse matrix

A checked block partition yields the integer transfer system. Each witness here is interpreted
with the original digit graph.
-/

@[expose] public section

namespace MarkerExact.Bitmap

variable {k q : ℕ} {g : Graph} {V : List Block} {U : Block} {M : Matrix}
  {b : List ℤ} {r : Row} {n : ℤ}
theorem decompose (ok : Correct k g) (qs : List ℕ) {bs : List Block}
    (h : valid g q U bs) :
    cost k (q :: qs) U = (bs.map (cost k qs)).sum := by
  rw [cost_step qs (labeled q bs) (unique h) (cover ok h) (uniform h)]
  simp only [labeled, List.map_map, Function.comp_def]

theorem last_entry (ok : Correct k g) {c : Block × List Block}
    (h : terminal g c) : cost k [1] c.1 = (c.2.length : ℤ) := by
  rw [decompose ok [] h.1]
  have one : ∀ u ∈ c.2, cost k [] u = 1 := by
    intro u hu
    exact cost_nil k (by
      have eq := List.all_eq_true.mp h.2 u hu
      intro hn
      simp [hn] at eq)
  have aux (l : List Block) (hl : ∀ u ∈ l, cost k [] u = 1) :
      (l.map (cost k [])).sum = (l.length : ℤ) := by
    induction l with
    | nil => simp
    | cons u l ih =>
      have eq := ih (fun v hv => hl _ (List.mem_cons_of_mem _ hv))
      rw [List.map_cons, List.sum_cons, hl u (by simp), eq, List.length_cons]
      omega
  exact aux c.2 one

theorem last_cost (ok : Correct k g) {cs : Ending}
    (h : lastOK g q U n cs) : cost k [q, 1] U = n := by
  rw [decompose ok [1] h.1, h.2.2, List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro c hc
  let : Decidable (terminal g c) := by unfold terminal; infer_instance
  exact last_entry ok (of_decide_eq_true (List.all_eq_true.mp h.2.1 c hc))

theorem start (ok : Correct k g) (h : TailsOK g q V b) :
    V.map (cost k [q, 1]) = b := by
  unfold TailsOK at h
  induction h with
  | nil => rfl
  | cons e _ ih =>
    obtain ⟨cs, hcs⟩ := e
    rw [List.map_cons, ih, last_cost ok hcs]

theorem transfer (ok : Correct k g) (qs : List ℕ) (h : rowOK g V U r) :
    cost k (4 :: qs) U = applyRow (V.map (cost k qs)) r := by
  rw [decompose ok qs h.1]
  have hr := h.2
  clear h
  induction r with
  | nil => rfl
  | cons ij r ih =>
    obtain ⟨j, m⟩ := ij
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hr
    obtain ⟨⟨hj, rfl⟩, ht⟩ := hr
    rw [applyRow, List.getElem?_map, List.getElem?_eq_getElem hj]
    simp only [pull, List.map_cons, List.sum_cons, List.getElem?_eq_getElem hj,
      Option.map_some, Option.getD_some, Nat.cast_one, one_mul]
    exact congrArg _ (ih ht)

theorem advance_all (ok : Correct k g) (qs : List ℕ) (h : RowsOK g V M) :
    V.map (cost k (4 :: qs)) = push M (V.map (cost k qs)) := by
  have aux (xs : List Block) (rs : Matrix) (hr : List.Forall₂ (rowOK g V) xs rs) :
      xs.map (cost k (4::qs)) = push rs (V.map (cost k qs)) := by
    unfold push
    induction hr with
    | nil => rfl
    | cons head _ ih => rw [List.map_cons, List.map_cons, transfer ok qs head, ih]
  exact aux V M h

theorem powers (ok : Correct k g) (h : RowsOK g V M) (e : TailsOK g q V b) (i : ℕ) :
    V.map (cost k (List.replicate i 4 ++ [q, 1])) = run M b i := by
  induction i with
  | zero => exact start ok e
  | succ i ih =>
    rw [List.replicate_succ, List.cons_append, advance_all ok _ h, ih, run]

theorem evaluate (ok : Correct k g) (h : RowsOK g V M) (e : TailsOK g (min k 4) V b)
    (head : V[0]?.getD [] = [initial]) (hk : 2 ≤ k) {s : ℕ} (hs : 2 ≤ s) :
    cost k (widths k s) [initial] = positive M b s := by
  have h0 : V[0]? = some [initial] := by
    cases hv : V[0]? with
    | none => simp [hv] at head
    | some a =>
      rw [hv] at head
      exact congrArg some (show a = [initial] from head)
  rw [widths_eq hk hs, positive, ← powers ok h e, List.getElem?_map, h0]
  rfl

end MarkerExact.Bitmap
