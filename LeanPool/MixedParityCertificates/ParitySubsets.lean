/-
Copyright (c) 2026 Ran Baixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ran Baixin
-/
module

public import Std

/-!
# Fixed-size choices of identities in one packet

The input list supplies a reference order. Each selected set has one
representative in that order when the input identities are distinct.
The list recursion needs no equality test on the identity type.
-/

@[expose] public section
namespace ParitySubsets

variable {α : Type} {xs ys zs : List α} {m q : Nat}

/-- Binomial coefficients by Pascal's recurrence, including zero
above the diagonal. The first argument is the packet size. -/
def binom : Nat → Nat → Nat
  | 0, 0 => 1
  | 0, Nat.succ _ => 0
  | Nat.succ _, 0 => 1
  | n+1, k+1 => binom n k + binom n (k+1)

theorem binom_zero (m : Nat) : binom m 0 = 1 := by
  cases m <;> rfl

theorem binom_empty (q : Nat) : binom 0 (q+1) = 0 := rfl

theorem binom_succ (m q : Nat) :
    binom (m+1) (q+1) = binom m q + binom m (q+1) := by
  rw [binom]

theorem binom_over (over : m < q) : binom m q = 0 := by
  induction m generalizing q with
  | zero =>
    cases q with
    | zero => omega
    | succ q => exact binom_empty q
  | succ m ih =>
    cases q with
    | zero => omega
    | succ q =>
      rw [binom_succ, ih (q := q) (by omega), ih (q := q+1) (by omega)]

theorem binom_self (m : Nat) : binom m m = 1 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [binom_succ, ih, binom_over (Nat.lt_succ_self m)]

theorem binom_positive (le : q ≤ m) : 0 < binom m q := by
  induction m generalizing q with
  | zero =>
    have eq : q = 0 := by omega
    rw [eq, binom_zero] <;> omega
  | succ m ih =>
    cases q with
    | zero =>
      rw [binom_zero] <;> omega
    | succ q =>
      have pos := ih (q := q) (by omega)
      rw [binom_succ]
      omega

/-- The factorial identity identifies the Pascal recursion with the
usual binomial coefficient without using natural-number division. -/
def fact : Nat → Nat
  | 0 => 1
  | n+1 => (n+1) * fact n

theorem fact_succ (n : Nat) : fact (n+1) = (n+1) * fact n := by rw [fact]

theorem binom_factorial (n a b : Nat) (sum : a+b = n) :
    binom n a * fact a * fact b = fact n := by
  induction n generalizing a b with
  | zero =>
    have ha : a = 0 := by omega
    have hb : b = 0 := by omega
    subst a
    subst b
    rfl
  | succ n ih =>
    cases a with
    | zero =>
      have eq : b = n+1 := by omega
      rw [eq, binom_zero, show fact 0 = 1 from rfl, Nat.mul_one, Nat.one_mul]
    | succ a =>
      cases b with
      | zero =>
        have eq : a = n := by omega
        subst a
        rw [binom_self, show fact 0 = 1 from rfl, Nat.one_mul, Nat.mul_one]
      | succ b =>
        change (a+1)+(b+1) = n+1 at sum
        change binom (n+1) (a+1) * fact (a+1) * fact (b+1) = fact (n+1)
        have left : binom n a * fact (a+1) * fact (b+1) = (a+1) * fact n := by
          rw [← ih a (b+1) (by omega), fact_succ a]
          ac_rfl
        have right : binom n (a+1) * fact (a+1) * fact (b+1) = (b+1) * fact n := by
          rw [← ih (a+1) b (by omega), fact_succ b]
          ac_rfl
        rw [binom_succ, Nat.add_mul, Nat.add_mul, left, right, ← Nat.add_mul, sum,
          fact_succ n]

theorem binom_factorial_sub (le : q ≤ m) :
    binom m q * fact q * fact (m-q) = fact m :=
  binom_factorial m q (m-q) (by omega)

/-- The first block includes the head. The second block omits it.
Within a row the order is inherited from the input list. -/
def choices : List α → Nat → List (List α)
  | [], 0 => [[]]
  | [], Nat.succ _ => []
  | _ :: _, 0 => [[]]
  | x :: tail, k+1 => (choices tail k).map (List.cons x) ++ choices tail (k+1)

theorem choices_zero (xs : List α) : choices xs 0 = [[]] := by
  cases xs <;> rfl

theorem choices_empty (q : Nat) : choices ([] : List α) (q+1) = [] := rfl

theorem choices_cons (x : α) (xs : List α) (q : Nat) :
    choices (x :: xs) (q+1) = (choices xs q).map (List.cons x) ++ choices xs (q+1) := by
  rw [choices]

theorem length_choices (xs : List α) (q : Nat) :
    (choices xs q).length = binom xs.length q := by
  induction xs generalizing q with
  | nil => cases q <;> rfl
  | cons x xs ih =>
    cases q with
    | zero => rw [choices_zero, binom_zero, List.length_cons, List.length_nil]
    | succ q =>
      rw [choices_cons, List.length_append, List.length_map, ih q, ih (q+1),
        List.length_cons, binom_succ]

theorem choices_over (over : xs.length < q) : choices xs q = [] :=
  List.length_eq_zero_iff.mp ((length_choices xs q).trans (binom_over over))

theorem choices_all (xs : List α) : choices xs xs.length = [xs] := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.length_cons, choices_cons, ih,
      choices_over (xs := xs) (Nat.lt_succ_self xs.length)] <;> rfl

/-! ## Membership and completeness -/

theorem mem_skip (x : α) (h : ys ∈ choices xs q) : ys ∈ choices (x :: xs) q := by
  cases q with
  | zero =>
    rw [choices_zero] at h ⊢
    exact h
  | succ q =>
    rw [choices_cons]
    exact List.mem_append.mpr (Or.inr h)

theorem mem_take (x : α) (h : ys ∈ choices xs q) : x :: ys ∈ choices (x :: xs) (q+1) := by
  rw [choices_cons]
  exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨ys, h, rfl⟩))

theorem complete (sub : ys.Sublist xs) : ys ∈ choices xs ys.length := by
  induction sub with
  | slnil => exact List.mem_singleton.mpr rfl
  | cons x _ ih => exact mem_skip x ih
  | cons_cons x _ ih => exact mem_take x ih

private theorem empty_sublist (xs : List α) : ([] : List α).Sublist xs := by
  induction xs with
  | nil => exact .slnil
  | cons x _ ih => exact ih.cons x

theorem sound (h : ys ∈ choices xs q) : ys.Sublist xs ∧ ys.length = q := by
  induction xs generalizing ys q with
  | nil =>
    cases q with
    | zero =>
      rw [choices_zero, List.mem_singleton] at h
      subst ys
      exact ⟨.slnil, rfl⟩
    | succ q =>
      rw [choices_empty] at h
      exact False.elim (List.not_mem_nil h)
  | cons x xs ih =>
    cases q with
    | zero =>
      rw [choices_zero, List.mem_singleton] at h
      subst ys
      exact ⟨empty_sublist _, rfl⟩
    | succ q =>
      rw [choices_cons, List.mem_append] at h
      rcases h with useHead | omitHead
      · obtain ⟨zs, hz, rfl⟩ := List.mem_map.mp useHead
        obtain ⟨sub, len⟩ := ih hz
        exact ⟨sub.cons_cons x, by rw [List.length_cons, len]⟩
      · obtain ⟨sub, len⟩ := ih omitHead
        exact ⟨sub.cons x, len⟩

theorem mem_choices :
    ys ∈ choices xs q ↔ ys.Sublist xs ∧ ys.length = q := by
  refine ⟨sound, ?_⟩
  rintro ⟨sub, rfl⟩
  exact complete sub

theorem row_nodup (nd : xs.Nodup) (h : ys ∈ choices xs q) : ys.Nodup :=
  (sound h).1.nodup nd

/-! ## Distinctness of the table -/

private theorem prepend_nodup (x : α) {rows : List (List α)} (nd : rows.Nodup) :
    (rows.map (List.cons x)).Nodup := by
  induction rows with
  | nil => exact List.nodup_nil
  | cons y rows ih =>
    obtain ⟨fresh, tail⟩ := List.nodup_cons.mp nd
    rw [List.map_cons]
    refine List.nodup_cons.mpr ⟨?_, ih tail⟩
    intro hit
    obtain ⟨z, hz, eq⟩ := List.mem_map.mp hit
    exact fresh ((List.cons.inj eq).2 ▸ hz)

theorem choices_nodup (nd : xs.Nodup) (q : Nat) : (choices xs q).Nodup := by
  induction xs generalizing q with
  | nil => cases q <;> simp [choices]
  | cons x xs ih =>
    obtain ⟨fresh, tail⟩ := List.nodup_cons.mp nd
    cases q with
    | zero => simp [choices_zero]
    | succ q =>
      rw [choices_cons]
      refine List.nodup_append.mpr
        ⟨prepend_nodup x (ih (q := q) tail), ih (q := q+1) tail, ?_⟩
      intro ys hy zs hz eq
      subst zs
      obtain ⟨us, _, rfl⟩ := List.mem_map.mp hy
      exact fresh ((sound hz).1.subset (by simp))

/-! ## Canonical representatives of unordered identity sets -/

private theorem head_cases {x : α} (sub : ys.Sublist (x :: xs)) :
    ys.Sublist xs ∨ ∃ us : List α, ys = x :: us ∧ us.Sublist xs := by
  cases sub
  · exact Or.inl (by assumption)
  · refine Or.inr ⟨_, rfl, ?_⟩
    assumption

theorem sublist_ext (nd : xs.Nodup) (left : ys.Sublist xs) (right : zs.Sublist xs)
    (same : ∀ e, e ∈ ys ↔ e ∈ zs) : ys = zs := by
  induction xs generalizing ys zs with
  | nil =>
    cases left
    cases right
    rfl
  | cons x xs ih =>
    obtain ⟨fresh, tail⟩ := List.nodup_cons.mp nd
    rcases head_cases left with skipL | ⟨us, rfl, useL⟩
    · rcases head_cases right with skipR | ⟨vs, rfl, _⟩
      · exact ih tail skipL skipR same
      · exact False.elim (fresh (skipL.subset ((same x).mpr (by simp))))
    · rcases head_cases right with skipR | ⟨vs, rfl, useR⟩
      · exact False.elim (fresh (skipR.subset ((same x).mp (by simp))))
      · apply congrArg (List.cons x)
        apply ih tail useL useR
        intro e
        constructor
        · intro he
          have h := (same e).mp (List.mem_cons_of_mem x he)
          exact (List.mem_cons.mp h).resolve_left (fun eq => fresh (eq ▸ useL.subset he))
        · intro he
          have h := (same e).mpr (List.mem_cons_of_mem x he)
          exact (List.mem_cons.mp h).resolve_left (fun eq => fresh (eq ▸ useR.subset he))

theorem choices_ext (nd : xs.Nodup) (left : ys ∈ choices xs q)
    (right : zs ∈ choices xs q) (same : ∀ e, e ∈ ys ↔ e ∈ zs) : ys = zs :=
  sublist_ext nd (sound left).1 (sound right).1 same

/-- A choice supplied in any order determines precisely one table row.
This counts identity sets even when external lists use another order. -/
theorem representative (nd : xs.Nodup) (distinct : ys.Nodup) (inside : ys ⊆ xs)
    (size : ys.length = q) :
    ∃ zs : List α, zs ∈ choices xs q ∧ (∀ e, e ∈ zs ↔ e ∈ ys) ∧
      ∀ us, us ∈ choices xs q → (∀ e, e ∈ us ↔ e ∈ ys) → us = zs := by
  classical
  let zs := xs.filter (fun e => decide (e ∈ ys))
  have sub : zs.Sublist xs := List.filter_sublist
  have mem (e : α) : e ∈ zs ↔ e ∈ ys := by
    constructor
    · intro h
      exact of_decide_eq_true (List.mem_filter.mp h).2
    · intro h
      exact List.mem_filter.mpr ⟨inside h, decide_eq_true h⟩
  have fwd : zs ⊆ ys := by
    intro e he
    exact (mem e).mp he
  have rev : ys ⊆ zs := by
    intro e he
    exact (mem e).mpr he
  have len := Nat.le_antisymm ((sub.nodup nd).length_le_of_subset fwd)
    (distinct.length_le_of_subset rev)
  have row : zs ∈ choices xs q := mem_choices.mpr ⟨sub, len.trans size⟩
  refine ⟨zs, row, mem, ?_⟩
  intro us hu same
  exact choices_ext nd hu row (fun e => (same e).trans (mem e).symm)

/-- Interface for multiplying independent packets. All four properties
refer to the same concrete list of choices. -/
theorem packet (nd : xs.Nodup) (q : Nat) :
    (choices xs q).Nodup ∧
      (∀ ys, ys ∈ choices xs q ↔ ys.Sublist xs ∧ ys.length = q) ∧
      (∀ ys, ys ∈ choices xs q → ys.Nodup) ∧
      (choices xs q).length = binom xs.length q :=
  ⟨choices_nodup nd q, fun _ => mem_choices, fun _ => row_nodup nd, length_choices xs q⟩

/-- When one row is combined with each remaining choice, the number of
entries multiplies. Counting distinct outputs additionally requires
injectivity of the combination on the relevant rows. -/
theorem blocks_length {β γ : Type} (xs : List α) (q : Nat) (rest : List β)
    (combine : List α → β → γ) :
    ((choices xs q).flatMap (fun ys => rest.map (combine ys))).length =
      binom xs.length q * rest.length := by
  have aux (rows : List (List α)) :
      (rows.flatMap (fun ys => rest.map (combine ys))).length =
        rows.length * rest.length := by
    induction rows with
    | nil => simp
    | cons y rows ih =>
      rw [List.flatMap_cons, List.length_append, List.length_map, ih,
        List.length_cons, Nat.add_mul, Nat.one_mul, Nat.add_comm]
  rw [aux, length_choices]

theorem mem_blocks {β γ : Type} {rest : List β} {combine : List α → β → γ} {z : γ} :
    z ∈ (choices xs q).flatMap (fun ys => rest.map (combine ys)) ↔
      ∃ ys : List α, ys.Sublist xs ∧ ys.length = q ∧ ∃ b, b ∈ rest ∧ combine ys b = z := by
  constructor
  · intro hz
    obtain ⟨ys, hy, hm⟩ := List.mem_flatMap.mp hz
    exact ⟨ys, (sound hy).1, (sound hy).2, List.mem_map.mp hm⟩
  · rintro ⟨ys, sub, size, h⟩
    exact List.mem_flatMap.mpr ⟨ys, mem_choices.mpr ⟨sub, size⟩, List.mem_map.mpr h⟩

private theorem map_distinct {β γ : Type} {rows : List β} (f : β → γ)
    (nd : rows.Nodup) (inj : ∀ u, u ∈ rows → ∀ v, v ∈ rows → f u = f v → u = v) :
    (rows.map f).Nodup := by
  induction rows with
  | nil => exact List.nodup_nil
  | cons u rows ih =>
    obtain ⟨fresh, tail⟩ := List.nodup_cons.mp nd
    rw [List.map_cons]
    refine List.nodup_cons.mpr ⟨?_, ih tail ?_⟩
    · intro hu
      obtain ⟨v, hv, eq⟩ := List.mem_map.mp hu
      have same := inj v (List.mem_cons_of_mem _ hv) u (by simp) eq
      exact fresh (same ▸ hv)
    · intro a ha b hb eq
      exact inj a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb) eq

/-- A one-step product of distinct tables has distinct outputs if the
two inputs can be recovered from an output. Only actual rows matter. -/
theorem blocks_nodup {β γ : Type} {rest : List β} (nd : xs.Nodup) (q : Nat)
    (nr : rest.Nodup) (combine : List α → β → γ)
    (inj : ∀ ys, ys ∈ choices xs q → ∀ u, u ∈ rest →
      ∀ zs, zs ∈ choices xs q → ∀ v, v ∈ rest →
        combine ys u = combine zs v → ys = zs ∧ u = v) :
    ((choices xs q).flatMap (fun ys => rest.map (combine ys))).Nodup := by
  have aux (rows : List (List α)) (unique : rows.Nodup) (inside : rows ⊆ choices xs q) :
      (rows.flatMap (fun ys => rest.map (combine ys))).Nodup := by
    induction rows with
    | nil => exact List.nodup_nil
    | cons ys rows ih =>
      obtain ⟨fresh, tail⟩ := List.nodup_cons.mp unique
      have hy : ys ∈ choices xs q := inside (by simp)
      have old : rows ⊆ choices xs q := by
        intro zs hz
        exact inside (List.mem_cons_of_mem _ hz)
      have first := map_distinct (combine ys) nr
        (fun u hu v hv eq => (inj ys hy u hu ys hy v hv eq).2)
      rw [List.flatMap_cons]
      refine List.nodup_append.mpr ⟨first, ih tail old, ?_⟩
      intro a ha b hb eq
      obtain ⟨u, hu, left⟩ := List.mem_map.mp ha
      obtain ⟨zs, hz, hz'⟩ := List.mem_flatMap.mp hb
      obtain ⟨v, hv, right⟩ := List.mem_map.mp hz'
      have same := (inj ys hy u hu zs (old hz) v hv (left.trans (eq.trans right.symm))).1
      exact fresh (same.symm ▸ hz)
  apply aux _ (choices_nodup nd q)
  intro ys hy
  exact hy

end ParitySubsets
end
