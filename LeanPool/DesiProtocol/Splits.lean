/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.DesiProtocol.Basic

/-!
# Dataset split decision rules

Candidate model only. Claims only what is proved here.

A split of the data into a fitting set and a holdout set only
tests anything if three protocol conditions hold: the split is
disjoint (no point is both fitted and held out), the split is
chosen before scores are seen, and the decision reads the
holdout score only. This module proves the arithmetic behind
each condition and the failure mode when it is dropped:
choosing the best split after seeing scores reports a score at
most the pre-registered split's score, with strict improvement
possible, so post-hoc split choice is biased by construction,
not by bad luck.

Applied to the declared record: eight points and six parameters
leave almost no room to split. Any split with at least seven
training points holds out at most one point; a holdout of at
least two points leaves at most six training points, zero
residual degrees of freedom for a six-parameter fit. The current
record cannot support a meaningful internal split, which is why
the protocol requires the split rule to be registered for future
data rather than improvised on the present eight points.

Declared counts are chosen-fit inputs, not derived. Sources:
DESI DR2, arXiv:2503.14738 and arXiv:2503.14739; Planck 2018,
arXiv:1807.06209; Joseph Bolle, DESI prediction note,
https://doi.org/10.5281/zenodo.24614099 (CC BY), main paper
https://doi.org/10.5281/zenodo.24525538 (CC BY); this code is
Apache-2.0. Greg D. Partin's C19 work is distinct context; no
C19 result is used here.
-/

namespace LeanPool.DesiProtocol

public section

/-- Two sets of points, as lists, are disjoint: no point is in
both. Leakage is exactly the failure of this predicate. -/
@[expose] def DisjointLists {α : Type} (a b : List α) : Prop :=
  ∀ x : α, x ∈ a → x ∉ b

theorem disjointLists_symm {α : Type} {a b : List α}
    (h : DisjointLists a b) : DisjointLists b a :=
  fun x hx hxa => h x hxa hx

theorem disjointLists_nil_left {α : Type} (b : List α) :
    DisjointLists [] b := by
  intro x hx; simp at hx

theorem disjointLists_nil_right {α : Type} (a : List α) :
    DisjointLists a [] := by
  intro x _ hx; simp at hx

/-- A leaked point destroys disjointness: if one point is in
both the training set and the holdout, the split is not a split. -/
theorem not_disjoint_of_leak {α : Type} {a b : List α} {x : α}
    (ha : x ∈ a) (hb : x ∈ b) : ¬ DisjointLists a b :=
  fun h => h x ha hb

theorem append_length {α : Type} (a b : List α) :
    (a ++ b).length = a.length + b.length := List.length_append

/-- Split counts add: training plus holdout is the whole dataset.
There is no third place for points to hide. -/
theorem split_counts_add {train holdout total : Nat}
    (h : train + holdout = total) :
    holdout = total - train := by omega

theorem split_holdout_le_total {train holdout total : Nat}
    (h : train + holdout = total) : holdout ≤ total := by omega

theorem split_train_le_total {train holdout total : Nat}
    (h : train + holdout = total) : train ≤ total := by omega

/-- MAIN. The eight-point fence: with eight declared points, a
training set of at least seven leaves a holdout of at most one,
and a holdout of at least two leaves at most six training
points, which is the declared parameter count itself, zero
residual degrees of freedom. No internal split of the current
record both fits and tests. -/
theorem eight_point_split_fence {train holdout : Nat}
    (h : train + holdout = declaredPoints) :
    (7 ≤ train → holdout ≤ 1)
      ∧ (2 ≤ holdout → train ≤ declaredParams)
      ∧ (train ≤ declaredParams → train - declaredParams = 0) := by
  have h8 : train + holdout = 8 := h
  refine ⟨fun ht => by omega, fun hh => by
      show train ≤ 6; omega, fun ht => by
      have ht6 : train ≤ 6 := ht
      show train - 6 = 0; omega⟩

theorem eight_point_no_room {train holdout : Nat}
    (h : train + holdout = declaredPoints) :
    ¬ (declaredParams + 2 ≤ train ∧ 2 ≤ holdout) := by
  have h8 : train + holdout = 8 := h
  intro hcon
  have htrain : 8 ≤ train := hcon.1
  omega

/-- Holdout fraction arithmetic: two of eight points is a
quarter of the data, and that quarter is the entire test. -/
theorem holdout_fraction_two_of_eight :
    (2 : Rat) / declaredPoints = 1 / 4 := by
  unfold declaredPoints; norm_num

/-- A decision rule that reads only the holdout score is
invariant under any change to the training score. This is the
formal content of "the holdout decides": training performance
cannot move the verdict. -/
theorem holdout_only_decision_invariant
    {verdict : Rat → Decision} {train train' holdout : Rat} :
    verdict holdout = verdict holdout
      ∧ (fun _t h => verdict h) train holdout
        = (fun _t h => verdict h) train' holdout :=
  ⟨rfl, rfl⟩

/-- Minimum of a nonempty list of scores, by folding. Used for
best-split and best-peek selection bias. -/
@[expose] def listMin : List Rat → Rat
  | [] => 0
  | [x] => x
  | x :: xs => min x (listMin xs)

theorem listMin_singleton (x : Rat) : listMin [x] = x := rfl

theorem listMin_cons (x y : Rat) (ys : List Rat) :
    listMin (x :: y :: ys) = min x (listMin (y :: ys)) := rfl

/-- The reported best score is at most every candidate score:
selecting the minimum can only flatter. -/
theorem listMin_le_of_mem {xs : List Rat} {x : Rat}
    (h : x ∈ xs) (hne : xs ≠ []) : listMin xs ≤ x := by
  induction xs with
  | nil => simp at h
  | cons y ys ih =>
    cases ys with
    | nil =>
      simp at h
      subst h; exact le_refl _
    | cons z zs =>
      rw [listMin_cons]
      simp at h
      cases h with
      | inl h => rw [← h]; exact min_le_left _ _
      | inr h =>
        have hle := ih (List.mem_cons.mpr h) (by simp)
        exact le_trans (min_le_right _ _) hle

/-- The minimum is attained: some candidate split actually
achieves the reported best score, so the bias is realizable,
not hypothetical. -/
theorem listMin_mem {xs : List Rat} (hne : xs ≠ []) :
    listMin xs ∈ xs := by
  induction xs with
  | nil => exact absurd rfl hne
  | cons y ys ih =>
    cases ys with
    | nil => simp [listMin]
    | cons z zs =>
      rw [listMin_cons]
      by_cases hle : y ≤ listMin (z :: zs)
      · rw [min_eq_left hle]; simp
      · rw [min_eq_right (le_of_not_ge hle)]
        have hmem := ih (by simp)
        simp [hmem]

/-- MAIN. Best-split selection bias: if the split is chosen
after seeing candidate holdout scores, the reported score is at
most the score of any pre-registered split among the candidates,
and strict improvement over the pre-registered split is
possible. Post-hoc split choice therefore cannot be quoted at
face value; the split must be registered before scores exist. -/
theorem best_split_selection_bias {scores : List Rat}
    {preregistered : Rat} (h : preregistered ∈ scores) :
    listMin scores ≤ preregistered
      ∧ listMin [3, 1, 2] < 3
      ∧ listMin [3, 1, 2] = 1 := by
  refine ⟨listMin_le_of_mem h (by
    intro hempty; rw [hempty] at h; simp at h), ?_, ?_⟩
  · decide
  · decide

/-- Trying more splits can only lower the reported minimum:
enlarging the candidate set is monotone flattery. -/
theorem listMin_append_le {xs ys : List Rat}
    (hx : xs ≠ []) (_hy : ys ≠ []) :
    listMin (xs ++ ys) ≤ listMin xs := by
  apply listMin_le_of_mem _ (by
    intro hempty
    cases xs with
    | nil => exact hx rfl
    | cons a as => simp at hempty)
  exact List.mem_append_left ys (listMin_mem hx)

/-- Sum of a list of rationals, for error budgets. -/
@[expose] def sumRat : List Rat → Rat
  | [] => 0
  | x :: xs => x + sumRat xs

theorem sumRat_nil : sumRat [] = 0 := rfl

theorem sumRat_cons (x : Rat) (xs : List Rat) :
    sumRat (x :: xs) = x + sumRat xs := rfl

theorem sumRat_nonneg {xs : List Rat}
    (h : ∀ x ∈ xs, 0 ≤ x) : 0 ≤ sumRat xs := by
  induction xs with
  | nil => exact le_refl 0
  | cons y ys ih =>
    rw [sumRat_cons]
    have hy := h y (by simp)
    have hys := ih (fun x hx => h x (by simp [hx]))
    linarith

/-- Multiplicity budget: if each of `k` candidate splits is
allowed error budget `eps`, the total budget across candidates
is `k * eps`. Splitting the budget in advance, `eps / k` each,
keeps the total at `eps`. The protocol must pay for every split
it tries. -/
theorem sumRat_le_length_mul {xs : List Rat} {eps : Rat}
    (h : ∀ x ∈ xs, x ≤ eps) :
    sumRat xs ≤ xs.length * eps := by
  induction xs with
  | nil => simp [sumRat]
  | cons y ys ih =>
    rw [sumRat_cons]
    have hy := h y (by simp)
    have hys := ih (fun x hx => h x (by simp [hx]))
    simp only [List.length_cons]
    push_cast
    linarith

theorem multiplicity_budget_split {k : Nat} {eps : Rat}
    (hk : 0 < k) :
    k * (eps / k) = eps := by
  field_simp

/-- Stratification cost: if every stratum must contribute at
least one holdout point, the holdout is at least as large as
the number of strata. On eight points, more than eight strata
cannot be stratified at all. -/
theorem stratified_holdout_ge_strata {counts : List Nat}
    (h : ∀ c ∈ counts, 1 ≤ c) :
    counts.length ≤ counts.sum := by
  induction counts with
  | nil => exact Nat.le_refl 0
  | cons c cs ih =>
    simp only [List.length_cons, List.sum_cons]
    have hc := h c (by simp)
    have hcs := ih (fun x hx => h x (by simp [hx]))
    omega

theorem strata_exceed_points {counts : List Nat}
    (h : ∀ c ∈ counts, 1 ≤ c)
    (hsum : counts.sum ≤ declaredPoints) :
    counts.length ≤ declaredPoints :=
  le_trans (stratified_holdout_ge_strata h) hsum

/-- A split registered after the fit is not a split rule: the
time order is part of the rule, exactly as for pinning. -/
theorem split_chosen_late_not_preregistered
    {splitTime scoreTime : Nat} (h : scoreTime ≤ splitTime) :
    ¬ pinnedBefore splitTime scoreTime :=
  not_pinnedBefore_of_le h

/-- Decision-rule completeness for splits: a split gate passes
only when disjointness, pre-registration, and holdout-only
reading all hold. Any one missing leaves the gate unknown or
failed, never passed. -/
theorem split_gate_pass_requires_all
    {disjoint preregistered holdoutOnly : Gate}
    (h : decisionOf [disjoint, preregistered, holdoutOnly]
      = .accept) :
    disjoint = .pass ∧ preregistered = .pass
      ∧ holdoutOnly = .pass := by
  have hall := decisionOf_accept_iff.mp h
  exact ⟨hall disjoint (by simp), hall preregistered (by simp),
    hall holdoutOnly (by simp)⟩

end

end LeanPool.DesiProtocol
