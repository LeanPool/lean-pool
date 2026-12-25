/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.LayerRelations.PeriodPeel

/-!
# Counting adaptive queries

A decision-tree bound for the oracle dependence of PeriodPeel.solve. Every branch covers every
answer, even when the oracle does not encode a substitution. This is a query bound,
independent of bit costs.
-/

@[expose] public section

namespace PeriodPeel

/-- A Boolean oracle that compares relations at two absolute level indices. -/
abbrev Compare := ℕ → ℕ → Bool

/-- A function of a comparison oracle can be evaluated with at most r
    adaptive queries, each at (i, j) with i ≤ T and i ≤ j ≤ i + N. -/
inductive Queries (T N : ℕ) : ℕ → (Compare → ℕ × ℕ) → Prop where
  /-- A constant answer needs no queries. -/
  | pure (r : ℕ) (a : ℕ × ℕ) : Queries T N r (fun _ => a)
  /-- One query selects a continuation for either possible answer. -/
  | step {r i j : ℕ} {k : Bool → Compare → ℕ × ℕ}
      (left : i ≤ T) (ordered : i ≤ j) (right : j ≤ i + N)
      (next : ∀ b, Queries T N r (k b)) :
      Queries T N (r + 1) (fun eqb => k (eqb i j) eqb)
  /-- An algorithm within the smaller budget also meets the larger one. -/
  | weaken {r s : ℕ} {f : Compare → ℕ × ℕ} (h : Queries T N r f) (le : r ≤ s) :
      Queries T N s f

variable {T N r : ℕ}

/-- The answer is unchanged if the comparisons agree inside the rectangle. -/
theorem Queries.congr {f : Compare → ℕ × ℕ} (tree : Queries T N r f)
    {x y : Compare} (same : ∀ i j, i ≤ T → i ≤ j → j ≤ i + N → x i j = y i j) :
    f x = f y := by
  induction tree with
  | pure => rfl
  | step left ordered right _ ih =>
    dsimp only
    rw [same _ _ left ordered right]
    exact ih _
  | weaken _ _ ih => exact ih

/-- Exhaust the current descending search, then continue with the returned
    divisor. The continuation is allowed to continue querying the oracle. -/
theorem scan_queries (k p n : ℕ) (pN : p ≤ N) (g : ℕ → Compare → ℕ × ℕ)
    (after : ∀ f, Queries T N r (g f)) :
    Queries T N (r + n) (fun eqb =>
      g (lastHit (acceptable (fun e => eqb T (T + e)) k p) n) eqb) := by
  induction n with
  | zero => exact after 0
  | succ n ih =>
    by_cases hk : n + 1 ∣ k
    · by_cases hp : n + 1 ∣ p
      · simp only [lastHit, acceptable, ite_eq_left hk, ite_eq_left hp]
        let cont (b : Bool) (eqb : Compare) :=
          g (if b then n + 1 else lastHit (acceptable (fun e => eqb T (T + e)) k p) n) eqb
        apply Queries.step (i := T) (j := T + p / (n + 1)) (k := cont) (r := r + n)
        · exact Nat.le_refl _
        · exact Nat.le_add_right _ _
        · exact Nat.add_le_add_left (Nat.le_trans (Nat.div_le_self _ _) pN) _
        · intro b
          cases b
          · exact ih
          · exact (after _).weaken (Nat.le_add_right _ _)
      · simp only [lastHit, acceptable, ite_eq_left hk, ite_eq_right hp, Bool.false_eq_true,
          ite_false]
        exact ih.weaken (by omega)
    · simp only [lastHit, acceptable, ite_eq_right hk, Bool.false_eq_true, ite_false]
      exact ih.weaken (by omega)

/-- Each earlier possible onset costs at most one further comparison. -/
theorem onset_queries (p t : ℕ) (pN : p ≤ N) (ht : t ≤ T) :
    Queries T N t (fun eqb => (onset (fun i => eqb i (i + p)) t, p)) := by
  induction t with
  | zero => exact Queries.pure _ (0, p)
  | succ t ih =>
    simp only [onset]
    let cont (b : Bool) (eqb : Compare) :=
      (if b then onset (fun i => eqb i (i + p)) t else t + 1, p)
    apply Queries.step (i := t) (j := t + p) (k := cont)
    · omega
    · exact Nat.le_add_right _ _
    · exact Nat.add_le_add_left pN _
    · intro b
      cases b
      · exact Queries.pure _ (t + 1, p)
      · exact ih (by omega)

theorem strip_queries (k p : ℕ) (pN : p ≤ N) :
    Queries T N (T + k * (k + 1) / 2) (fun eqb =>
      let d := strip (fun e => eqb T (T + e)) k p
      (onset (fun i => eqb i (i + d)) T, d)) := by
  induction k generalizing p with
  | zero =>
    simp only [strip, Nat.zero_mul, Nat.zero_div, Nat.add_zero]
    exact onset_queries p T pN (Nat.le_refl _)
  | succ k ih =>
    have count : T + (k + 1) * (k + 1 + 1) / 2 = T + k * (k + 1) / 2 + (k + 1) := by
      rw [Nat.succ_mul k, Nat.mul_succ k (k + 1)]
      omega
    rw [count]
    let cont (f : ℕ) (eqb : Compare) :=
      let d := strip (fun e => eqb T (T + e)) k (p / f)
      (onset (fun i => eqb i (i + d)) T, d)
    exact scan_queries (k + 1) p (k + 1) pN cont
      (fun f => ih (p / f) (Nat.le_trans (Nat.div_le_self _ _) pN))

/-- At most T+M(M+1)/2 comparisons suffice. No layer index is larger
    than T + M!, even for inconsistent comparison oracles. -/
theorem solve_queries (M T : ℕ) :
    Queries T M.factorial (T + M * (M + 1) / 2) (solve M T) :=
  strip_queries M M.factorial (Nat.le_refl _)

end PeriodPeel
