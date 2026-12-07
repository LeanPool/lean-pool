/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

module

public import LeanPool.FiniteStateNormality.Agafonov.PostnikovaCriterion
public import LeanPool.FiniteStateNormality.Agafonov.NivenBoundary

/-! Source-independent finite automata for literal suffix-context selection. -/

@[expose] public section


namespace Agafonov
open Filter Topology
noncomputable section

namespace Selector
variable {A Q : Type*}

/-- Suppress output during the first `m` inputs while still updating the state. -/
def warmup (m : ℕ) (M : Selector A Q) : Selector A (Fin (m + 1) × Q) where
  step rq a := (⟨rq.1.val - 1, by omega⟩, M.step rq.2 a)
  keep rq := decide (rq.1.val = 0) && M.keep rq.2
  start := (Fin.last m, M.start)

theorem warmup_select_zero (m : ℕ) (M : Selector A Q) (q : Q) (w : List A) :
    (M.warmup m).select (⟨0, by omega⟩, q) w = M.select q w := by
  induction w generalizing q with
  | nil => rfl
  | cons a w ih =>
    change (if M.keep q then a :: (M.warmup m).select (⟨0, by omega⟩, M.step q a) w
      else (M.warmup m).select (⟨0, by omega⟩, M.step q a) w) =
      (if M.keep q then a :: M.select (M.step q a) w else M.select (M.step q a) w)
    rw [ih]

/-- Exact warmup boundary: the skipped word changes the register but emits nothing. -/
theorem warmup_select_consume (m : ℕ) (M : Selector A Q) (q : Q)
    (r : Fin (m + 1)) (v w : List A) (hv : v.length = r.val) :
    (M.warmup m).select (r, q) (v ++ w) = M.select (M.run q v) w := by
  induction v generalizing q r with
  | nil =>
    have hr : r = ⟨0, by omega⟩ := Fin.ext (by simpa using hv.symm)
    rw [hr]
    simpa using warmup_select_zero m M q w
  | cons a v ih =>
    have hr : r.val ≠ 0 := by simp only [List.length_cons] at hv; omega
    simp only [List.cons_append, select, warmup, hr, decide_false, Bool.false_and,
      Bool.false_eq_true, ↓reduceIte, run]
    apply ih
    change v.length = r.val - 1
    simp only [List.length_cons] at hv
    omega

theorem warmup_select_short (m : ℕ) (M : Selector A Q) (q : Q)
    (r : Fin (m + 1)) (v : List A) (hv : v.length ≤ r.val) :
    (M.warmup m).select (r, q) v = [] := by
  induction v generalizing q r with
  | nil => rfl
  | cons a v ih =>
    have hr : r.val ≠ 0 := by simp only [List.length_cons] at hv; omega
    simp only [select, warmup, hr, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    apply ih
    change v.length ≤ r.val - 1
    simp only [List.length_cons] at hv
    omega

end Selector

/-- Reading `m` letters flushes all arbitrary initial register contents. -/
theorem contextSelector_flush {b m : ℕ} (u v₀ v : Fin m → Fin b)
    (x : ℕ → Fin b) :
    (contextSelector u v₀).run v (prefixList x m) = memoryWindow x m := by
  let z : ℕ → Fin b := fun i => if h : i < m then v ⟨i, h⟩ else x (i - m)
  have hz : memoryWindow z m = v := by
    funext i
    simp [memoryWindow, z, i.isLt]
  have ht : (fun i => z (m + i)) = x := by
    funext i
    simp [z, show ¬ m + i < m by omega]
  have h := contextSelector_run u v₀ z m
  rw [hz, ht] at h
  exact h

/-- A single finite automaton, independent of the input stream, selecting exactly after context
  `u`. -/
def suffixSelector {b m : ℕ} (u : Fin m → Fin b) :
    Selector (Fin b) (Fin (m + 1) × (Fin m → Fin b)) :=
  (contextSelector u u).warmup m

/-- At input length `m+n`, the literal suffix selector agrees with the initialized register. -/
theorem suffixSelector_select_add {b m : ℕ} (u : Fin m → Fin b)
    (x : ℕ → Fin b) (n : ℕ) :
    (suffixSelector u).select (suffixSelector u).start (prefixList x (m + n)) =
      (contextSelector u u).select (memoryWindow x m) (prefixList (fun i => x (m + i)) n) := by
  rw [prefix_add]
  change ((contextSelector u u).warmup m).select (Fin.last m, u) _ = _
  rw [Selector.warmup_select_consume m (contextSelector u u) u (Fin.last m)
    (prefixList x m) _ (by simp), contextSelector_flush]

/-- All cutoffs, including the initial boundary, use exactly `n-m` candidate contexts. -/
theorem suffixSelector_select_prefix {b m : ℕ} (u : Fin m → Fin b)
    (x : ℕ → Fin b) (n : ℕ) :
    (suffixSelector u).select (suffixSelector u).start (prefixList x n) =
      (contextSelector u u).select (memoryWindow x m)
        (prefixList (fun i => x (m + i)) (n - m)) := by
  by_cases hn : m ≤ n
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
    simpa using suffixSelector_select_add u x d
  · have hnm : n - m = 0 := by omega
    rw [hnm]
    simp only [prefix_zero, Selector.select_nil]
    exact Selector.warmup_select_short m (contextSelector u u) u (Fin.last m)
      (prefixList x n) (by simp; omega)

@[simp] theorem contextSelector_start {b m : ℕ} (u v : Fin m → Fin b) :
    (contextSelector u v).start = v := rfl

/-- The register test is literally the suffix test on the pre-read input prefix. -/
theorem memoryWindow_eq_iff_suffix {b m : ℕ} (u : Fin m → Fin b)
    (x : ℕ → Fin b) (n : ℕ) :
    memoryWindow (fun i => x (n + i)) m = u ↔
      (List.ofFn u).IsSuffix (prefixList x (n + m)) := by
  rw [prefix_add]
  constructor
  · intro h
    refine ⟨prefixList x n, ?_⟩
    have he : prefixList (fun i => x (n + i)) m = List.ofFn u := congrArg List.ofFn h
    rw [he]
  · intro h
    have ht := List.suffix_append (prefixList x n) (prefixList (fun i => x (n + i)) m)
    have hr := List.suffix_of_suffix_length_le h ht (by simp)
    have he := hr.eq_of_length (by simp)
    exact List.ofFn_injective he.symm

/-- Changing the unused initial-state field does not change a context run started at `q`. -/
theorem contextSelector_select_start {b m : ℕ} (u v₀ v₁ q : Fin m → Fin b)
    (w : List (Fin b)) :
    (contextSelector u v₀).select q w = (contextSelector u v₁).select q w := by
  induction w generalizing q with
  | nil => rfl
  | cons a w ih =>
    change (if decide (q = u) then a :: (contextSelector u v₀).select (contextStep q a) w
      else (contextSelector u v₀).select (contextStep q a) w) =
      (if decide (q = u) then a :: (contextSelector u v₁).select (contextStep q a) w
      else (contextSelector u v₁).select (contextStep q a) w)
    rw [ih]

/-- Literal suffix selection and the initialized-register output relation are identical. -/
theorem suffixSelector_produces_iff {b m : ℕ} (u : Fin m → Fin b)
    (x y : ℕ → Fin b) : (suffixSelector u).Produces x y ↔ ContextProduces u x y := by
  constructor
  · intro h n
    change (contextSelector u (memoryWindow x m)).select (memoryWindow x m) _ = _
    have hn := h (m + n)
    simpa only [suffixSelector_select_add, contextSelector_start,
      contextSelector_select_start u u (memoryWindow x m)] using hn
  · intro h n
    simpa only [suffixSelector_select_prefix, contextSelector_start,
      contextSelector_select_start u u (memoryWindow x m)] using h (n - m)

/-- Infinitude is unchanged by the exact warmup boundary. -/
theorem suffixSelector_infinite_iff {b m : ℕ} (u : Fin m → Fin b)
    (x : ℕ → Fin b) : (suffixSelector u).InfiniteOutput x ↔ ContextInfinite u x := by
  constructor
  · intro h k
    obtain ⟨n, hn⟩ := h k
    exact ⟨n - m, by simpa only [suffixSelector_select_prefix, contextSelector_start,
      contextSelector_select_start u u (memoryWindow x m)] using hn⟩
  · intro h k
    obtain ⟨n, hn⟩ := h k
    exact ⟨m + n, by simpa only [suffixSelector_select_add, contextSelector_start,
      contextSelector_select_start u u (memoryWindow x m)] using hn⟩

/-- The input-prefix denominator counts contexts with a following selected letter already read. -/
theorem suffixSelector_length {b m : ℕ} (u : Fin m → Fin b)
    (x : ℕ → Fin b) (n : ℕ) :
    ((suffixSelector u).select (suffixSelector u).start (prefixList x n)).length =
      blockCount x (List.ofFn u) (n - m) := by
  rw [suffixSelector_select_prefix, contextSelector_length]

theorem suffixSelector_count {b m : ℕ} (u : Fin m → Fin b)
    (x : ℕ → Fin b) (a : Fin b) (n : ℕ) :
    ((suffixSelector u).select (suffixSelector u).start (prefixList x n)).count a =
      blockCount x (List.ofFn u ++ [a]) (n - m) := by
  rw [suffixSelector_select_prefix, contextSelector_count]

/-- The boundary difference from `n` sliding starts is at most the memory length. -/
theorem suffixSelector_length_boundary {b m : ℕ} (u : Fin m → Fin b)
    (x : ℕ → Fin b) (n : ℕ) :
    |(((suffixSelector u).select (suffixSelector u).start (prefixList x n)).length : ℝ) -
      blockCount x (List.ofFn u) n| ≤ m := by
  rw [suffixSelector_length]
  obtain ⟨hl, hu⟩ := blockCount_gap x (List.ofFn u) (Nat.sub_le n m)
  have hu' : blockCount x (List.ofFn u) n ≤ blockCount x (List.ofFn u) (n - m) + m := by omega
  have hlR : (blockCount x (List.ofFn u) (n - m) : ℝ) ≤ blockCount x (List.ofFn u) n :=
    by exact_mod_cast hl
  have huR : (blockCount x (List.ofFn u) n : ℝ) ≤ blockCount x (List.ofFn u) (n - m) + m :=
    by exact_mod_cast hu'
  rw [abs_of_nonpos (sub_nonpos.mpr hlR)]
  linarith

/-- Every context has its exact product mass as the input-time selection density. -/
theorem IsWeightedNormal.suffix_density {b m : ℕ} {α : LetterDistribution b}
    {x : ℕ → Fin b} (hx : IsWeightedNormal α x) (u : Fin m → Fin b) :
    Tendsto (fun n : ℕ =>
      (((suffixSelector u).select (suffixSelector u).start (prefixList x n)).length : ℝ) / n)
      atTop (𝓝 (α.wordMass (List.ofFn u))) :=
  frequency_tendsto_of_bounded_difference _ _ _ _ (suffixSelector_length_boundary u x) (hx _)

/-- A positive-mass context is selected infinitely often on every normal input. -/
theorem IsWeightedNormal.suffix_infinite {b m : ℕ} {α : LetterDistribution b}
    {x : ℕ → Fin b} (hx : IsWeightedNormal α x) (u : Fin m → Fin b)
    (hu : 0 < α.wordMass (List.ofFn u)) : (suffixSelector u).InfiniteOutput x :=
  (suffixSelector_infinite_iff u x).mpr (hx.contextInfinite u hu)

/-- Every produced output after a positive-mass suffix context has the required letter
  frequencies. -/
theorem IsWeightedNormal.suffix_simply {b m : ℕ} {α : LetterDistribution b}
    {x y : ℕ → Fin b} (hx : IsWeightedNormal α x) (u : Fin m → Fin b)
    (hu : 0 < α.wordMass (List.ofFn u)) (hy : (suffixSelector u).Produces x y) :
    IsSimplyWeightedNormal α y :=
  hx.context_simply u hu ((suffixSelector_produces_iff u x y).mp hy)

/-- Full-support Postnikova criterion expressed entirely with fixed finite-state selectors. -/
theorem postnikova_suffix_iff {b : ℕ} (α : LetterDistribution b) (hα : α.FullSupport)
    (x : ℕ → Fin b) :
    IsWeightedNormal α x ↔ IsSimplyWeightedNormal α x ∧
      ∀ m : ℕ, 0 < m → ∀ u : Fin m → Fin b, (suffixSelector u).InfiniteOutput x →
        ∀ y : ℕ → Fin b, (suffixSelector u).Produces x y → IsSimplyWeightedNormal α y := by
  simpa only [suffixSelector_infinite_iff, suffixSelector_produces_iff] using postnikova_iff α hα x

/-- The literal-selector positive-context criterion requires no full support. -/
theorem postnikova_positive_suffix_iff {b : ℕ} (α : LetterDistribution b) (x : ℕ → Fin b) :
    IsWeightedNormal α x ↔ IsSimplyWeightedNormal α x ∧
      ∀ m : ℕ, 0 < m → ∀ u : Fin m → Fin b, 0 < α.wordMass (List.ofFn u) →
        (suffixSelector u).InfiniteOutput x → ∀ y : ℕ → Fin b,
          (suffixSelector u).Produces x y → IsSimplyWeightedNormal α y := by
  simpa only [suffixSelector_infinite_iff, suffixSelector_produces_iff] using
    postnikova_positive_context_iff α x

/-- All infinite suffix outputs being simply normal implies normality, with no support premise. -/
theorem weightedNormal_of_suffix_collective {b : ℕ} {α : LetterDistribution b}
    {x : ℕ → Fin b} (hs : IsSimplyWeightedNormal α x)
    (hc : ∀ m : ℕ, 0 < m → ∀ u : Fin m → Fin b, (suffixSelector u).InfiniteOutput x →
      ∀ y : ℕ → Fin b, (suffixSelector u).Produces x y → IsSimplyWeightedNormal α y) :
    IsWeightedNormal α x := by
  apply weightedNormal_of_context_collective hs
  simpa only [suffixSelector_infinite_iff, suffixSelector_produces_iff] using hc

end
end Agafonov
