/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

module

public import LeanPool.FiniteStateNormality.Agafonov.WeightedNormality
public import LeanPool.FiniteStateNormality.Agafonov.ContextGambler
public import LeanPool.FiniteStateNormality.Agafonov.OutputTimes
public import LeanPool.FiniteStateNormality.Agafonov.Counting

/-!
# Postnikova's fixed-context selection counts

The register is initialized with the first `m` symbols and then reads the tail
starting at `m`.  No symbol before position `m` is eligible for an `m`-letter
suffix context.  All decisions are made before reading the selected letter.
-/

@[expose] public section


namespace Agafonov
open Filter Topology
noncomputable section

/-- Simple Bernoulli normality uses the existing singleton block counts. -/
def IsSimplyWeightedNormal {b : ℕ} (α : LetterDistribution b) (x : ℕ → Fin b) : Prop :=
  ∀ a, Tendsto (fun n : ℕ => (blockCount x [a] n : ℝ) / n) atTop (𝓝 (α.prob a))

theorem IsWeightedNormal.simply {b : ℕ} {α : LetterDistribution b}
    {x : ℕ → Fin b} (hx : IsWeightedNormal α x) : IsSimplyWeightedNormal α x := by
  intro a
  simpa using hx [a]

/-- Finite shift-register selector, initialized with a specified context. -/
def contextSelector {b m : ℕ} (u v₀ : Fin m → Fin b) :
    Selector (Fin b) (Fin m → Fin b) where
  step := contextStep
  keep v := decide (v = u)
  start := v₀

/-- Exact suffix-context output on the tail after the initial memory window. -/
def ContextProduces {b m : ℕ} (u : Fin m → Fin b) (x y : ℕ → Fin b) : Prop :=
  (contextSelector u (memoryWindow x m)).Produces (fun i => x (m + i)) y

/-- Whether the specified context occurs infinitely often in the stream. -/
def ContextInfinite {b m : ℕ} (u : Fin m → Fin b) (x : ℕ → Fin b) : Prop :=
  (contextSelector u (memoryWindow x m)).InfiniteOutput (fun i => x (m + i))

/-- The register before reading `x (m+n)` is exactly the preceding window. -/
theorem contextSelector_run {b m : ℕ} (u v₀ : Fin m → Fin b)
    (x : ℕ → Fin b) (n : ℕ) :
    (contextSelector u v₀).run (memoryWindow x m)
      (prefixList (fun i => x (m + i)) n) = memoryWindow (fun i => x (n + i)) m := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [prefixList_succ, Selector.run]
    change (contextSelector u v₀).run (contextStep (memoryWindow x m) (x m)) _ = _
    rw [contextStep_memoryWindow]
    simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using ih (fun i => x (i + 1))

/-- The selected denominator counts contexts, with exactly `n` candidate starts. -/
theorem contextSelector_length {b m : ℕ} (u v₀ : Fin m → Fin b)
    (x : ℕ → Fin b) (n : ℕ) :
    ((contextSelector u v₀).select (memoryWindow x m)
      (prefixList (fun i => x (m + i)) n)).length = blockCount x (List.ofFn u) n := by
  induction n generalizing x with
  | zero => simp [blockCount]
  | succ n ih =>
    rw [prefixList_succ, Selector.select]
    simp only [contextSelector, Nat.add_zero, contextStep_memoryWindow]
    have hi := ih (fun i => x (i + 1))
    simp only [contextSelector, Nat.add_assoc] at hi
    have hc : prefixList x m = List.ofFn u ↔ memoryWindow x m = u := List.ofFn_inj
    rw [blockCount_succ_head]
    simp only [List.length_ofFn]
    by_cases h : memoryWindow x m = u <;> simp [-prefixList_succ, h, hc, hi, Nat.add_comm]

/-- The selected numerator counts the context followed by the selected letter. -/
theorem contextSelector_count {b m : ℕ} (u v₀ : Fin m → Fin b)
    (x : ℕ → Fin b) (a : Fin b) (n : ℕ) :
    ((contextSelector u v₀).select (memoryWindow x m)
      (prefixList (fun i => x (m + i)) n)).count a = blockCount x (List.ofFn u ++ [a]) n := by
  induction n generalizing x with
  | zero => simp [blockCount]
  | succ n ih =>
    rw [prefixList_succ, Selector.select]
    simp only [contextSelector, Nat.add_zero, contextStep_memoryWindow]
    have hi := ih (fun i => x (i + 1))
    simp only [contextSelector, Nat.add_assoc] at hi
    have hw := prefix_append_symbol_iff x m u a
    rw [blockCount_succ_head]
    simp only [List.length_append, List.length_ofFn, List.length_singleton]
    by_cases h : memoryWindow x m = u <;> by_cases ha : x m = a <;>
      simp [-prefixList_succ, h, ha, hw, hi, Nat.add_comm]

/-- Single-letter block counts are exactly counts in the finite prefix. -/
theorem blockCount_singleton_eq_count {b : ℕ} (x : ℕ → Fin b) (a : Fin b) (n : ℕ) :
    blockCount x [a] n = (prefixList x n).count a := by
  induction n generalizing x with
  | zero => simp [blockCount]
  | succ n ih =>
    rw [blockCount_succ_head, prefixList_succ, ih]
    simp [prefixList, Nat.add_comm, List.count_cons]

/-- The extension count can never exceed the context count, including zero-mass contexts. -/
theorem blockCount_extension_le {b : ℕ} (x : ℕ → Fin b) (w : List (Fin b))
    (a : Fin b) (n : ℕ) : blockCount x (w ++ [a]) n ≤ blockCount x w n := by
  let u : Fin w.length → Fin b := fun i => w[i]
  have hu : List.ofFn u = w := List.ofFn_getElem
  rw [← hu, ← contextSelector_count u u, ← contextSelector_length u u]
  exact List.count_le_length

namespace Selector
variable {b : ℕ} {Q : Type*} {α : LetterDistribution b}

/-- Exact change from input-time selected counts to output-time frequencies. -/
theorem simplyWeightedNormal_iff_selected_frequency (M : Selector (Fin b) Q)
    {x y : ℕ → Fin b} (hI : M.InfiniteOutput x) (hy : M.Produces x y) :
    IsSimplyWeightedNormal α y ↔ ∀ a,
      Tendsto (fun n : ℕ =>
        (((M.select M.start (prefixList x n)).count a : ℕ) : ℝ) /
          (M.select M.start (prefixList x n)).length) atTop (𝓝 (α.prob a)) := by
  have he (a : Fin b) (n : ℕ) :
      (M.select M.start (prefixList x n)).count a =
        blockCount y [a] (M.select M.start (prefixList x n)).length := by
    rw [blockCount_singleton_eq_count, ← hy n]
  constructor
  · intro hs a
    have ht : Tendsto (fun n => (M.select M.start (prefixList x n)).length) atTop atTop := by
      apply tendsto_atTop.mpr
      intro k
      obtain ⟨N, hN⟩ := hI k
      exact eventually_atTop.mpr ⟨N, fun n hn =>
        le_trans hN (M.select_prefix_length_mono M.start x hn)⟩
    simpa only [Function.comp_def, ← he] using (hs a).comp ht
  · intro hs a
    apply Metric.tendsto_atTop.mpr
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (hs a) ε hε
    refine ⟨N, fun k hk => ?_⟩
    obtain ⟨n, hn⟩ := hI.exists_exact_length k
    have hkn : k ≤ n := by
      have h := M.select_length_le M.start (prefixList x n)
      simpa [hn] using h
    have h := hN n (le_trans hk hkn)
    simpa only [he a n, hn] using h

end Selector
end
end Agafonov
