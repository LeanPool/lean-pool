/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

module

public import LeanPool.FiniteStateNormality.Agafonov.WeightedStateFrequencies
public import LeanPool.FiniteStateNormality.Agafonov.PostnikovaSuffix

/-! Closed recurrent components for full-support Bernoulli normal inputs. -/

@[expose] public section


namespace Agafonov
open Filter Topology
open scoped BigOperators
noncomputable section

/-- Every positive-mass word occurs in a weighted normal stream. -/
theorem IsWeightedNormal.block_occurs {b : ℕ} {α : LetterDistribution b}
    {x : ℕ → Fin b} (hx : IsWeightedNormal α x) (w : List (Fin b))
    (hw : 0 < α.wordMass w) :
    ∃ i, prefixList (fun j => x (i + j)) w.length = w := by
  obtain ⟨n, hn⟩ := count_unbounded_of_frequency_pos _ hw (hx w) 1
  obtain ⟨i, _, hi⟩ := List.countP_pos_iff.mp (show 0 < blockCount x w n by omega)
  exact ⟨i, by simpa using hi⟩

namespace Selector
variable {A Q : Type*}

/-- Every state in a finite machine reaches a closed component. -/
theorem exists_closedState_finite [Finite Q] (M : Selector A Q) (p : Q) :
    ∃ r, M.Reaches p r ∧ M.ClosedState r := by
  classical
  let := Fintype.ofFinite Q
  apply M.exists_closedState_of_cover Finset.univ.toList p
  intro r _
  simp

/-- A single finite word enters a closed component from every initial state. -/
theorem exists_closed_word_finite [Finite Q] (M : Selector A Q) :
    ∃ u : List A, ∀ p, M.ClosedState (M.run p u) := by
  classical
  let := Fintype.ofFinite Q
  obtain ⟨u, hu⟩ := M.exists_closed_word_of_list M.exists_closedState_finite Finset.univ.toList
  exact ⟨u, fun p => hu p (by simp)⟩

/-- Full support and normality force entry into a closed component, pointwise. -/
theorem weightedNormal_reaches_closedState {b : ℕ} [Finite Q]
    (M : Selector (Fin b) Q) (α : LetterDistribution b) (hα : α.FullSupport)
    {x : ℕ → Fin b} (hx : IsWeightedNormal α x) :
    ∃ n, M.ClosedState (M.run M.start (prefixList x n)) := by
  let := Fintype.ofFinite Q
  obtain ⟨u, hu⟩ := M.exists_closed_word_finite
  obtain ⟨i, hi⟩ := hx.block_occurs u (α.wordMass_pos hα u)
  refine ⟨i + u.length, ?_⟩
  rw [prefix_add, hi, run_append]
  exact hu _

/-- The same existing selector restricted to the states reachable from `root`. -/
def reachableSelector (M : Selector A Q) (root : Q) :
    Selector A {q : Q // M.Reaches root q} where
  step q a := ⟨M.step q a, q.property.trans ⟨[a], rfl⟩⟩
  keep q := M.keep q
  start := ⟨root, Reaches.refl M root⟩

@[simp] theorem reachableSelector_run (M : Selector A Q) (root : Q)
    (q : {q : Q // M.Reaches root q}) (w : List A) :
    ((M.reachableSelector root).run q w).val = M.run q.val w := by
  induction w generalizing q with
  | nil => rfl
  | cons a w ih => exact ih _

@[simp] theorem reachableSelector_select (M : Selector A Q) (root : Q)
    (q : {q : Q // M.Reaches root q}) (w : List A) :
    (M.reachableSelector root).select q w = M.select q.val w := by
  induction w generalizing q with
  | nil => rfl
  | cons a w ih =>
    change (if M.keep q.val then a :: (M.reachableSelector root).select _ w
      else (M.reachableSelector root).select _ w) = _
    rw [ih]
    rfl

/-- The reachable restriction at a closed root is strongly connected. -/
theorem reachableSelector_stronglyConnected (M : Selector A Q) {root : Q}
    (hr : M.ClosedState root) :
    ∀ q r, (M.reachableSelector root).Reaches q r := by
  intro q r
  obtain ⟨w, hw⟩ := (hr q.val q.property).trans r.property
  refine ⟨w, Subtype.ext ?_⟩
  simpa using hw

/-- Additive selected-word statistics have a fixed finite-prefix error. -/
theorem select_stat_shift_bound (M : Selector A Q) (x : ℕ → A) (s : ℕ)
    (stat : List A → ℕ) (hadd : ∀ u v, stat (u ++ v) = stat u + stat v)
    (hle : ∀ u, stat u ≤ u.length) (n : ℕ) :
    |(stat (M.select (M.run M.start (prefixList x s))
      (prefixList (fun i => x (s + i)) n)) : ℝ) -
      stat (M.select M.start (prefixList x n))| ≤ s := by
  have he : stat (M.select M.start (prefixList x s)) +
      stat (M.select (M.run M.start (prefixList x s)) (prefixList (fun i => x (s + i)) n)) =
      stat (M.select M.start (prefixList x n)) +
      stat (M.select (M.run M.start (prefixList x n)) (prefixList (fun i => x (n + i)) s)) := by
    rw [← hadd, ← select_append, ← prefix_add, Nat.add_comm s n,
      prefix_add, select_append, hadd]
  have h₁ := (hle (M.select M.start (prefixList x s))).trans
    (M.select_length_le M.start (prefixList x s))
  have h₂ := (hle (M.select (M.run M.start (prefixList x n))
    (prefixList (fun i => x (n + i)) s))).trans
    (M.select_length_le _ (prefixList (fun i => x (n + i)) s))
  simp only [prefix_length] at h₁ h₂
  have hu : stat (M.select (M.run M.start (prefixList x s))
      (prefixList (fun i => x (s + i)) n)) ≤ stat (M.select M.start (prefixList x n)) + s :=
        by omega
  have hl : stat (M.select M.start (prefixList x n)) ≤
      stat (M.select (M.run M.start (prefixList x s))
        (prefixList (fun i => x (s + i)) n)) + s := by omega
  have huR : (stat (M.select (M.run M.start (prefixList x s))
      (prefixList (fun i => x (s + i)) n)) : ℝ) ≤ stat (M.select M.start (prefixList x n)) + s :=
        by exact_mod_cast hu
  have hlR : (stat (M.select M.start (prefixList x n)) : ℝ) ≤
      stat (M.select (M.run M.start (prefixList x s))
        (prefixList (fun i => x (s + i)) n)) + s := by exact_mod_cast hl
  rw [abs_le]
  constructor <;> linarith

/-- Deleting an input prefix and restricting to its reached states preserves infinitude. -/
theorem InfiniteOutput.reachable_tail {M : Selector A Q} {x : ℕ → A}
    (hI : M.InfiniteOutput x) (s : ℕ) :
    (M.reachableSelector (M.run M.start (prefixList x s))).InfiniteOutput
      (fun i => x (s + i)) := by
  intro k
  obtain ⟨n, hn⟩ := hI (k + s)
  refine ⟨n, ?_⟩
  rw [reachableSelector_select]
  have h := M.select_stat_shift_bound x s List.length (fun _ _ => List.length_append)
    (fun _ => le_rfl) n
  have hlow := (abs_le.mp h).1
  have hnR : (k : ℝ) + s ≤ (M.select M.start (prefixList x n)).length := by exact_mod_cast hn
  have hout : (k : ℝ) ≤ (M.select (M.run M.start (prefixList x s))
      (prefixList (fun i => x (s + i)) n)).length := by linarith
  exact_mod_cast hout

end Selector
end
end Agafonov
