/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

module

public import LeanPool.FiniteStateNormality.DoobSelection.Measure

/-!
# Partial
-/

@[expose] public section
noncomputable section
namespace DoobSelection
open MeasureTheory Set
open scoped BigOperators ENNReal
variable {α : Type*} {Q : Type*}

/-- A total representative used only to define the measurable partial pushforward.
Outside the true domain it returns the chosen constant default stream. -/
def totalOutput (M : Selector α Q) (a : α) (x : ℕ → α) : ℕ → α := by
  classical
  exact if h : M.InfiniteOutput x then Classical.choose h.exists_produces else fun _ => a

theorem totalOutput_produces
    (M : Selector α Q) (a : α) {x : ℕ → α}
    (h : M.InfiniteOutput x) : M.Produces x (totalOutput M a x) := by
  simpa only [totalOutput, dite_eq_left h] using Classical.choose_spec h.exists_produces

theorem produces_getElem?
    (M : Selector α Q) {x y : ℕ → α} (h : M.Produces x y)
    (n k : ℕ) (hk : k < (M.select M.start (prefixList x n)).length) :
    (M.select M.start (prefixList x n))[k]? = some (y k) := by
  rw [h n]
  simp only [prefixList] at hk
  simp [prefixList, hk]

section PartialLaw

theorem totalOutput_eq_iff (M : Selector α Q) (a : α) {x : ℕ → α}
    (h : M.InfiniteOutput x) (k : ℕ) (b : α) :
    totalOutput M a x k = b ↔ ∃ n, (M.select M.start (prefixList x n))[k]? = some b := by
  classical
  constructor
  · intro he
    obtain ⟨n, hn⟩ := h (k + 1)
    exact ⟨n, (produces_getElem? M (totalOutput_produces M a h) n k (by omega)).trans
      (congrArg some he)⟩
  · rintro ⟨n, hn⟩
    obtain ⟨hk, _⟩ := List.getElem?_eq_some_iff.mp hn
    exact Option.some.inj ((produces_getElem? M (totalOutput_produces M a h) n k hk).symm.trans hn)

variable [Finite α] [MeasurableSpace α] [MeasurableSingletonClass α]

/-- Measurability is proved from countable finite-history witnesses, not assumed. -/
theorem measurable_totalOutput (M : Selector α Q) (a : α) : Measurable (totalOutput M a) := by
  classical
  apply measurable_pi_iff.mpr
  intro k
  apply measurable_to_countable'
  intro b
  have he : (fun x => totalOutput M a x k) ⁻¹' {b} =
      ({x | M.InfiniteOutput x} ∩ ⋃ n, {x | (M.select M.start (prefixList x n))[k]? = some b}) ∪
      ({x | ¬ M.InfiniteOutput x} ∩ {x | a = b}) := by
    ext x
    by_cases hx : M.InfiniteOutput x
    · simp only [mem_preimage, mem_singleton_iff, mem_union, mem_inter_iff, Set.mem_ofPred_eq,
        hx, not_true_eq_false, false_and, or_false, true_and, mem_iUnion]
      exact totalOutput_eq_iff M a hx k b
    · simp [totalOutput, hx]
  rw [he]
  apply MeasurableSet.union
  · apply (measurableSet_infiniteOutput M).inter
    apply MeasurableSet.iUnion
    intro n
    exact (measurable_historyFunction n (fun w => (M.select M.start w)[k]? = some b)).setOf
  · exact (measurableSet_infiniteOutput M).compl.inter (MeasurableSet.const _)

/-- The output measure of the genuine partial map. Undefined inputs contribute
zero mass, regardless of the auxiliary default letter. -/
def partialLaw (μ : Measure α) (M : Selector α Q) (a : α) : Measure (ℕ → α) :=
  ((bernoulli μ).restrict {x | M.InfiniteOutput x}).map (totalOutput M a)

theorem partialLaw_apply (μ : Measure α) (M : Selector α Q) (a : α)
    {s : Set (ℕ → α)} (hs : MeasurableSet s) :
    partialLaw μ M a s = bernoulli μ ((totalOutput M a ⁻¹' s) ∩ {x | M.InfiniteOutput x}) := by
  classical
  rw [partialLaw, Measure.map_apply (measurable_totalOutput M a) hs,
    Measure.restrict_apply ((measurable_totalOutput M a) hs)]

/-- Changing the arbitrary totalization outside the true domain changes no
partial pushforward. -/
theorem partialLaw_default_independent (μ : Measure α) (M : Selector α Q) (a b : α) :
    partialLaw μ M a = partialLaw μ M b := by
  classical
  apply Measure.ext
  intro s hs
  rw [partialLaw_apply μ M a hs, partialLaw_apply μ M b hs]
  congr 1
  ext x
  by_cases hx : M.InfiniteOutput x
  · simp [totalOutput, hx]
  · simp [hx]

/-- The partial law has exactly the mass of the infinite-output domain. -/
theorem partialLaw_univ (μ : Measure α) (M : Selector α Q) (a : α) :
    partialLaw μ M a univ = bernoulli μ {x | M.InfiniteOutput x} := by
  classical
  rw [partialLaw_apply μ M a MeasurableSet.univ]
  simp

instance partialLaw_isFinite (μ : Measure α) [IsProbabilityMeasure μ]
    (M : Selector α Q) (a : α) : IsFiniteMeasure (partialLaw μ M a) := by
  unfold partialLaw
  infer_instance

end PartialLaw

theorem prefixList_isPrefix
    (x : ℕ → α) {n m : ℕ} (h : n ≤ m) :
    (prefixList x n).IsPrefix (prefixList x m) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [prefix_add]
  exact List.prefix_append _ _

/-- Cylinder bound for the genuine partial pushforward, including selectors
which terminate on a positive-measure set. -/
theorem partialLaw_atom_le [Finite α]
    [MeasurableSpace α] [MeasurableSingletonClass α] (μ : Measure α) [IsProbabilityMeasure μ]
    (M : Selector α Q) (a : α) (n : ℕ) (w : Fin n → α) :
    partialLaw μ M a (atom n w) ≤ bernoulli μ (atom n w) := by
  classical
  rw [partialLaw_apply μ M a (measurableSet_atom n w), bernoulli_atom]
  apply le_trans (measure_mono (t := ⋃ m, prefixEvent M M.start m (List.ofFn w)) ?_)
    (measure_eventually_prefix_le μ M M.start (List.ofFn w))
  intro x hx
  obtain ⟨m, hm⟩ := hx.2 n
  apply mem_iUnion.mpr
  refine ⟨m, ?_⟩
  change (List.ofFn w).IsPrefix (M.select M.start (prefixList x m))
  rw [totalOutput_produces M a hx.2 m]
  have hw : prefixList (totalOutput M a x) n = List.ofFn w :=
    congrArg List.ofFn hx.1
  rw [← hw]
  exact prefixList_isPrefix _ hm

end DoobSelection
end
