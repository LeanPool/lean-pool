/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

module

public import LeanPool.FiniteStateNormality.DoobSelection.Finite
public import LeanPool.FiniteStateNormality.DoobSelection.StreamExistence
public import Mathlib.Probability.ProductMeasure

/-!
# Measure
-/

@[expose] public section
noncomputable section
namespace DoobSelection
open MeasureTheory Set
open scoped BigOperators ENNReal
variable {α : Type*} {Q : Type*}

section Bernoulli
variable [MeasurableSpace α]

/-- The iid Bernoulli measure, with no full-support requirement. -/
def bernoulli (μ : Measure α) : Measure (ℕ → α) := Measure.infinitePi (fun _ => μ)

instance bernoulli_isProbability (μ : Measure α) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (bernoulli μ) := by unfold bernoulli; infer_instance

end Bernoulli

/-- A finite-coordinate prefix, indexed without a default letter. -/
def prefixVector (n : ℕ) (x : ℕ → α) : Fin n → α := fun i => x i

theorem measurable_prefixVector
    [MeasurableSpace α]
    (n : ℕ) : Measurable (prefixVector (α := α) n) := by
  exact Measurable.of_eval (fun i => measurable_pi_apply (i : ℕ))

/-- An exact input prefix cylinder. -/
def atom (n : ℕ) (w : Fin n → α) : Set (ℕ → α) := prefixVector n ⁻¹' {w}

theorem measurableSet_atom
    [MeasurableSpace α] [MeasurableSingletonClass α]
    (n : ℕ) (w : Fin n → α) : MeasurableSet (atom n w) :=
  measurable_prefixVector n (measurableSet_singleton w)

theorem bernoulli_atom
    [MeasurableSpace α] [MeasurableSingletonClass α] (μ : Measure α) [IsProbabilityMeasure μ]
    (n : ℕ) (w : Fin n → α) :
    bernoulli μ (atom n w) = wordMass (fun a => μ {a}) (List.ofFn w) := by
  let t : ℕ → Set α := fun i => if h : i < n then {w ⟨i,h⟩} else univ
  have he : atom n w = Set.pi (Finset.range n : Set ℕ) t := by
    ext x
    simp only [atom, mem_preimage, mem_singleton_iff, mem_pi, Finset.mem_coe,
      Finset.mem_range]
    constructor
    · intro hx i hi
      have hx' := congrFun hx ⟨i, hi⟩
      simpa [t, hi, prefixVector] using hx'
    · intro hx
      funext i
      simpa [t, i.isLt, prefixVector] using hx i i.isLt
  rw [he, bernoulli, Measure.infinitePi_pi _ (fun i hi => by
    dsimp [t]; split_ifs <;> measurability)]
  simp only [wordMass, List.map_ofFn, List.prod_ofFn]
  rw [Finset.prod_fin_eq_prod_range]
  apply Finset.prod_congr rfl
  intro i hi
  simp [t, Finset.mem_range.mp hi]

/-- All finite input-history tests are measurable, even for arbitrary state types. -/
theorem measurable_historyFunction [Finite α]
    [MeasurableSpace α] [MeasurableSingletonClass α] {β : Type*} [MeasurableSpace β]
    (n : ℕ) (f : List α → β) : Measurable (fun x : ℕ → α => f (prefixList x n)) := by
  exact (measurable_of_finite (fun w : Fin n → α => f (List.ofFn w))).comp
    (measurable_prefixVector n)

/-- Finite-horizon event that the selected output begins with the requested word. -/
def prefixEvent (M : Selector α Q) (q : Q) (n : ℕ) (v : List α) : Set (ℕ → α) :=
  {x | v.IsPrefix (M.select q (prefixList x n))}

/-- Once a prefix has been output, extending the input cannot retract it. -/
theorem prefixEvent_mono
    (M : Selector α Q) (q : Q) (v : List α) :
    Monotone (fun n => prefixEvent M q n v) := by
  intro n m h x hx
  exact hx.trans (M.select_prefix_mono q x h)

section PrefixMeasurability
variable [Finite α] [MeasurableSpace α] [MeasurableSingletonClass α]

theorem measurableSet_prefixEvent (M : Selector α Q) (q : Q) (n : ℕ) (v : List α) :
    MeasurableSet (prefixEvent M q n v) := by
  classical
  let f : (Fin n → α) → Bool := fun w => decide (v.IsPrefix (M.select q (List.ofFn w)))
  have hm := (measurable_of_finite f).comp (measurable_prefixVector n)
  have he : prefixEvent M q n v = (f ∘ prefixVector n) ⁻¹' {true} := by
    ext x
    simp only [prefixEvent, Set.mem_ofPred_eq, mem_preimage, mem_singleton_iff,
      Function.comp_apply, f, decide_eq_true_eq]
    rfl
  rw [he]
  exact hm (measurableSet_singleton true)

/-- The literal infinite-output domain is measurable. -/
theorem measurableSet_infiniteOutput (M : Selector α Q) : MeasurableSet {x | M.InfiniteOutput
  x} := by
  have he : {x | M.InfiniteOutput x} =
      ⋂ k : ℕ, ⋃ n : ℕ, {x | k ≤ (M.select M.start (prefixList x n)).length} := by
    ext x; simp [Selector.InfiniteOutput]
  rw [he]
  apply MeasurableSet.iInter; intro k
  apply MeasurableSet.iUnion; intro n
  exact (measurable_historyFunction n (fun w => (M.select M.start w).length))
    (Set.to_countable {l : ℕ | k ≤ l}).measurableSet

end PrefixMeasurability

section PrefixMeasure
variable [Fintype α] [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]

/-- The finite-tree calculation equals the actual product-measure event. -/
theorem bernoulli_prefixEvent (μ : Measure α) [IsProbabilityMeasure μ]
    (M : Selector α Q) (q : Q) (n : ℕ) (v : List α) :
    bernoulli μ (prefixEvent M q n v) =
      selectedPrefixMass (fun a => μ {a}) M q n v := by
  let s : Finset (Fin n → α) := Finset.univ.filter
    (fun w => v.IsPrefix (M.select q (List.ofFn w)))
  have he : prefixEvent M q n v = prefixVector n ⁻¹' (s : Set (Fin n → α)) := by
    ext x
    simp only [prefixEvent, Set.mem_ofPred_eq, mem_preimage, Finset.mem_coe, s,
      Finset.mem_filter, Finset.mem_univ, true_and]
    rfl
  rw [he, ← sum_measure_preimage_singleton s (fun w _ => measurableSet_atom n w)]
  change (∑ w ∈ s, bernoulli μ (atom n w)) = _
  simp_rw [bernoulli_atom]
  rw [selectedPrefixMass, wordExpect_eq_sum]
  simp [s, Finset.sum_filter]

end PrefixMeasure

theorem sum_letterMass [Fintype α]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    (μ : Measure α) [IsProbabilityMeasure μ] : ∑ a, μ {a} = 1 := by
  rw [sum_measure_singleton]
  simp

section CylinderBounds
variable [Finite α] [MeasurableSpace α] [MeasurableSingletonClass α]

/-- Finite-cylinder measure control, the weighted estimate used by the sources. -/
theorem measure_prefixEvent_le (μ : Measure α) [IsProbabilityMeasure μ]
    (M : Selector α Q) (q : Q) (n : ℕ) (v : List α) :
    bernoulli μ (prefixEvent M q n v) ≤ wordMass (fun a => μ {a}) v := by
  classical
  let := Fintype.ofFinite α
  rw [bernoulli_prefixEvent]
  exact selectedPrefixMass_le _ (sum_letterMass μ) M q n v

/-- The same cylinder bound holds when there is no finite input deadline. -/
theorem measure_eventually_prefix_le (μ : Measure α) [IsProbabilityMeasure μ]
    (M : Selector α Q) (q : Q) (v : List α) :
    bernoulli μ (⋃ n, prefixEvent M q n v) ≤ wordMass (fun a => μ {a}) v := by
  rw [(prefixEvent_mono M q v).measure_iUnion]
  exact iSup_le (fun n => measure_prefixEvent_le μ M q n v)

end CylinderBounds

end DoobSelection
end
