/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C173.C173MomentAlgebra
public import LeanPool.C173.C173ObservedWords
public import Mathlib.Probability.Independence.Basic
import Mathlib.Tactic.FunProp

/-!
# The physical weighted generator for the C173 observation words

The past weight is a finite product of readout powers, including the last
preceding state. Its moments and filtration measurability allow the actual
weighted right derivative to be used for every finite list of gaps.
-/

@[expose] public section

open MeasureTheory MvPolynomial ProbabilityTheory Set
open C173CollectiveCommutator
open scoped BigOperators

namespace C173.ObservedWords

variable {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]

/-- The `n + 1` preceding observation times, including the full prefix sum. -/
def prefixTime (ts : List ℝ) (i : Fin (ts.length + 1)) : ℝ := (ts.take i.val).sum

@[simp] theorem prefixTime_last (ts : List ℝ) : prefixTime ts (Fin.last ts.length) = ts.sum := by
  simp only [prefixTime, Fin.val_last, List.take_length]

/-- The vector of observations from which the weight of a gap is computed. -/
def prefixReadouts (X : ℝ → Ω → ι → ℝ) (ts : List ℝ) (w : Ω) : Fin (ts.length + 1) → ℝ :=
  fun i ↦ scalarReadout (X (prefixTime ts i) w)

/-- The common continuous function of the finite observation vector. -/
def readoutPowerProduct {n : ℕ} (powers : ℕ → ℕ) (Y : Fin n → ℝ) : ℝ :=
  ∏ i, Y i ^ powers i.val

/-- The fixed weight in the derivative of the last gap, including the observation
at `ts.sum` carrying the final preceding power. -/
def pastReadoutWeight (X : ℝ → Ω → ι → ℝ) (powers : ℕ → ℕ) (ts : List ℝ) (w : Ω) : ℝ :=
  readoutPowerProduct powers (prefixReadouts X ts w)

/-- Expose the exact fixed weight and terminal physical time for an appended gap. -/
theorem physicalMoment_append_gap (μ : Measure Ω) (X : ℝ → Ω → ι → ℝ)
    (powers : ℕ → ℕ) (ts : List ℝ) (u : ℝ) (p : Poly ι) :
    physicalMoment μ X powers (ts ++ [u]) p =
      ∫ w, pastReadoutWeight X powers ts w * eval (X (ts.sum + u) w) p ∂μ := by
  change (∫ w, (∏ i : Fin (ts ++ [u]).length,
    scalarReadout (X (((ts ++ [u]).take i.val).sum) w) ^ powers i.val) *
      eval (X (ts ++ [u]).sum w) p ∂μ) = _
  simp only [List.sum_append, List.sum_singleton]
  apply integral_congr_ae
  filter_upwards [] with w
  let e : Fin (ts ++ [u]).length ≃ Fin (ts.length + 1) := finCongr (by simp)
  have hweight : (∏ i : Fin (ts ++ [u]).length,
      scalarReadout (X (((ts ++ [u]).take i.val).sum) w) ^ powers i.val) =
      pastReadoutWeight X powers ts w := by
    unfold pastReadoutWeight readoutPowerProduct prefixReadouts prefixTime
    apply Fintype.prod_equiv e _ _
    intro i
    have hi : i.val ≤ ts.length := by
      have hlen : (ts ++ [u]).length = ts.length + 1 := by simp
      exact Nat.le_of_lt_succ (i.isLt.trans_eq hlen)
    change scalarReadout (X (((ts ++ [u]).take i.val).sum) w) ^ powers i.val =
      scalarReadout (X ((ts.take i.val).sum) w) ^ powers i.val
    rw [List.take_append_of_le_length hi]
  rw [hweight]

private theorem prefixTime_nonnegative_le_sum (ts : List ℝ) (hpos : ∀ t ∈ ts, 0 ≤ t)
    (i : Fin (ts.length + 1)) : 0 ≤ prefixTime ts i ∧ prefixTime ts i ≤ ts.sum := by
  have htake : 0 ≤ (ts.take i.val).sum :=
    List.sum_nonneg fun t ht ↦ hpos t (List.mem_of_mem_take ht)
  have hdrop : 0 ≤ (ts.drop i.val).sum :=
    List.sum_nonneg fun t ht ↦ hpos t (List.mem_of_mem_drop ht)
  have heq : (ts.take i.val).sum + (ts.drop i.val).sum = ts.sum := by
    rw [← List.sum_append, List.take_append_drop]
  exact ⟨htake, (le_add_of_nonneg_right hdrop).trans heq.le⟩

omit [MeasurableSpace Ω] in
/-- A finite observed prefix is measurable in every past sigma algebra at a time
no earlier than its last observation. -/
theorem prefixReadouts_measurable {X : ℝ → Ω → ι → ℝ} {past : MeasurableSpace Ω}
    (ts : List ℝ) (hpos : ∀ t ∈ ts, 0 ≤ t) {t : ℝ} (ht : ts.sum ≤ t)
    (hX : ∀ s, 0 ≤ s → s ≤ t → Measurable[past] (X s)) :
    Measurable[past] (prefixReadouts X ts) := by
  have hreadout : Continuous (scalarReadout : (ι → ℝ) → ℝ) := by
    unfold scalarReadout
    fun_prop
  apply Measurable.of_eval
  intro i
  obtain ⟨hi₀, hi₁⟩ := prefixTime_nonnegative_le_sum ts hpos i
  exact hreadout.measurable.comp (hX _ hi₀ (hi₁.trans ht))

omit [MeasurableSpace Ω] in
/-- The word weight is a measurable function of the finite observed prefix. -/
theorem pastReadoutWeight_measurable {X : ℝ → Ω → ι → ℝ} {past : MeasurableSpace Ω}
    (powers : ℕ → ℕ) (ts : List ℝ) (hpos : ∀ t ∈ ts, 0 ≤ t) {t : ℝ} (ht : ts.sum ≤ t)
    (hX : ∀ s, 0 ≤ s → s ≤ t → Measurable[past] (X s)) :
    Measurable[past] (pastReadoutWeight X powers ts) := by
  have hpow : Continuous (readoutPowerProduct powers : (Fin (ts.length + 1) → ℝ) → ℝ) := by
    unfold readoutPowerProduct
    fun_prop
  exact hpow.measurable.comp (prefixReadouts_measurable ts hpos ht hX)

private theorem allMoments_finsetProd {μ : Measure Ω} [IsFiniteMeasure μ]
    {α : Type*} (s : Finset α) (f : α → Ω → ℝ) (h : ∀ i ∈ s, HasAllMoments μ (f i)) :
    HasAllMoments μ (fun w ↦ ∏ i ∈ s, f i w) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.prod_empty] using HasAllMoments.const (μ := μ) 1
  | insert i s his ih =>
    simp only [Finset.prod_insert his]
    exact (h i (Finset.mem_insert_self i s)).mul (ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj))

/-- The exact past weight inherits all integer moments from the state coordinates. -/
theorem pastReadoutWeight_allMoments {μ : Measure Ω} [IsFiniteMeasure μ]
    {X : ℝ → Ω → ι → ℝ} (powers : ℕ → ℕ) (ts : List ℝ) (hpos : ∀ t ∈ ts, 0 ≤ t)
    (hMom : ∀ t, 0 ≤ t → ∀ i, HasAllMoments μ (fun w ↦ X t w i)) :
    HasAllMoments μ (pastReadoutWeight X powers ts) := by
  unfold pastReadoutWeight readoutPowerProduct prefixReadouts
  apply allMoments_finsetProd Finset.univ
  intro i _
  apply HasAllMoments.pow
  unfold scalarReadout
  apply HasAllMoments.finsetSum Finset.univ
  intro j _
  exact hMom (prefixTime ts i) (prefixTime_nonnegative_le_sum ts hpos i).1 j

/-- The past weight together with the current state is independent of the future
increment whenever that increment is independent of the past sigma algebra. -/
theorem indep_pastReadoutWeight_state_of_filtration {μ : Measure Ω}
    {X : ℝ → Ω → ι → ℝ} {Z : Ω → ι → ℝ} {past : MeasurableSpace Ω}
    (powers : ℕ → ℕ) (ts : List ℝ) (hpos : ∀ r ∈ ts, 0 ≤ r)
    {t : ℝ} (ht : ts.sum ≤ t) (ht₀ : 0 ≤ t)
    (hX : ∀ s, 0 ≤ s → s ≤ t → Measurable[past] (X s))
    (hInd : Indep past (MeasurableSpace.comap Z inferInstance) μ) :
    IndepFun (fun w ↦ (pastReadoutWeight X powers ts w, X t w)) Z μ := by
  have hPair : Measurable[past] (fun w ↦ (pastReadoutWeight X powers ts w, X t w)) :=
    (pastReadoutWeight_measurable powers ts hpos ht hX).prodMk (hX t ht₀ le_rfl)
  exact indep_of_indep_of_le_left hInd hPair.comap_le

/-- A weighted derivative of the actual physical path at every nonnegative base
produces the input for finite observation-word extraction. -/
theorem hasWeightedGenerator_of_path_derivative {μ : Measure Ω} [IsFiniteMeasure μ]
    (X : ℝ → Ω → ι → ℝ) (powers : ℕ → ℕ) (L : Poly ι → Poly ι) (δ : ℝ)
    (past : ℝ → MeasurableSpace Ω) (hmono : MonotoneOn past (Ici 0))
    (hAdapted : ∀ t, 0 ≤ t → Measurable[past t] (X t))
    (hMom : ∀ t, 0 ≤ t → ∀ i, HasAllMoments μ (fun w ↦ X t w i))
    (Z : ℝ → ℝ → Ω → ι → ℝ)
    (hFiltration : ∀ t, 0 ≤ t → ∀ h, 0 < h →
      Indep (past t) (MeasurableSpace.comap (Z t h) inferInstance) μ)
    (hDerivative : ∀ t, 0 ≤ t → ∀ A : Ω → ℝ,
      Measurable[past t] A → HasAllMoments μ A →
      (∀ h, 0 < h → IndepFun (fun w ↦ (A w, X t w)) (Z t h) μ) → ∀ p : Poly ι,
      HasDerivWithinAt (fun h ↦ ∫ w, A w * eval (X (t + h) w) p ∂μ)
        (∫ w, A w * eval (X t w) (L p) ∂μ) (Ici 0) 0) :
    HasWeightedGenerator μ X powers L δ := by
  intro ts hts u hu p
  let t := ts.sum + u
  let A := pastReadoutWeight X powers ts
  have hpos (s : ℝ) (hs : s ∈ ts) : 0 ≤ s := (hts s hs).1
  have ht₀ : 0 ≤ t := add_nonneg (List.sum_nonneg hpos) hu.1
  have ht : ts.sum ≤ t := le_add_of_nonneg_right hu.1
  have hX (s : ℝ) (hs₀ : 0 ≤ s) (hst : s ≤ t) : Measurable[past t] (X s) :=
    (hAdapted s hs₀).mono (hmono hs₀ ht₀ hst) le_rfl
  have hAm : Measurable[past t] A := pastReadoutWeight_measurable powers ts hpos ht hX
  have hA : HasAllMoments μ A := pastReadoutWeight_allMoments powers ts hpos hMom
  have hInd (h : ℝ) (hh : 0 < h) : IndepFun (fun w ↦ (A w, X t w)) (Z t h) μ :=
    indep_pastReadoutWeight_state_of_filtration powers ts hpos ht ht₀ hX (hFiltration _ ht₀ h hh)
  have hF : (fun h ↦ physicalMoment μ X powers (ts ++ [u + h]) p) =
      (fun h ↦ ∫ w, A w * eval (X (t + h) w) p ∂μ) := by
    funext h
    rw [physicalMoment_append_gap, add_assoc]
  rw [hF, physicalMoment_append_gap]
  exact hDerivative t ht₀ A hAm hA hInd p

end C173.ObservedWords
