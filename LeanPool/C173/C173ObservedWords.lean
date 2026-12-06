/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C173.C173PalomarModel
public import LeanPool.C173.C173CollectiveCommutator
public import LeanPool.C173.C173WeightedWords
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.Group.List
public import Mathlib.Probability.HasLaw
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith

/-!
# Exact observable moments for C173 Eq. (7)

A length-`n` gap list determines `n + 1` observation times. Its first `n`
powers weight the terminal polynomial. Collapsing the last gap multiplies
that terminal polynomial by the observation power at the coincident time.
-/

@[expose] public section

open MeasureTheory MvPolynomial ProbabilityTheory Set
open C173CollectiveCommutator C173OperatorWords
open scoped BigOperators

namespace C173.ObservedWords

variable {ι κ Ω Ω' : Type*} [Fintype ι] [Fintype κ]
  [MeasurableSpace Ω] [MeasurableSpace Ω']

@[simp] theorem eval_readout (x : ι → ℝ) : eval x (readout : Poly ι) = scalarReadout x := by
  simp only [readout, scalarReadout, map_sum, eval_X]

/-- Multiplication at position `j` by the indicated observed power. -/
noncomputable def multiplyReadout (powers : ℕ → ℕ) (j : ℕ) (p : Poly ι) : Poly ι :=
  (readout : Poly ι) ^ powers j * p

/-- The product of scalar observation powers at the proper time prefixes. -/
noncomputable def prefixWeight (X : ℝ → Ω → ι → ℝ)
    (powers : ℕ → ℕ) (ts : List ℝ) (w : Ω) : ℝ :=
  ∏ i : Fin ts.length, scalarReadout (X (ts.take i.val).sum w) ^ powers i.val

/-- Physical moment with observation powers at the proper prefixes and an arbitrary
polynomial of the terminal state at total time. -/
noncomputable def physicalMoment (μ : Measure Ω) (X : ℝ → Ω → ι → ℝ)
    (powers : ℕ → ℕ) (ts : List ℝ) (p : Poly ι) : ℝ :=
  ∫ w, prefixWeight X powers ts w * eval (X ts.sum w) p ∂μ

@[simp] theorem physicalMoment_nil (μ : Measure Ω) (X : ℝ → Ω → ι → ℝ)
    (powers : ℕ → ℕ) (p : Poly ι) :
    physicalMoment μ X powers [] p = ∫ w, eval (X 0 w) p ∂μ := by
  simp [physicalMoment, prefixWeight]

omit [MeasurableSpace Ω] in
private theorem prefixWeight_append (X : ℝ → Ω → ι → ℝ)
    (powers : ℕ → ℕ) (ts : List ℝ) (u : ℝ) (w : Ω) :
    prefixWeight X powers (ts ++ [u]) w =
      prefixWeight X powers ts w * scalarReadout (X ts.sum w) ^ powers ts.length := by
  let e : Fin (ts ++ [u]).length ≃ Fin (ts.length + 1) := finCongr (by simp)
  let sample (i : Fin (ts.length + 1)) :=
    scalarReadout (X ((ts ++ [u]).take i.val).sum w) ^ powers i.val
  have hprefix (i : Fin ts.length) : (ts ++ [u]).take i.val = ts.take i.val :=
    List.take_append_of_le_length i.isLt.le
  have hlast : (ts ++ [u]).take ts.length = ts :=
    (List.take_append_of_le_length le_rfl).trans List.take_length
  calc
    prefixWeight X powers (ts ++ [u]) w = ∏ i, sample i :=
      Fintype.prod_equiv e _ _ (fun _ ↦ rfl)
    _ = _ := by
      rw [Fin.prod_univ_castSucc]
      simp only [sample, prefixWeight, Fin.val_castSucc, Fin.val_last, hprefix, hlast]

/-- Appending a zero gap puts the last observation power at the terminal state. -/
theorem physicalMoment_zeroGap (μ : Measure Ω) (X : ℝ → Ω → ι → ℝ)
    (powers : ℕ → ℕ) (ts : List ℝ) (p : Poly ι) :
    physicalMoment μ X powers (ts ++ [0]) p =
      physicalMoment μ X powers ts (multiplyReadout powers ts.length p) := by
  simp only [physicalMoment, prefixWeight_append, List.sum_append, List.sum_singleton, add_zero,
    multiplyReadout, map_mul, map_pow, eval_readout, mul_assoc]

private theorem prefix_in_horizon (ts : List ℝ) (hpos : ∀ t ∈ ts, 0 ≤ t)
    {H : ℝ} (hbudget : ts.sum ≤ H) (j : ℕ) : (ts.take j).sum ∈ Icc 0 H := by
  have htake : 0 ≤ (ts.take j).sum := List.sum_nonneg fun t ht ↦ hpos t (List.mem_of_mem_take ht)
  have hdrop : 0 ≤ (ts.drop j).sum := List.sum_nonneg fun t ht ↦ hpos t (List.mem_of_mem_drop ht)
  have heq : (ts.take j).sum + (ts.drop j).sum = ts.sum := by
    rw [← List.sum_append, List.take_append_drop]
  exact ⟨htake, (le_add_of_nonneg_right hdrop).trans (heq.le.trans hbudget)⟩

/-- Equality of the measured finite-dimensional laws identifies the moment whenever
its terminal polynomial is the last readout power. The latent dimensions can differ. -/
theorem physicalMoment_readout_eq_of_sameFiniteLaws
    {μ : Measure Ω} {ν : Measure Ω'} {X : ℝ → Ω → ι → ℝ} {X' : ℝ → Ω' → κ → ℝ}
    {H : ℝ} (hLaw : SameFiniteLawsOn μ ν (fun t w ↦ scalarReadout (X t w))
      (fun t w ↦ scalarReadout (X' t w)) (Icc 0 H))
    (powers : ℕ → ℕ) (ts : List ℝ) (hpos : ∀ t ∈ ts, 0 ≤ t) (hbudget : ts.sum ≤ H) :
    physicalMoment μ X powers ts ((readout : Poly ι) ^ powers ts.length) =
      physicalMoment ν X' powers ts ((readout : Poly κ) ^ powers ts.length) := by
  let time (i : Fin (ts.length + 1)) := (ts.take i.val).sum
  let test (x : Fin (ts.length + 1) → ℝ) :=
    (∏ i : Fin ts.length, x i.castSucc ^ powers i.val) * x (Fin.last ts.length) ^ powers ts.length
  have htest : Continuous test := by unfold test; fun_prop
  obtain ⟨law, hμ, hν⟩ := hLaw (ts.length + 1) time
    (fun i ↦ prefix_in_horizon ts hpos hbudget i.val)
  calc
    _ = ∫ w, test (fun i ↦ scalarReadout (X (time i) w)) ∂μ := by
      simp only [physicalMoment, prefixWeight, map_pow, eval_readout, test, time,
        Fin.val_castSucc, Fin.val_last, List.take_length]
    _ = ∫ x, test x ∂law := hμ.integral_comp htest.aestronglyMeasurable
    _ = ∫ w, test (fun i ↦ scalarReadout (X' (time i) w)) ∂ν :=
      (hν.integral_comp htest.aestronglyMeasurable).symm
    _ = _ := by
      simp only [physicalMoment, prefixWeight, map_pow, eval_readout, test, time,
        Fin.val_castSucc, Fin.val_last, List.take_length]

/-- The one-step weighted right derivative required by the finite extraction proof. -/
def HasWeightedGenerator (μ : Measure Ω) (X : ℝ → Ω → ι → ℝ) (powers : ℕ → ℕ)
    (L : Poly ι → Poly ι) (δ : ℝ) : Prop :=
  ∀ (ts : List ℝ), (∀ t ∈ ts, t ∈ Ico 0 δ) → ∀ u ∈ Ico 0 δ, ∀ p : Poly ι,
    HasDerivWithinAt (fun h ↦ physicalMoment μ X powers (ts ++ [u + h]) p)
      (physicalMoment μ X powers (ts ++ [u]) (L p)) (Ici 0) 0

/-- Apply the established rightmost-gap extraction to the actual observation moments. -/
theorem extract_physicalCoreWord (μ : Measure Ω) (X : ℝ → Ω → ι → ℝ)
    (powers : ℕ → ℕ) (L : Poly ι → Poly ι) {δ : ℝ} (hδ : 0 < δ)
    (hstep : HasWeightedGenerator μ X powers L δ) (rs : List ℕ) (p : Poly ι)
    (observed : List ℝ → ℝ)
    (hObs : ∀ ts, ts.length = rs.length → (∀ t ∈ ts, t ∈ Ico 0 δ) →
      observed ts = physicalMoment μ X powers ts p) :
    rightWordDeriv rs observed [] =
      ∫ w, eval (X 0 w) (coreWord L (multiplyReadout powers) 0 rs p) ∂μ := by
  simpa only [physicalMoment_nil] using extract_weightedCoreWord L (multiplyReadout powers)
    (physicalMoment μ X powers) hstep (physicalMoment_zeroGap μ X powers) hδ rs p observed hObs

private theorem sum_le_length_mul (ts : List ℝ) (δ : ℝ) (hgap : ∀ t ∈ ts, t ≤ δ) :
    ts.sum ≤ (ts.length : ℝ) * δ := by
  induction ts with
  | nil => simp
  | cons t ts ih =>
    have ht := hgap t List.mem_cons_self
    have hs := ih (fun u hu ↦ hgap u (List.mem_cons_of_mem t hu))
    simp only [List.sum_cons, List.length_cons, Nat.cast_succ, add_mul, one_mul]
    linarith

/-- The observed finite-dimensional law fixes the Eq. (7) word expectation once each
model supplies its one-step weighted right derivative on a common local gap interval. -/
theorem physicalCoreWord_eq_of_sameFiniteLaws
    {μ : Measure Ω} {ν : Measure Ω'} {X : ℝ → Ω → ι → ℝ} {X' : ℝ → Ω' → κ → ℝ}
    {H : ℝ} (hLaw : SameFiniteLawsOn μ ν (fun t w ↦ scalarReadout (X t w))
      (fun t w ↦ scalarReadout (X' t w)) (Icc 0 H))
    (powers : ℕ → ℕ) (L : Poly ι → Poly ι) (L' : Poly κ → Poly κ) (rs : List ℕ)
    {δ : ℝ} (hδ : 0 < δ) (hbudget : (rs.length : ℝ) * δ ≤ H)
    (hstep : HasWeightedGenerator μ X powers L δ)
    (hstep' : HasWeightedGenerator ν X' powers L' δ) :
    (∫ w, eval (X 0 w)
      (coreWord L (multiplyReadout powers) 0 rs ((readout : Poly ι) ^ powers rs.length)) ∂μ) =
    ∫ w, eval (X' 0 w)
      (coreWord L' (multiplyReadout powers) 0 rs ((readout : Poly κ) ^ powers rs.length)) ∂ν := by
  let p : Poly ι := (readout : Poly ι) ^ powers rs.length
  let p' : Poly κ := (readout : Poly κ) ^ powers rs.length
  let observed (ts : List ℝ) := physicalMoment μ X powers ts p
  have ha := extract_physicalCoreWord μ X powers L hδ hstep rs p observed (fun _ _ _ ↦ rfl)
  have hObs' : ∀ ts : List ℝ, ts.length = rs.length →
      (∀ t ∈ ts, t ∈ Ico 0 δ) → observed ts = physicalMoment ν X' powers ts p' := by
    intro ts hlen hts
    have hsum := sum_le_length_mul ts δ (fun t ht ↦ (hts t ht).2.le)
    rw [hlen] at hsum
    simpa only [observed, p, p', hlen] using
      physicalMoment_readout_eq_of_sameFiniteLaws hLaw powers ts
        (fun t ht ↦ (hts t ht).1) (hsum.trans hbudget)
  have hb := extract_physicalCoreWord ν X' powers L' hδ hstep' rs p' observed hObs'
  exact ha.symm.trans hb

end C173.ObservedWords
