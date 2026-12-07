/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

module

public import LeanPool.FiniteStateNormality.Agafonov.Kamae1973.FillExpectation
public import LeanPool.FiniteStateNormality.Agafonov.Kamae1973.SelectorCounts
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Data.Finset.Card
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Finite decomposition of expected fill counts

The expected number of occurrences in a physical prefix is decomposed into
centered corrections indexed by selected anchors.  Starts adjacent to the
initial anchor, starts crossing the right endpoint, and anchors proposing a
negative start form uniformly bounded boundary classes.  This is the finite
anchor decomposition in Kamae (1973), statement (4.9), pp. 142–147.
-/

@[expose] public section



namespace Agafonov.Kamae1973

open Filter Topology
open scoped BigOperators

noncomputable section

/-- The expected number of occurrences of a fixed word below a physical
cutoff.  This is the finite expected count in Kamae (1973), statement (4.9),
pp. 142–147. -/
noncomputable def expectedWordCount {b q : ℕ}
    (P : LetterDistribution b) (τ : ℕ → ℕ) (y : ℕ → Fin b)
    (N : ℕ) (w : Fin q → Fin b) : ℝ :=
  ∑ i ∈ Finset.range N, fillWindowExpectation P τ y i w

/-- The sum of local centered corrections over all selected anchors strictly
before the final selected point below the cutoff.  This is the anchored sum in
Kamae (1973), statement (4.9), pp. 142–147. -/
noncomputable def anchorCorrectionSum {b q : ℕ}
    (P : LetterDistribution b) (τ : ℕ → ℕ) (y : ℕ → Fin b)
    (hq : 0 < q) (N : ℕ) (w : Fin q → Fin b) : ℝ :=
  ∑ j ∈ Finset.range (rangeOneCount τ N - 1),
    ∑ a : Fin q,
      localCorrection P hq w a
        (fun r => selectedPair τ q y (j + r.val))

/-- A uniform bound for the three finite boundary classes in the anchor
decomposition of Kamae (1973), statement (4.9), pp. 142–147. -/
def anchorBoundary (q : ℕ) : ℕ :=
  2 * q * q + q

private noncomputable def physicalDeviation {b q : ℕ}
    (P : LetterDistribution b) (τ : ℕ → ℕ) (y : ℕ → Fin b)
    (i : ℕ) (w : Fin q → Fin b) : ℝ :=
  fillWindowExpectation P τ y i w - P.wordMass (List.ofFn w)

private noncomputable def anchorTerm {b q : ℕ}
    (P : LetterDistribution b) (τ : ℕ → ℕ) (y : ℕ → Fin b)
    (hq : 0 < q) (w : Fin q → Fin b) (p : ℕ × Fin q) : ℝ :=
  localCorrection P hq w p.2
    (fun r => selectedPair τ q y (p.1 + r.val))

private def anchorIndexSet (τ : ℕ → ℕ) (q N : ℕ) :
    Finset (ℕ × Fin q) :=
  (Finset.range (rangeOneCount τ N - 1)).product Finset.univ

private def validAnchorSet (τ : ℕ → ℕ) (q N : ℕ) :
    Finset (ℕ × Fin q) :=
  (anchorIndexSet τ q N).filter fun p =>
    p.2.val ≤ τ (p.1 + 1) ∧ p.2.val < selectorGap τ p.1

private def artificialAnchorSet (τ : ℕ → ℕ) (q N : ℕ) :
    Finset (ℕ × Fin q) :=
  (anchorIndexSet τ q N).filter fun p =>
    τ (p.1 + 1) < p.2.val

private def anchorStart (τ : ℕ → ℕ) (p : ℕ × Fin q) : ℕ :=
  τ (p.1 + 1) - p.2.val

private def capturedStartSet (τ : ℕ → ℕ) (q N : ℕ) : Finset ℕ :=
  (validAnchorSet τ q N).image (anchorStart τ)

private def lowBoundarySet (τ : ℕ → ℕ) (q N : ℕ) : Finset ℕ :=
  (Finset.range N).filter fun i => i ≤ τ 0 ∧ τ 0 < i + q

private def highBoundarySet (q N : ℕ) : Finset ℕ :=
  (Finset.range N).filter fun i => N < i + q

private def boundaryStartSet (τ : ℕ → ℕ) (q N : ℕ) : Finset ℕ :=
  lowBoundarySet τ q N ∪ highBoundarySet q N

private theorem finsetProduct_mem_Icc
    {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, f i ∈ Set.Icc (0 : ℝ) 1) :
    (∏ i ∈ s, f i) ∈ Set.Icc (0 : ℝ) 1 := by
  classical
  revert hf
  induction s using Finset.induction_on with
  | empty =>
      intro _
      simp
  | @insert i s hi ih =>
      intro hf
      rw [Finset.prod_insert hi]
      have hiI : f i ∈ Set.Icc (0 : ℝ) 1 :=
        hf i (Finset.mem_insert_self i s)
      have hsI : (∏ j ∈ s, f j) ∈ Set.Icc (0 : ℝ) 1 :=
        ih fun j hj => hf j (Finset.mem_insert_of_mem hj)
      constructor
      · exact mul_nonneg hiI.1 hsI.1
      · calc
          f i * ∏ j ∈ s, f j ≤ (1 : ℝ) * 1 :=
            mul_le_mul hiI.2 hsI.2 hsI.1 zero_le_one
          _ = 1 := one_mul 1

/-- Decide membership in the selector range used in the finite factor construction. -/
local instance fillFactorRangeMembershipDecidable
    (τ : ℕ → ℕ) (n : ℕ) : Decidable (n ∈ Set.range τ) :=
  Classical.propDecidable _

private theorem fillWindowFactor_mem_Icc
    {b q : ℕ} (P : LetterDistribution b)
    (τ : ℕ → ℕ) (y : ℕ → Fin b)
    (i : ℕ) (w : Fin q → Fin b) (r : Fin q) :
    (if h : i + r.val ∈ Set.range τ then
        if y (Classical.choose h) = w r then (1 : ℝ) else 0
      else P.prob (w r)) ∈ Set.Icc (0 : ℝ) 1 := by
  classical
  by_cases hselected : i + r.val ∈ Set.range τ
  · rw [dite_eq_left hselected]
    by_cases hletter : y (Classical.choose hselected) = w r
    · simp [hletter]
    · simp [hletter]
  · rw [dite_eq_right hselected]
    exact ⟨P.nonneg _, P.prob_le_one _⟩

private theorem fillWindowExpectation_mem_Icc
    {b q : ℕ} (P : LetterDistribution b)
    (τ : ℕ → ℕ) (y : ℕ → Fin b)
    (i : ℕ) (w : Fin q → Fin b) :
    fillWindowExpectation P τ y i w ∈ Set.Icc (0 : ℝ) 1 := by
  classical
  unfold fillWindowExpectation
  apply finsetProduct_mem_Icc
  intro r _
  exact fillWindowFactor_mem_Icc P τ y i w r

private theorem abs_physicalDeviation_le_one
    {b q : ℕ} (P : LetterDistribution b)
    (τ : ℕ → ℕ) (y : ℕ → Fin b)
    (i : ℕ) (w : Fin q → Fin b) :
    |physicalDeviation P τ y i w| ≤ 1 := by
  have hexpect := fillWindowExpectation_mem_Icc P τ y i w
  have hexpectNonneg :
      0 ≤ fillWindowExpectation P τ y i w := hexpect.1
  have hexpectLe :
      fillWindowExpectation P τ y i w ≤ 1 := hexpect.2
  have hmassNonneg := P.wordMass_nonneg (List.ofFn w)
  have hmassLe := P.wordMass_le_one (List.ofFn w)
  unfold physicalDeviation
  rw [abs_le]
  constructor <;> linarith

private theorem sum_mem_indicator_eq_card
    {α : Type*} [DecidableEq α] (s t : Finset α) :
    (∑ x ∈ s, if x ∈ t then (1 : ℝ) else 0) =
      (((s.filter fun x => x ∈ t).card : ℕ) : ℝ) := by
  classical
  rw [← Finset.sum_filter]
  simp

private theorem expectedWordCount_sub_baseline_eq_sum
    {b q : ℕ} (P : LetterDistribution b)
    (τ : ℕ → ℕ) (y : ℕ → Fin b)
    (N : ℕ) (w : Fin q → Fin b) :
    expectedWordCount P τ y N w -
        (N : ℝ) * P.wordMass (List.ofFn w) =
      ∑ i ∈ Finset.range N, physicalDeviation P τ y i w := by
  have hconst :
      (∑ _i ∈ Finset.range N, P.wordMass (List.ofFn w)) =
        (N : ℝ) * P.wordMass (List.ofFn w) := by
    simp
  unfold expectedWordCount
  calc
    (∑ i ∈ Finset.range N, fillWindowExpectation P τ y i w) -
          (N : ℝ) * P.wordMass (List.ofFn w) =
        (∑ i ∈ Finset.range N, fillWindowExpectation P τ y i w) -
          ∑ _i ∈ Finset.range N, P.wordMass (List.ofFn w) := by
      rw [hconst]
    _ = ∑ i ∈ Finset.range N, physicalDeviation P τ y i w := by
      simp only [physicalDeviation, Finset.sum_sub_distrib]

private theorem anchorCorrectionSum_eq_anchorIndexSum
    {b q : ℕ} (P : LetterDistribution b)
    (τ : ℕ → ℕ) (y : ℕ → Fin b)
    (hq : 0 < q) (N : ℕ) (w : Fin q → Fin b) :
    anchorCorrectionSum P τ y hq N w =
      ∑ p ∈ anchorIndexSet τ q N, anchorTerm P τ y hq w p := by
  classical
  simp [anchorCorrectionSum, anchorIndexSet, anchorTerm,
    Finset.sum_product]

private theorem rangeOneCount_mono_private (τ : ℕ → ℕ) :
    Monotone (rangeOneCount τ) := by
  intro M N hMN
  classical
  unfold rangeOneCount
  apply Finset.card_le_card
  intro k hk
  simp only [Finset.mem_filter, Finset.mem_range] at hk ⊢
  exact ⟨lt_of_lt_of_le hk.1 hMN, hk.2⟩

private theorem selectorIndex_lt_rangeOneCount_iff
    (τ : ℕ → ℕ) (hτ : StrictMono τ) (j N : ℕ) :
    j < rangeOneCount τ N ↔ τ j < N := by
  constructor
  · intro hj
    by_contra hnot
    have hNle : N ≤ τ j := Nat.le_of_not_gt hnot
    have hcount : rangeOneCount τ N ≤ rangeOneCount τ (τ j) :=
      rangeOneCount_mono_private τ hNle
    rw [rangeIndicator_count_below hτ j] at hcount
    omega
  · intro hj
    have hle : τ j + 1 ≤ N := Nat.succ_le_of_lt hj
    have hcount : rangeOneCount τ (τ j + 1) ≤ rangeOneCount τ N :=
      rangeOneCount_mono_private τ hle
    rw [rangeOneCount_succ_at_image τ hτ j] at hcount
    omega

private theorem mem_anchorIndexSet_iff
    (τ : ℕ → ℕ) (q N : ℕ) (p : ℕ × Fin q) :
    p ∈ anchorIndexSet τ q N ↔
      p.1 < rangeOneCount τ N - 1 := by
  classical
  simp [anchorIndexSet]

private theorem mem_validAnchorSet_iff
    (τ : ℕ → ℕ) (q N : ℕ) (p : ℕ × Fin q) :
    p ∈ validAnchorSet τ q N ↔
      p.1 < rangeOneCount τ N - 1 ∧
        p.2.val ≤ τ (p.1 + 1) ∧
        p.2.val < selectorGap τ p.1 := by
  classical
  simp [validAnchorSet, anchorIndexSet]

private theorem mem_artificialAnchorSet_iff
    (τ : ℕ → ℕ) (q N : ℕ) (p : ℕ × Fin q) :
    p ∈ artificialAnchorSet τ q N ↔
      p.1 < rangeOneCount τ N - 1 ∧
        τ (p.1 + 1) < p.2.val := by
  classical
  simp [artificialAnchorSet, anchorIndexSet]

private theorem anchorStart_lt_cutoff_of_valid
    (τ : ℕ → ℕ) (hτ : StrictMono τ)
    {q N : ℕ} {p : ℕ × Fin q}
    (hp : p ∈ validAnchorSet τ q N) :
    anchorStart τ p < N := by
  have hpData := (mem_validAnchorSet_iff τ q N p).1 hp
  have hindex : p.1 + 1 < rangeOneCount τ N := by
    omega
  have hphysical : τ (p.1 + 1) < N :=
    (selectorIndex_lt_rangeOneCount_iff τ hτ (p.1 + 1) N).1 hindex
  unfold anchorStart
  omega

private theorem validAnchor_interval_bounds
    (τ : ℕ → ℕ) (hτ : StrictMono τ)
    {q N : ℕ} {p : ℕ × Fin q}
    (hp : p ∈ validAnchorSet τ q N) :
    τ p.1 < anchorStart τ p ∧
      anchorStart τ p ≤ τ (p.1 + 1) := by
  have hpData := (mem_validAnchorSet_iff τ q N p).1 hp
  have hmono : τ p.1 ≤ τ (p.1 + 1) :=
    hτ.monotone (by omega)
  unfold anchorStart selectorGap at *
  omega

private theorem anchorStart_injOn_valid
    (τ : ℕ → ℕ) (hτ : StrictMono τ) (q N : ℕ) :
    Set.InjOn (anchorStart τ) (validAnchorSet τ q N : Set (ℕ × Fin q)) := by
  intro p hp r hr heq
  have hpMem : p ∈ validAnchorSet τ q N := hp
  have hrMem : r ∈ validAnchorSet τ q N := hr
  have hpBounds := validAnchor_interval_bounds τ hτ hpMem
  have hrBounds := validAnchor_interval_bounds τ hτ hrMem
  have hindex : p.1 = r.1 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hsep : τ (p.1 + 1) ≤ τ r.1 :=
        hτ.monotone (by omega)
      omega
    · have hsep : τ (r.1 + 1) ≤ τ p.1 :=
        hτ.monotone (by omega)
      omega
  have hpData := (mem_validAnchorSet_iff τ q N p).1 hpMem
  have hrData := (mem_validAnchorSet_iff τ q N r).1 hrMem
  have hpRecover :
      anchorStart τ p + p.2.val = τ (p.1 + 1) := by
    simpa [anchorStart] using (Nat.sub_add_cancel hpData.2.1)
  have hrRecover :
      anchorStart τ r + r.2.val = τ (r.1 + 1) := by
    simpa [anchorStart] using (Nat.sub_add_cancel hrData.2.1)
  have hsum :
      anchorStart τ p + p.2.val = anchorStart τ r + r.2.val := by
    calc
      anchorStart τ p + p.2.val = τ (p.1 + 1) := hpRecover
      _ = τ (r.1 + 1) := by rw [hindex]
      _ = anchorStart τ r + r.2.val := hrRecover.symm
  have hoffset : p.2.val = r.2.val := by
    rw [heq] at hsum
    exact Nat.add_left_cancel hsum
  apply Prod.ext
  · exact hindex
  · exact Fin.ext hoffset

private theorem anchorTerm_eq_physicalDeviation_of_valid
    {b q : ℕ} (P : LetterDistribution b)
    (τ : ℕ → ℕ) (hτ : StrictMono τ)
    (y : ℕ → Fin b) (hq : 0 < q)
    {N : ℕ} (w : Fin q → Fin b) {p : ℕ × Fin q}
    (hp : p ∈ validAnchorSet τ q N) :
    anchorTerm P τ y hq w p =
      physicalDeviation P τ y (anchorStart τ p) w := by
  have hpData := (mem_validAnchorSet_iff τ q N p).1 hp
  have hformula :=
    fillWindowExpectation_at_anchor P τ hτ y hq
      (k := p.1 + 1) (Nat.succ_pos p.1) p.2
      hpData.2.1 hpData.2.2 w
  simpa [anchorTerm, physicalDeviation, anchorStart] using hformula.symm

private theorem validAnchor_sum_eq_captured_sum
    {b q : ℕ} (P : LetterDistribution b)
    (τ : ℕ → ℕ) (hτ : StrictMono τ)
    (y : ℕ → Fin b) (hq : 0 < q)
    (N : ℕ) (w : Fin q → Fin b) :
    (∑ p ∈ validAnchorSet τ q N, anchorTerm P τ y hq w p) =
      ∑ i ∈ capturedStartSet τ q N, physicalDeviation P τ y i w := by
  classical
  calc
    (∑ p ∈ validAnchorSet τ q N, anchorTerm P τ y hq w p) =
        ∑ p ∈ validAnchorSet τ q N,
          physicalDeviation P τ y (anchorStart τ p) w := by
      apply Finset.sum_congr rfl
      intro p hp
      exact anchorTerm_eq_physicalDeviation_of_valid
        P τ hτ y hq w hp
    _ = ∑ i ∈ capturedStartSet τ q N,
          physicalDeviation P τ y i w := by
      unfold capturedStartSet
      exact
        (Finset.sum_image
          (f := fun i => physicalDeviation P τ y i w)
          (anchorStart_injOn_valid τ hτ q N)).symm

private theorem anchorTerm_eq_zero_of_not_first
    {b q : ℕ} (P : LetterDistribution b)
    (τ : ℕ → ℕ) (y : ℕ → Fin b)
    (hq : 0 < q) (w : Fin q → Fin b)
    (p : ℕ × Fin q)
    (hnot : ¬p.2.val < selectorGap τ p.1) :
    anchorTerm P τ y hq w p = 0 := by
  classical
  have hcap : ¬p.2.val < (cappedGap τ q p.1).val := by
    intro hlt
    apply hnot
    rw [cappedGap_val] at hlt
    exact lt_of_lt_of_le hlt (min_le_left _ _)
  simp [anchorTerm, localCorrection, selectedPair, hcap]

private theorem abs_anchorTerm_le_one
    {b q : ℕ} (P : LetterDistribution b)
    (τ : ℕ → ℕ) (y : ℕ → Fin b)
    (hq : 0 < q) (w : Fin q → Fin b)
    (p : ℕ × Fin q) :
    |anchorTerm P τ y hq w p| ≤ 1 := by
  simpa [anchorTerm] using
    abs_localCorrection_le_one P hq w p.2
      (fun r => selectedPair τ q y (p.1 + r.val))

private theorem anchorTerm_eq_zero_of_outside_valid_artificial
    {b q : ℕ} (P : LetterDistribution b)
    (τ : ℕ → ℕ) (y : ℕ → Fin b)
    (hq : 0 < q) (N : ℕ) (w : Fin q → Fin b)
    {p : ℕ × Fin q}
    (hpAnchor : p ∈ anchorIndexSet τ q N)
    (hpValid : p ∉ validAnchorSet τ q N)
    (hpArtificial : p ∉ artificialAnchorSet τ q N) :
    anchorTerm P τ y hq w p = 0 := by
  have hpIndex := (mem_anchorIndexSet_iff τ q N p).1 hpAnchor
  have hstart : p.2.val ≤ τ (p.1 + 1) := by
    by_contra hnot
    have hart : τ (p.1 + 1) < p.2.val := Nat.lt_of_not_ge hnot
    apply hpArtificial
    exact (mem_artificialAnchorSet_iff τ q N p).2 ⟨hpIndex, hart⟩
  have hnotFirst : ¬p.2.val < selectorGap τ p.1 := by
    intro hfirst
    apply hpValid
    exact (mem_validAnchorSet_iff τ q N p).2
      ⟨hpIndex, hstart, hfirst⟩
  exact anchorTerm_eq_zero_of_not_first P τ y hq w p hnotFirst

private theorem artificialAnchorSet_card_le
    (τ : ℕ → ℕ) (hτ : StrictMono τ) (q N : ℕ) :
    (artificialAnchorSet τ q N).card ≤ q * q := by
  classical
  have hsubset :
      artificialAnchorSet τ q N ⊆
        (Finset.range q).product (Finset.univ : Finset (Fin q)) := by
    intro p hp
    have hpData := (mem_artificialAnchorSet_iff τ q N p).1 hp
    have hindex : p.1 < q := by
      have hnat := nat_le_tau τ hτ (p.1 + 1)
      omega
    exact Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr hindex, Finset.mem_univ _⟩
  calc
    (artificialAnchorSet τ q N).card ≤
        ((Finset.range q).product
          (Finset.univ : Finset (Fin q))).card :=
      Finset.card_le_card hsubset
    _ = q * q := by simp

private theorem anchorTerm_sum_remainder_bound
    {b q : ℕ} (P : LetterDistribution b)
    (τ : ℕ → ℕ) (hτ : StrictMono τ)
    (y : ℕ → Fin b) (hq : 0 < q)
    (N : ℕ) (w : Fin q → Fin b) :
    |(∑ p ∈ anchorIndexSet τ q N, anchorTerm P τ y hq w p) -
        ∑ p ∈ validAnchorSet τ q N, anchorTerm P τ y hq w p| ≤
      ((q * q : ℕ) : ℝ) := by
  classical
  let anchors : Finset (ℕ × Fin q) := anchorIndexSet τ q N
  let valid : Finset (ℕ × Fin q) := validAnchorSet τ q N
  let artificial : Finset (ℕ × Fin q) := artificialAnchorSet τ q N
  let term : ℕ × Fin q → ℝ := fun p => anchorTerm P τ y hq w p
  have hsubset : valid ⊆ anchors := by
    intro p hp
    have hpData : p ∈ validAnchorSet τ q N := by simpa [valid] using hp
    have hpAnchor := (mem_validAnchorSet_iff τ q N p).1 hpData
    exact (mem_anchorIndexSet_iff τ q N p).2 hpAnchor.1
  have hsplit :
      (∑ p ∈ anchors \ valid, term p) + ∑ p ∈ valid, term p =
        ∑ p ∈ anchors, term p := by
    exact Finset.sum_sdiff hsubset
  have hdiff :
      (∑ p ∈ anchors, term p) - ∑ p ∈ valid, term p =
        ∑ p ∈ anchors \ valid, term p := by
    linarith
  rw [hdiff]
  calc
    |∑ p ∈ anchors \ valid, term p| ≤
        ∑ p ∈ anchors \ valid, |term p| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ p ∈ anchors \ valid,
        if p ∈ artificial then (1 : ℝ) else 0 := by
      apply Finset.sum_le_sum
      intro p hp
      by_cases hart : p ∈ artificial
      · have hbound := abs_anchorTerm_le_one P τ y hq w p
        simpa [term, hart] using hbound
      · have hpParts := Finset.mem_sdiff.mp hp
        have hzero :=
          anchorTerm_eq_zero_of_outside_valid_artificial
            P τ y hq N w
            (by simpa [anchors] using hpParts.1)
            (by simpa [valid] using hpParts.2)
            (by simpa [artificial] using hart)
        simp [term, hart, hzero]
    _ = ((((anchors \ valid).filter fun p => p ∈ artificial).card : ℕ) : ℝ) :=
      sum_mem_indicator_eq_card (anchors \ valid) artificial
    _ ≤ (artificial.card : ℝ) := by
      apply Nat.cast_le.mpr
      apply Finset.card_le_card
      intro p hp
      exact (Finset.mem_filter.mp hp).2
    _ ≤ ((q * q : ℕ) : ℝ) := by
      apply Nat.cast_le.mpr
      simpa [artificial] using artificialAnchorSet_card_le τ hτ q N

private theorem lowBoundarySet_card_le
    (τ : ℕ → ℕ) (q N : ℕ) :
    (lowBoundarySet τ q N).card ≤ q := by
  classical
  calc
    (lowBoundarySet τ q N).card ≤ (Finset.range q).card := by
      refine Finset.card_le_card_of_injOn (fun i => τ 0 - i) ?_ ?_
      · intro i hi
        have hiMem : i ∈ lowBoundarySet τ q N := hi
        have hiData := Finset.mem_filter.mp hiMem
        have hiLe : i ≤ τ 0 := hiData.2.1
        have hiCross : τ 0 < i + q := hiData.2.2
        exact Finset.mem_range.mpr (by
          change τ 0 - i < q
          omega)
      · intro i hi j hj heq
        have hiMem : i ∈ lowBoundarySet τ q N := hi
        have hjMem : j ∈ lowBoundarySet τ q N := hj
        have hiData := Finset.mem_filter.mp hiMem
        have hjData := Finset.mem_filter.mp hjMem
        have hiLe : i ≤ τ 0 := hiData.2.1
        have hjLe : j ≤ τ 0 := hjData.2.1
        have hiRecover : τ 0 - i + i = τ 0 :=
          Nat.sub_add_cancel hiLe
        have hjRecover : τ 0 - j + j = τ 0 :=
          Nat.sub_add_cancel hjLe
        have hsum :
            (τ 0 - i) + i = (τ 0 - j) + j :=
          hiRecover.trans hjRecover.symm
        change τ 0 - i = τ 0 - j at heq
        rw [heq] at hsum
        exact Nat.add_left_cancel hsum
    _ = q := Finset.card_range q

private theorem highBoundarySet_card_le
    (q N : ℕ) :
    (highBoundarySet q N).card ≤ q := by
  classical
  calc
    (highBoundarySet q N).card ≤ (Finset.range q).card := by
      refine Finset.card_le_card_of_injOn (fun i => N - (i + 1)) ?_ ?_
      · intro i hi
        have hiMem : i ∈ highBoundarySet q N := hi
        have hiData := Finset.mem_filter.mp hiMem
        have hiLt : i < N := Finset.mem_range.mp hiData.1
        have hiCross : N < i + q := hiData.2
        exact Finset.mem_range.mpr (by
          change N - (i + 1) < q
          omega)
      · intro i hi j hj heq
        have hiMem : i ∈ highBoundarySet q N := hi
        have hjMem : j ∈ highBoundarySet q N := hj
        have hiData := Finset.mem_filter.mp hiMem
        have hjData := Finset.mem_filter.mp hjMem
        have hiLt : i < N := Finset.mem_range.mp hiData.1
        have hjLt : j < N := Finset.mem_range.mp hjData.1
        have hiSuccLe : i + 1 ≤ N := Nat.succ_le_of_lt hiLt
        have hjSuccLe : j + 1 ≤ N := Nat.succ_le_of_lt hjLt
        have hiRecover : N - (i + 1) + (i + 1) = N :=
          Nat.sub_add_cancel hiSuccLe
        have hjRecover : N - (j + 1) + (j + 1) = N :=
          Nat.sub_add_cancel hjSuccLe
        have hsum :
            (N - (i + 1)) + (i + 1) =
              (N - (j + 1)) + (j + 1) :=
          hiRecover.trans hjRecover.symm
        change N - (i + 1) = N - (j + 1) at heq
        rw [heq] at hsum
        have hsucc : i + 1 = j + 1 := Nat.add_left_cancel hsum
        exact Nat.add_right_cancel hsucc
    _ = q := Finset.card_range q

private theorem boundaryStartSet_card_le
    (τ : ℕ → ℕ) (q N : ℕ) :
    (boundaryStartSet τ q N).card ≤ 2 * q := by
  unfold boundaryStartSet
  calc
    (lowBoundarySet τ q N ∪ highBoundarySet q N).card ≤
        (lowBoundarySet τ q N).card + (highBoundarySet q N).card :=
      Finset.card_union_le _ _
    _ ≤ q + q :=
      Nat.add_le_add (lowBoundarySet_card_le τ q N)
        (highBoundarySet_card_le q N)
    _ = 2 * q := by omega

private theorem capturedStartSet_subset_range
    (τ : ℕ → ℕ) (hτ : StrictMono τ) (q N : ℕ) :
    capturedStartSet τ q N ⊆ Finset.range N := by
  classical
  intro i hi
  rcases Finset.mem_image.mp hi with ⟨p, hp, rfl⟩
  exact Finset.mem_range.mpr
    (anchorStart_lt_cutoff_of_valid τ hτ hp)

private theorem physicalDeviation_eq_zero_of_outside
    {b q : ℕ} (P : LetterDistribution b)
    (τ : ℕ → ℕ) (hτ : StrictMono τ)
    (y : ℕ → Fin b) (_hq : 0 < q)
    (N : ℕ) (w : Fin q → Fin b) {i : ℕ}
    (hi : i ∈ Finset.range N)
    (hcaptured : i ∉ capturedStartSet τ q N)
    (hboundary : i ∉ boundaryStartSet τ q N) :
    physicalDeviation P τ y i w = 0 := by
  have hnone : ∀ r : Fin q, i + r.val ∉ Set.range τ := by
    intro r hrange
    rcases hrange with ⟨j, hj⟩
    let k : ℕ := rangeOneCount τ i
    have hkj : k ≤ j := by
      by_contra hnot
      have hjk : j < k := Nat.lt_of_not_ge hnot
      have htauj : τ j < i := by
        apply (selectorIndex_lt_rangeOneCount_iff τ hτ j i).1
        simpa [k] using hjk
      rw [hj] at htauj
      omega
    have hitauk : i ≤ τ k := by
      by_contra hnot
      have htauk : τ k < i := Nat.lt_of_not_ge hnot
      have hklt : k < rangeOneCount τ i :=
        (selectorIndex_lt_rangeOneCount_iff τ hτ k i).2 htauk
      simp [k] at hklt
    have htaukle : τ k ≤ τ j := hτ.monotone hkj
    rw [hj] at htaukle
    have htaukWindow : τ k < i + q := by
      omega
    have hkpos : 0 < k := by
      by_contra hnot
      have hkzero : k = 0 := Nat.eq_zero_of_not_pos hnot
      have hlow : i ∈ lowBoundarySet τ q N := by
        apply Finset.mem_filter.mpr
        refine ⟨hi, ?_, ?_⟩
        · simpa [hkzero] using hitauk
        · simpa [hkzero] using htaukWindow
      apply hboundary
      simpa [boundaryStartSet] using
        Finset.mem_union_left (highBoundarySet q N) hlow
    have hnotHigh : i ∉ highBoundarySet q N := by
      intro hhigh
      apply hboundary
      simpa [boundaryStartSet] using
        Finset.mem_union_right (lowBoundarySet τ q N) hhigh
    have hiqN : i + q ≤ N := by
      by_contra hnot
      have hhigh : i ∈ highBoundarySet q N := by
        apply Finset.mem_filter.mpr
        exact ⟨hi, Nat.lt_of_not_ge hnot⟩
      exact hnotHigh hhigh
    have htaukN : τ k < N := lt_of_lt_of_le htaukWindow hiqN
    have hkcountN : k < rangeOneCount τ N :=
      (selectorIndex_lt_rangeOneCount_iff τ hτ k N).2 htaukN
    have hanchorIndex : k - 1 < rangeOneCount τ N - 1 := by
      omega
    have hkminus : k - 1 < k := by omega
    have hpreIndex : k - 1 < rangeOneCount τ i := by
      simpa [k] using hkminus
    have hprev : τ (k - 1) < i :=
      (selectorIndex_lt_rangeOneCount_iff τ hτ (k - 1) i).1 hpreIndex
    have haLt : τ k - i < q := by omega
    let a : Fin q := ⟨τ k - i, haLt⟩
    have haStart : a.val ≤ τ k := by
      dsimp [a]
      omega
    have haFirst : a.val < selectorGap τ (k - 1) := by
      dsimp [a]
      unfold selectorGap
      have hindex : k - 1 + 1 = k := by omega
      rw [hindex]
      omega
    have hpValid : (k - 1, a) ∈ validAnchorSet τ q N := by
      apply (mem_validAnchorSet_iff τ q N (k - 1, a)).2
      have hindex : k - 1 + 1 = k := by omega
      simpa [hindex] using
        (show k - 1 < rangeOneCount τ N - 1 ∧
            a.val ≤ τ k ∧ a.val < selectorGap τ (k - 1) from
          ⟨hanchorIndex, haStart, haFirst⟩)
    have hstartEq : anchorStart τ (k - 1, a) = i := by
      unfold anchorStart
      dsimp [a]
      have hindex : k - 1 + 1 = k := by omega
      rw [hindex]
      omega
    have hmemCaptured : i ∈ capturedStartSet τ q N := by
      unfold capturedStartSet
      exact Finset.mem_image.mpr ⟨(k - 1, a), hpValid, hstartEq⟩
    exact (hcaptured hmemCaptured).elim
  unfold physicalDeviation
  rw [fillWindowExpectation_of_no_selected P τ y i w hnone]
  simp

private theorem physicalDeviation_sum_remainder_bound
    {b q : ℕ} (P : LetterDistribution b)
    (τ : ℕ → ℕ) (hτ : StrictMono τ)
    (y : ℕ → Fin b) (hq : 0 < q)
    (N : ℕ) (w : Fin q → Fin b) :
    |(∑ i ∈ Finset.range N, physicalDeviation P τ y i w) -
        ∑ i ∈ capturedStartSet τ q N, physicalDeviation P τ y i w| ≤
      ((2 * q : ℕ) : ℝ) := by
  classical
  let starts : Finset ℕ := Finset.range N
  let captured : Finset ℕ := capturedStartSet τ q N
  let boundary : Finset ℕ := boundaryStartSet τ q N
  let deviation : ℕ → ℝ := fun i => physicalDeviation P τ y i w
  have hsubset : captured ⊆ starts := by
    intro i hi
    have hiMem : i ∈ capturedStartSet τ q N := by
      simpa [captured] using hi
    have : i ∈ Finset.range N :=
      capturedStartSet_subset_range τ hτ q N hiMem
    simpa [starts] using this
  have hsplit :
      (∑ i ∈ starts \ captured, deviation i) +
          ∑ i ∈ captured, deviation i =
        ∑ i ∈ starts, deviation i := by
    exact Finset.sum_sdiff hsubset
  have hdiff :
      (∑ i ∈ starts, deviation i) -
          ∑ i ∈ captured, deviation i =
        ∑ i ∈ starts \ captured, deviation i := by
    linarith
  rw [hdiff]
  calc
    |∑ i ∈ starts \ captured, deviation i| ≤
        ∑ i ∈ starts \ captured, |deviation i| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ starts \ captured,
        if i ∈ boundary then (1 : ℝ) else 0 := by
      apply Finset.sum_le_sum
      intro i hi
      by_cases hiboundary : i ∈ boundary
      · have hbound := abs_physicalDeviation_le_one P τ y i w
        simpa [deviation, hiboundary] using hbound
      · have hiParts := Finset.mem_sdiff.mp hi
        have hzero :=
          physicalDeviation_eq_zero_of_outside
            P τ hτ y hq N w
            (by simpa [starts] using hiParts.1)
            (by simpa [captured] using hiParts.2)
            (by simpa [boundary] using hiboundary)
        simp [deviation, hiboundary, hzero]
    _ = ((((starts \ captured).filter fun i => i ∈ boundary).card : ℕ) : ℝ) :=
      sum_mem_indicator_eq_card (starts \ captured) boundary
    _ ≤ (boundary.card : ℝ) := by
      apply Nat.cast_le.mpr
      apply Finset.card_le_card
      intro i hi
      exact (Finset.mem_filter.mp hi).2
    _ ≤ ((2 * q : ℕ) : ℝ) := by
      apply Nat.cast_le.mpr
      simpa [boundary] using boundaryStartSet_card_le τ q N

/-- The expected count differs from the complete selected-anchor correction
sum by at most the fixed boundary constant.  This is the finite boundary
estimate in Kamae (1973), statement (4.9), pp. 142–147. -/
theorem expectedWordCount_anchor_bound
    {b q : ℕ} (P : LetterDistribution b)
    (τ : ℕ → ℕ) (hτ : StrictMono τ)
    (y : ℕ → Fin b) (hq : 0 < q) (N : ℕ)
    (w : Fin q → Fin b) :
    |expectedWordCount P τ y N w -
        (N : ℝ) * P.wordMass (List.ofFn w) -
        anchorCorrectionSum P τ y hq N w| ≤ anchorBoundary q := by
  rw [expectedWordCount_sub_baseline_eq_sum P τ y N w,
    anchorCorrectionSum_eq_anchorIndexSum P τ y hq N w]
  have hvalid :=
    validAnchor_sum_eq_captured_sum P τ hτ y hq N w
  have hphysical :=
    physicalDeviation_sum_remainder_bound P τ hτ y hq N w
  have hanchor :=
    anchorTerm_sum_remainder_bound P τ hτ y hq N w
  have hsecond :
      |(∑ i ∈ capturedStartSet τ q N, physicalDeviation P τ y i w) -
          ∑ p ∈ anchorIndexSet τ q N, anchorTerm P τ y hq w p| ≤
        ((q * q : ℕ) : ℝ) := by
    rw [← hvalid, abs_sub_comm]
    exact hanchor
  have hrewrite :
      (∑ i ∈ Finset.range N, physicalDeviation P τ y i w) -
          ∑ p ∈ anchorIndexSet τ q N, anchorTerm P τ y hq w p =
        ((∑ i ∈ Finset.range N, physicalDeviation P τ y i w) -
            ∑ i ∈ capturedStartSet τ q N,
              physicalDeviation P τ y i w) +
          ((∑ i ∈ capturedStartSet τ q N,
              physicalDeviation P τ y i w) -
            ∑ p ∈ anchorIndexSet τ q N,
              anchorTerm P τ y hq w p) := by
    ring
  have htriangle :
      |(∑ i ∈ Finset.range N, physicalDeviation P τ y i w) -
          ∑ p ∈ anchorIndexSet τ q N, anchorTerm P τ y hq w p| ≤
        ((2 * q : ℕ) : ℝ) + ((q * q : ℕ) : ℝ) := by
    rw [hrewrite]
    exact (abs_add_le _ _).trans (add_le_add hphysical hsecond)
  calc
    |(∑ i ∈ Finset.range N, physicalDeviation P τ y i w) -
        ∑ p ∈ anchorIndexSet τ q N, anchorTerm P τ y hq w p| ≤
      ((2 * q : ℕ) : ℝ) + ((q * q : ℕ) : ℝ) := htriangle
    _ ≤ (anchorBoundary q : ℝ) := by
      have hqNat : 1 ≤ q := Nat.succ_le_iff.mpr hq
      have hqReal : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hqNat
      have hmul :
          0 ≤ (q : ℝ) * ((q : ℝ) - 1) :=
        mul_nonneg (Nat.cast_nonneg q) (sub_nonneg.mpr hqReal)
      simp only [anchorBoundary, Nat.cast_add, Nat.cast_mul,
        Nat.cast_ofNat]
      nlinarith

/-- Removing one from the number of selected positions below the physical
cutoff still tends to infinity.  This is the anchor-length cofinality used in
Kamae (1973), statement (4.9), pp. 142–147. -/
theorem anchorLength_tendsto_atTop
    (τ : ℕ → ℕ) (hτ : StrictMono τ) :
    Filter.Tendsto (fun N => rangeOneCount τ N - 1)
      Filter.atTop Filter.atTop := by
  refine tendsto_atTop.2 ?_
  intro M
  filter_upwards [
    (rangeOneCount_tendsto_atTop τ hτ).eventually
      (eventually_ge_atTop (M + 1))] with N hN
  omega

end

end Agafonov.Kamae1973
