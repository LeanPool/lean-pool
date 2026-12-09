/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

module

public import LeanPool.FiniteStateNormality.Agafonov.Kamae1973.Statements
public import LeanPool.FiniteStateNormality.Agafonov.Kamae1973.LimitProfiles
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Max
public import Mathlib.Order.Filter.AtTopBot.CountablyGenerated
public import Mathlib.Order.Interval.Finset.Nat

/-!
# Counting along a selector (Kamae 1973, Lemma 4.1)

Finite counting facts for the proof that Condition 4 implies Condition 2 in
T. Kamae, *Subsequences of normal sequences*, Israel J. Math. 16 (1973), Lemma 4.1
(p. 141):

* `rangeIndicator_count_below`: below `τ n` the range indicator of a strictly
  increasing `τ` has exactly `n` ones;
* `selectedBlockCount_at_image`: the number of selected physical starts below `τ n`
  whose next selected letters spell `w` equals `blockCount (x ∘ τ) w n`;
* `badStart_packing_bound`: selected starts whose next window of length `L` holds
  fewer than `q` selected positions number at most `(q - 1) * (N / L + 1)` below `N`.
-/

@[expose] public section



namespace Agafonov.Kamae1973

open Filter Topology
open scoped BigOperators

noncomputable section

/-- The range indicator is true exactly at positions in the selector range.  This is the
membership form of the selected counts in Kamae (1973), Theorem 3 (pp. 139–140) and
statement (4.9) (pp. 142–147). -/
theorem rangeIndicator_eq_true_iff (τ : ℕ → ℕ) (k : ℕ) :
    rangeIndicator τ k = true ↔ k ∈ Set.range τ := by
  classical
  simp [rangeIndicator]

/-- The number of values of `rangeIndicator τ` equal to `true` below a cutoff. -/
def rangeOneCount (τ : ℕ → ℕ) (N : ℕ) : ℕ :=
  ((Finset.range N).filter fun i => rangeIndicator τ i = true).card

/-- Below `τ n`, a strictly increasing selector has exactly the range points
`τ 0, …, τ (n-1)`. This is the counting identity used in Kamae 1973,
Lemma 4.1 (p. 141). -/
theorem rangeIndicator_count_below {τ : ℕ → ℕ} (hτ : StrictMono τ) (n : ℕ) :
    rangeOneCount τ (τ n) = n := by
  classical
  have hset :
      (Finset.range (τ n)).filter (fun i => rangeIndicator τ i = true) =
        (Finset.range n).image τ := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
    constructor
    · rintro ⟨hi, hit⟩
      have hirange : i ∈ Set.range τ := by
        simpa [rangeIndicator] using hit
      rcases hirange with ⟨j, rfl⟩
      exact ⟨j, (hτ.lt_iff_lt).mp hi, rfl⟩
    · rintro ⟨j, hj, rfl⟩
      refine ⟨(hτ.lt_iff_lt).mpr hj, ?_⟩
      simp [rangeIndicator]
  unfold rangeOneCount
  rw [hset, Finset.card_image_of_injective _ hτ.injective, Finset.card_range]

private theorem card_filter_range_eq_countP (p : ℕ → Bool) (N : ℕ) :
    ((Finset.range N).filter fun i => p i = true).card =
      (List.range N).countP p := by
  induction N with
  | zero => simp
  | succ N ih =>
      cases hp : p N <;>
        simp [Finset.range_add_one, Finset.filter_insert, List.range_succ, ih, hp]

/-- Whether the selected output block beginning at output index `j` equals `w`. -/
def outputBlockHit {b : ℕ} (x : ℕ → Fin b) (τ : ℕ → ℕ)
    (w : List (Fin b)) (j : ℕ) : Bool :=
  prefixList (fun r => x (τ (j + r))) w.length == w

/-- Whether a physical position is a selected start whose following selected letters form `w`. -/
noncomputable def selectedStartHit {b : ℕ} (x : ℕ → Fin b) (τ : ℕ → ℕ)
    (w : List (Fin b)) (i : ℕ) : Bool :=
  @decide
    (∃ j : ℕ, τ j = i ∧
      prefixList (fun r => x (τ (j + r))) w.length = w)
    (Classical.propDecidable _)

/-- The full selector count, indexed by physical starts below `N`. -/
def selectedBlockCount {b : ℕ} (x : ℕ → Fin b) (τ : ℕ → ℕ)
    (w : List (Fin b)) (N : ℕ) : ℕ :=
  ((Finset.range N).filter fun i => selectedStartHit x τ w i = true).card

/-- At the physical cutoff `τ n`, the full selector count is exactly the ordinary
sliding block count of the selected sequence. This is the exact count identity in
Kamae 1973, Lemma 4.1 (p. 141). -/
theorem selectedBlockCount_at_image {b : ℕ} (x : ℕ → Fin b) (τ : ℕ → ℕ)
    (hτ : StrictMono τ) (w : List (Fin b)) (n : ℕ) :
    selectedBlockCount x τ w (τ n) =
      blockCount (fun i => x (τ i)) w n := by
  classical
  let good : Finset ℕ :=
    (Finset.range n).filter fun j => outputBlockHit x τ w j = true
  have hset :
      (Finset.range (τ n)).filter (fun i => selectedStartHit x τ w i = true) =
        good.image τ := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
    constructor
    · rintro ⟨hi, hhit⟩
      have hsel :
          ∃ j : ℕ, τ j = i ∧
            prefixList (fun r => x (τ (j + r))) w.length = w := by
        simpa [selectedStartHit] using hhit
      rcases hsel with ⟨j, hji, hword⟩
      subst i
      refine ⟨j, ?_, rfl⟩
      have hjn : j < n := (hτ.lt_iff_lt).mp hi
      have hout : outputBlockHit x τ w j = true := by
        simpa [outputBlockHit] using hword
      simpa [good] using And.intro hjn hout
    · rintro ⟨j, hj, hji⟩
      have hjParts : j < n ∧ outputBlockHit x τ w j = true := by
        simpa [good] using hj
      subst i
      refine ⟨(hτ.lt_iff_lt).mpr hjParts.1, ?_⟩
      have hword :
          prefixList (fun r => x (τ (j + r))) w.length = w := by
        simpa [outputBlockHit] using hjParts.2
      have hex :
          ∃ k : ℕ, τ k = τ j ∧
            prefixList (fun r => x (τ (k + r))) w.length = w :=
        ⟨j, rfl, hword⟩
      simpa [selectedStartHit] using hex
  calc
    selectedBlockCount x τ w (τ n) = good.card := by
      unfold selectedBlockCount
      rw [hset, Finset.card_image_of_injective _ hτ.injective]
    _ = blockCount (fun i => x (τ i)) w n := by
      simpa [good, outputBlockHit, blockCount] using
        (card_filter_range_eq_countP
          (fun j => outputBlockHit x τ w j) n)

/-- Number of `true` symbols in the half-open interval `[i,i+L)`. -/
def trueCountInWindow (t : ℕ → Bool) (i L : ℕ) : ℕ :=
  ((Finset.Ico i (i + L)).filter fun j => t j = true).card

/-- A selected start is bad when its next length-`L` physical window contains
fewer than `q` selected positions. -/
def IsBadStart (t : ℕ → Bool) (q L i : ℕ) : Prop :=
  t i = true ∧ trueCountInWindow t i L < q

instance (t : ℕ → Bool) (q L i : ℕ) : Decidable (IsBadStart t q L i) := by
  unfold IsBadStart
  infer_instance

/-- Bad selected starts below a physical cutoff. -/
def badStartSet (t : ℕ → Bool) (q L N : ℕ) : Finset ℕ :=
  (Finset.range N).filter fun i => IsBadStart t q L i

private theorem badStart_fiber_card_le (t : ℕ → Bool) (q L N : ℕ)
    (hL : 0 < L) (k : ℕ) :
    ((badStartSet t q L N).filter fun i => i / L = k).card ≤ q - 1 := by
  classical
  let F : Finset ℕ :=
    (badStartSet t q L N).filter fun i => i / L = k
  change F.card ≤ q - 1
  by_cases hF : F.Nonempty
  · let m : ℕ := F.min' hF
    have hmF : m ∈ F := by
      dsimp [m]
      exact Finset.min'_mem F hF
    have hmParts := Finset.mem_filter.mp hmF
    have hmSet : m ∈ badStartSet t q L N := hmParts.1
    have hmDiv : m / L = k := hmParts.2
    have hmData : m < N ∧ IsBadStart t q L m := by
      simpa [badStartSet] using hmSet
    have hmBad : IsBadStart t q L m := hmData.2
    have hsub :
        F ⊆ (Finset.Ico m (m + L)).filter (fun j => t j = true) := by
      intro i hi
      have hiParts := Finset.mem_filter.mp hi
      have hiSet : i ∈ badStartSet t q L N := hiParts.1
      have hiDiv : i / L = k := hiParts.2
      have hiData : i < N ∧ IsBadStart t q L i := by
        simpa [badStartSet] using hiSet
      have hmle : m ≤ i := by
        dsimp [m]
        exact Finset.min'_le F i hi
      have hlow : k * L ≤ m := by
        apply (Nat.le_div_iff_mul_le hL).mp
        rw [hmDiv]
      have hiq : i / L < k + 1 := by
        rw [hiDiv]
        omega
      have hiupper : i < (k + 1) * L :=
        (Nat.div_lt_iff_lt_mul hL).mp hiq
      rw [Nat.add_mul, one_mul] at hiupper
      have him : i < m + L := by omega
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_Ico.mpr ⟨hmle, him⟩, hiData.2.1⟩
    have hcard : F.card ≤ trueCountInWindow t m L := by
      simpa [trueCountInWindow] using Finset.card_le_card hsub
    have hlt : trueCountInWindow t m L < q := hmBad.2
    omega
  · have hcard : F.card = 0 := by
      apply Nat.eq_zero_of_not_pos
      intro hpos
      exact hF (Finset.card_pos.mp hpos)
    omega

/-- Every quotient block of length `L` contains at most `q-1` bad starts;
therefore the bad starts below `N` satisfy the packing bound used in Kamae 1973,
Lemma 4.1 (p. 141). -/
theorem badStart_packing_bound (t : ℕ → Bool) (q L N : ℕ) (hL : 0 < L) :
    (badStartSet t q L N).card ≤ (q - 1) * (N / L + 1) := by
  classical
  let s : Finset ℕ := badStartSet t q L N
  let blocks : Finset ℕ := Finset.range (N / L + 1)
  have hNbound : N ≤ (N / L + 1) * L := by
    rw [Nat.add_mul, one_mul]
    calc
      N = N / L * L + N % L := (Nat.div_add_mod' N L).symm
      _ ≤ N / L * L + L :=
        Nat.add_le_add_left (Nat.le_of_lt (Nat.mod_lt N hL)) _
  have hmap : (s : Set ℕ).MapsTo (fun i => i / L) (blocks : Set ℕ) := by
    intro i hi
    have hiData : i < N ∧ IsBadStart t q L i := by
      simpa [s, badStartSet] using hi
    have himul : i < (N / L + 1) * L :=
      lt_of_lt_of_le hiData.1 hNbound
    have hiq : i / L < N / L + 1 :=
      (Nat.div_lt_iff_lt_mul hL).mpr himul
    simpa [blocks] using hiq
  change s.card ≤ (q - 1) * (N / L + 1)
  calc
    s.card =
        ∑ k ∈ blocks, (s.filter fun i => i / L = k).card := by
      exact Finset.card_eq_sum_card_fiberwise hmap
    _ ≤ ∑ k ∈ blocks, (q - 1) := by
      refine Finset.sum_le_sum (fun k hk => ?_)
      simpa [s] using badStart_fiber_card_le t q L N hL k
    _ = (q - 1) * (N / L + 1) := by
      simp [blocks, Nat.mul_comm]

end

end Agafonov.Kamae1973
