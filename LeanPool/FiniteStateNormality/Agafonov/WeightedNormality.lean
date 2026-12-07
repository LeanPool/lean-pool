/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

module

public import LeanPool.FiniteStateNormality.Agafonov.UniformFrequency

/-!
# Bernoulli normality without a full-support hypothesis

The symbol distribution may vanish.  In particular, none of the definitions or
lemmas in this file assumes `0 < α a`.  Counts use the existing start-position
convention; `stepBlockCount` counts a prescribed number of sampled positions.
-/

@[expose] public section


namespace Agafonov
open Filter Topology
open scoped BigOperators

/-- A probability vector on the finite alphabet, including its boundary. -/
structure LetterDistribution (b : ℕ) where
  /-- Probability assigned to a letter by the reference law. -/
  prob : Fin b → ℝ
  nonneg : ∀ a, 0 ≤ prob a
  sum_eq_one : ∑ a, prob a = 1

namespace LetterDistribution
variable {b : ℕ}

/-- Product probability of a finite word.  The empty word has probability one. -/
def wordMass (α : LetterDistribution b) (w : List (Fin b)) : ℝ :=
  (w.map α.prob).prod

@[simp] theorem wordMass_nil (α : LetterDistribution b) : α.wordMass [] = 1 := rfl

@[simp] theorem wordMass_cons (α : LetterDistribution b) (a : Fin b) (w : List (Fin b)) :
    α.wordMass (a :: w) = α.prob a * α.wordMass w := rfl

@[simp] theorem wordMass_append (α : LetterDistribution b) (u v : List (Fin b)) :
    α.wordMass (u ++ v) = α.wordMass u * α.wordMass v := by
  simp [wordMass]

theorem wordMass_nonneg (α : LetterDistribution b) (w : List (Fin b)) :
    0 ≤ α.wordMass w := by
  induction w with
  | nil => simp
  | cons a w ih => exact mul_nonneg (α.nonneg a) ih

@[simp] theorem wordMass_ofFn (α : LetterDistribution b) {k : ℕ} (w : Fin k → Fin b) :
    α.wordMass (List.ofFn w) = ∏ i, α.prob (w i) := by
  simp [wordMass, List.map_ofFn, List.prod_ofFn]

/-- The word probabilities at each fixed length form a probability vector.
Huang, Lutz, Mayordomo, Stull (2021), ADSD, Equation (6) (part). -/
theorem sum_wordMass (α : LetterDistribution b) (k : ℕ) :
    ∑ w : Fin k → Fin b, α.wordMass (List.ofFn w) = 1 := by
  simp_rw [wordMass_ofFn]
  have h := Finset.prod_univ_sum (fun _ : Fin k => (Finset.univ : Finset (Fin b)))
    (fun (_ : Fin k) (a : Fin b) => α.prob a)
  simpa [α.sum_eq_one] using h.symm

theorem prob_le_one (α : LetterDistribution b) (a : Fin b) : α.prob a ≤ 1 := by
  rw [← α.sum_eq_one]
  exact Finset.single_le_sum (fun a _ => α.nonneg a) (Finset.mem_univ a)

theorem wordMass_le_one (α : LetterDistribution b) (w : List (Fin b)) :
    α.wordMass w ≤ 1 := by
  induction w with
  | nil => simp
  | cons a w ih =>
    rw [wordMass_cons]
    exact le_trans (mul_le_mul_of_nonneg_left ih (α.nonneg a)) (by simpa using α.prob_le_one a)

/-- A word containing a zero-probability letter has zero probability. -/
theorem wordMass_eq_zero_of_mem (α : LetterDistribution b) {a : Fin b}
    (ha : α.prob a = 0) {w : List (Fin b)} (haw : a ∈ w) : α.wordMass w = 0 := by
  induction w with
  | nil => simp at haw
  | cons c w ih =>
    rcases List.mem_cons.mp haw with rfl | haw
    · simp [ha]
    · simp [ih haw]

/-- Uniform letter weights recover the classical base-`b` word probability. -/
noncomputable def uniform (b : ℕ) (hb : 0 < b) : LetterDistribution b where
  prob _ := (b : ℝ)⁻¹
  nonneg _ := by positivity
  sum_eq_one := by simp [Nat.ne_of_gt hb]

@[simp] theorem uniform_wordMass (b : ℕ) (hb : 0 < b) (w : List (Fin b)) :
    (uniform b hb).wordMass w = ((b : ℝ) ^ w.length)⁻¹ := by
  simp [wordMass, uniform]

end LetterDistribution

/-- Bernoulli sliding normality for an arbitrary probability vector. -/
def IsWeightedNormal {b : ℕ} (α : LetterDistribution b) (x : ℕ → Fin b) : Prop :=
  ∀ w : List (Fin b),
    Tendsto (fun n : ℕ => (blockCount x w n : ℝ) / n) atTop (𝓝 (α.wordMass w))

/-- The new definition specializes exactly to the existing uniform definition.
Huang, Lutz, Mayordomo, Stull (2021), ADSD, II-C definition (4). -/
theorem isWeightedNormal_uniform_iff {b : ℕ} (hb : 0 < b) (x : ℕ → Fin b) :
    IsWeightedNormal (LetterDistribution.uniform b hb) x ↔ IsNormal x := by
  simp only [IsWeightedNormal, LetterDistribution.uniform_wordMass,
    isNormal_iff_blockFrequency_tendsto hb]

/-- Sliding normality evaluates every observable of a fixed-length word. -/
theorem IsWeightedNormal.windowAverage_tendsto {b : ℕ} {α : LetterDistribution b}
    {x : ℕ → Fin b} (hx : IsWeightedNormal α x) (k : ℕ) (F : List (Fin b) → ℝ) :
    Tendsto
      (fun n : ℕ => (∑ i ∈ Finset.range n, F (prefixList (fun j => x (i + j)) k)) / n)
      atTop (𝓝 (∑ w : Fin k → Fin b, α.wordMass (List.ofFn w) * F (List.ofFn w))) := by
  have h := tendsto_finsetSum (Finset.univ : Finset (Fin k → Fin b))
    (fun w _ => Filter.Tendsto.mul_const (F (List.ofFn w)) (hx (List.ofFn w)))
  convert h using 1
  funext n
  rw [windowSum_eq_blockCounts]
  simp only [div_eq_mul_inv, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro w _
  ring

/-- Niven's finite-family limit lemma, with a nonuniform vector of target values. -/
theorem finite_frequency_tendsto_of_weighted_upper {ι : Type*} [Fintype ι]
    (f : ℕ → ι → ℝ) (p : ι → ℝ)
    (hsum : ∀ n : ℕ, 1 ≤ n → ∑ i, f n i = ∑ i, p i)
    (hupper : ∀ i : ι, ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → f n i < p i + ε) :
    ∀ i : ι, Tendsto (fun n => f n i) atTop (𝓝 (p i)) := by
  have hzero := finite_frequency_tendsto_of_upper
    (fun n i => f n i - p i) 0
    (by intro n hn; simp [Finset.sum_sub_distrib, hsum n hn])
    (by intro i ε hε; obtain ⟨N, hN⟩ := hupper i ε hε
        exact ⟨N, fun n hn => by have := hN n hn; linarith⟩)
  intro i
  simpa using (hzero i).add_const (p i)

/-- The lower-bound version used to conclude the Niven argument. -/
theorem finite_frequency_tendsto_of_weighted_lower {ι : Type*} [Fintype ι]
    (f : ℕ → ι → ℝ) (p : ι → ℝ)
    (hsum : ∀ n : ℕ, 1 ≤ n → ∑ i, f n i = ∑ i, p i)
    (hlower : ∀ i : ι, ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → p i - ε < f n i) :
    ∀ i : ι, Tendsto (fun n => f n i) atTop (𝓝 (p i)) := by
  have hneg := finite_frequency_tendsto_of_weighted_upper
    (fun n i => -f n i) (fun i => -p i)
    (by intro n hn; simpa using congrArg Neg.neg (hsum n hn))
    (by intro i ε hε; obtain ⟨N, hN⟩ := hlower i ε hε
        exact ⟨N, fun n hn => by have := hN n hn; linarith⟩)
  intro i
  simpa using (hneg i).neg

end Agafonov
