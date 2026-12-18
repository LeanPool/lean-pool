/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/- Adapted from the MIT-licensed LeanDarkMatterDerivation. -/
module

public import LeanPool.C19ClockBias.ForwardCost

/-! # Strict comparison of signed regional estimate and forward energy -/

@[expose] public section

noncomputable section
namespace Dent.Transient
open LeanEinstein LeanEinstein.V37Substrate Stage1Native Stage1Native.SharedAction
open scoped BigOperators ComplexConjugate Topology
open Filter
open Dent.Dynamic (inside inc outer)

/-- Integer numerator of 722 times the quadratic energy coefficient.
The two terms count forward material velocity and outgoing area bonds. -/
def motion (a : Col) (i : Site) :=
  4 * (line (A a.u) i ^ 2 + line (A a.v) i ^ 2)

/-- Neighbour material contribution to the leading area energy. -/
def edges (a : Col) (i : Site) : ℤ :=
  ∑ d : C19Neighbor, (if d.val < 6 then (2 : ℤ) else 1) *
    (line a.u (nb i d) ^ 2 + line a.v (nb i d) ^ 2)

/-- Leading site energy scaled by 722, retaining the forward kinetic cost. -/
def numerator (a : Col) (i : Site) := motion a i + 361 * edges a i

/-- Regional sum of the scaled leading energy coefficients. -/
def bill (a : Col) := numerator a Dent.O + ∑ d, numerator a (nb Dent.O d)

/-- Compute the needed forward velocity from the very next free step. -/
theorem forward {i : Site} (hi : inside 1 i) :
    361^2 * wt ((series 38 0).p i) = (motion w37 i : ℝ) := by
  have h37 (j : Site) (e : inside 2 j) := c37 j (inc e (by decide))
  have pr : (lap (series 37 0).p i).re = line (A w37.u) i := by
    have t := lift_lap hi (series 37 0).p (line w37.u) 1 Complex.reLm
      (fun j e => by rw [one_mul]; exact (h37 j e).1)
    rw [one_mul, line_lap] at t
    exact t
  have pi : (lap (series 37 0).p i).im = line (A w37.v) i := by
    have t := lift_lap hi (series 37 0).p (line w37.v) 1 Complex.imLm
      (fun j e => by rw [one_mul]; exact (h37 j e).2.1)
    rw [one_mul, line_lap] at t
    exact t
  obtain ⟨_, _, b, c⟩ := quietLayers hi
  have eq : series 38 0 = advance 0 (series 36 0) (series 37 0) := by
    simp only [series, solution]
  obtain ⟨x, y, _⟩ := scalar_step (series 36 0) (series 37 0) i
  rw [← eq, b, c, pr] at x
  rw [← eq, b, c, pi] at y
  simp only [Complex.zero_re, Complex.zero_im, sub_zero, mul_zero, zero_sub] at x y
  rw [wt, Complex.normSq_apply, ← sq, ← sq, mul_add, ← mul_pow, ← mul_pow, x, y, motion]
  push_cast
  ring

theorem edgeSum {i : Site} (hi : inside 1 i) :
    (∑ d, c19Weight d * wt ((series 37 0).p (nb i d))) = (edges w37 i : ℝ) := by
  rw [edges, Int.cast_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  obtain ⟨x, y, _⟩ := c37 _ (inc (outer hi d) (by decide))
  simp [wt, Complex.normSq_apply, x, y, c19Weight, LeanDirac.c19Weight, sq]

theorem costNumerator {i : Site} (hi : inside 1 i) :
    722 * cost 0 (series 37 0) (series 38 0) i = (numerator w37 i : ℝ) := by
  rw [cost_zero _ _ _ (quietLayers hi).2.2.2, forward hi, edgeSum hi, numerator]
  push_cast
  rfl

theorem bill_eq : 722 * ledger 37 0 = (bill w37 : ℝ) := by
  have o : inside 0 Dent.O := by simp [inside, Dent.O]
  rw [ledger, gather, mul_add, costNumerator (inc o (by decide)), Finset.mul_sum, bill,
    Int.cast_add, Int.cast_sum]
  exact congrArg (_ + ·) (Finset.sum_congr rfl fun j _ => costNumerator (outer o j))

theorem comparisonCodes :
    0 < bill w37 ∧
    49034 * (361 : ℤ)^37 * bill w37 < 722 * net w37 ∧
    722 * net w37 < 49035 * (361 : ℤ)^37 * bill w37 := by
  simp only [bill, net, numerator, edges, C19Neighbor, Fin.sum_univ_succ]
  decide +kernel

attribute [local irreducible] bill net normalized ledger track measuredEnergy measuredEstimate

theorem strictMargin :
    0 < ledger 37 0 ∧ 49034 * ledger 37 0 < normalized 37 0 ∧
      normalized 37 0 < 49035 * ledger 37 0 := by
  obtain ⟨a, b, c⟩ := comparisonCodes
  have l := bill_eq
  have n := evaluated c37 (by decide)
  have pos : (0 : ℝ) < 722 * 361^37 := by positivity
  have ee : (722 * 361^37 : ℝ) * ledger 37 0 = 361^37 * (bill w37 : ℝ) := by
    rw [← l]; ring
  have en : (722 * 361^37 : ℝ) * normalized 37 0 = 722 * (net w37 : ℝ) := by
    rw [mul_assoc, n]
  refine ⟨?_, ?_, ?_⟩
  · apply pos_of_mul_pos_right _ (by norm_num : (0 : ℝ) ≤ 722)
    rw [l]; exact_mod_cast a
  · apply lt_of_mul_lt_mul_left _ pos.le
    rw [en, mul_left_comm, ee, ← mul_assoc]
    exact_mod_cast b
  · apply lt_of_mul_lt_mul_left _ pos.le
    rw [en, mul_left_comm, ee, ← mul_assoc]
    exact_mod_cast c

/-- Exact nonzero-amplitude bounds for the same two reconstructed readings. -/
theorem ratioBand : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < t →
    0 < measuredEnergy t 37 ∧
    49034 * measuredEnergy t 37 < measuredEstimate t 37 ∧
    measuredEstimate t 37 < 49035 * measuredEnergy t 37 := by
  obtain ⟨a, b, c⟩ := strictMargin
  filter_upwards [opens (ledger_cont 37) a,
    rising ((ledger_cont 37).const_mul 49034) (regular 37) b,
    rising (regular 37) ((ledger_cont 37).const_mul 49035) c] with t u v w ht
  rw [ledger_eq, (observer t 37).1, factor, mul_left_comm 49034, mul_left_comm 49035]
  have z := sq_pos_of_pos ht
  exact ⟨mul_pos z u, mul_lt_mul_of_pos_left v z, mul_lt_mul_of_pos_left w z⟩

theorem regionalSurplus : ∀ᶠ t in 𝓝[>] (0 : ℝ),
    measuredEnergy t 37 < measuredEstimate t 37 := by
  have p : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  filter_upwards [p, ratioBand.filter_mono nhdsWithin_le_nhds] with t ht h
  obtain ⟨a, b, _⟩ := h ht
  linarith only [a, b]

end Dent.Transient
