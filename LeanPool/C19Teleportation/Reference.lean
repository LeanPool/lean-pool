/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

module

public import LeanPool.C19Teleportation.Privacy
public import LeanPool.C19Teleportation.Converse

/-! # Preservation of arbitrary finite reference correlations -/

@[expose] public section

noncomputable section

namespace C19Teleportation

open LeanDirac (UniformCell2 CubicalCell8 LatticeMomentum)
open C19Bell
open C19Bell.OneWord (Coeff)
open Complex (I)
open scoped ComplexConjugate

/-- A reference index and an input spin. Rows need not be proportional. -/
abbrev Register (n : ℕ) := Fin n → UniformCell2

/-- Total input weight, including every reference row. -/
def mass {n : ℕ} (V : Register n) : ℝ := ∑ r, weight (V r)

/-- The classical label is shared by all rows. No measurement of the
reference index is made. -/
def tagged {n : ℕ} (z y : ℂ) (V : Register n) (a : Fin 4) : Register n :=
  fun r => branch z y (V r) a

/-- Apply a single correction uniformly across the reference. -/
def output {n : ℕ} (z y : ℂ) (V : Register n) (a : Fin 4) : Register n :=
  fun r => rotor a (tagged z y V a r)

/-- Reference matrix obtained by tracing out the input spin. -/
def marginal {n : ℕ} (V : Register n) (r s : Fin n) : ℂ :=
  innerSpin (V r) (V s)

/-- Joint matrix after tracing out the label. -/
def mixture {n : ℕ} (F : Fin 4 → Register n) (r s : Fin n) (i j : Fin 2) : ℂ :=
  ∑ a, F a r i * conj (F a s j)

theorem reference_weight {n : ℕ} {z y : ℂ} (hz : balanced z) (hy : balanced y)
    (V : Register n) (a : Fin 4) : mass (tagged z y V a) = mass V / 4 := by
  simp only [mass, tagged, quarter hz hy, Finset.sum_div]

theorem reference_sum {n : ℕ} {z y : ℂ} (hz : balanced z) (hy : balanced y)
    (V : Register n) : (∑ a, mass (tagged z y V a)) = mass V := by
  simp only [reference_weight hz hy, Fin.sum_univ_four]
  ring

/-- The full unrevealed state factors into the reference marginal and
the maximally mixed spin. This includes off-diagonal reference entries. -/
theorem decoupling {n : ℕ} {z y : ℂ} (hz : balanced z) (hy : balanced y)
    (V : Register n) (r s : Fin n) (i j : Fin 2) :
    mixture (tagged z y V) r s i j =
      if i = j then marginal V r s / 2 else 0 :=
  before_message hz hy (V r) (V s) i j

theorem reference_phase {n : ℕ} (z y : ℂ) (V : Register n) (a : Fin 4) :
    (2 : ℂ) • output z y V a = residual z y • V := by
  funext r
  exact common_phase z y (V r) a

theorem reference_recovery {n : ℕ} {z y : ℂ} (hz : balanced z) (hy : balanced y)
    (V : Register n) (a : Fin 4) :
    conj (residual z y) • ((2 : ℂ) • output z y V a) = V := by
  rw [reference_phase, smul_smul, residual_unit hz hy, one_smul]

/-- Exact recovery of joint coherences even if the classical message is
discarded immediately after the conditional turn. -/
theorem reference_channel {n : ℕ} {z y : ℂ} (hz : balanced z) (hy : balanced y)
    (V : Register n) (r s : Fin n) (i j : Fin 2) :
    mixture (output z y V) r s i j = V r i * conj (V s j) :=
  congrFun (congrFun (after_message hz hy (V r) (V s)) i) j

theorem trace_unchanged {n : ℕ} {z y : ℂ} (hz : balanced z) (hy : balanced y)
    (V : Register n) (r s : Fin n) :
    (∑ i, mixture (tagged z y V) r s i i) = marginal V r s := by
  simp only [decoupling hz hy, ite_true, Fin.sum_univ_two]
  ring

theorem corrected_trace {n : ℕ} {z y : ℂ} (hz : balanced z) (hy : balanced y)
    (V : Register n) (r s : Fin n) :
    (∑ i, mixture (output z y V) r s i i) = marginal V r s := by
  simp only [reference_channel hz hy, marginal, innerSpin]

/-- Discarding the reference leaves no information at the receiver. -/
theorem receiver_only {n : ℕ} {z y : ℂ} (hz : balanced z) (hy : balanced y)
    (V : Register n) (i j : Fin 2) :
    (∑ r, mixture (tagged z y V) r r i j) =
      if i = j then (mass V : ℂ) / 2 else 0 := by
  by_cases e : i = j
  · simp [decoupling hz hy, e, marginal, weight_inner, mass, Finset.sum_div]
  · simp [decoupling hz hy, e]

/-- Entanglement swapping in the matched convention. The surviving two
indices are the old reference and the receiver. -/
theorem swap_pair {z : ℂ} (hz : balanced z) (p : ℂ) (a : Fin 4) :
    (-2 : ℂ) • output z z (pair p) a = pair p := by
  funext r
  exact recover hz (pair p r) a

theorem swap_nonproduct {z p : ℂ} (hz : balanced z) (hp : balanced p)
    (a : Fin 4) (u v : UniformCell2) :
    (-2 : ℂ) • output z z (pair p) a ≠ productPair u v := by
  rw [swap_pair hz]
  exact nonproduct hp u v

end C19Teleportation
