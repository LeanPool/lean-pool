/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Lift.Split
public import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
public import Mathlib.MeasureTheory.Measure.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Bound
import Mathlib.Tactic.NormNum

/-!
# Precision for recovering prescribed central coefficients

The unequal-product loop estimate yields bounded denominators.
The same precision recovers the exact integer on each prescribed edge.
-/

@[expose] public noncomputable section

open Complex MeasureTheory Filter Topology
open scoped ArithmeticFunction.vonMangoldt

namespace Chowla.PrimeTwist.Spectrum
open Finset
open scoped ComplexConjugate

open Chowla.Lift

variable {ι : Type*} [DecidableEq ι] {V : Finset ι} {E : Edges ι} {P : Finset ℕ}
  {d N M l : ℕ} {H U : ℝ}

/-- Size bound for the denominators supplied by the unequal-product loop. -/
def loopBound (l : ℕ) (U : ℝ) : ℝ := (U ^ l) ^ 2

/-- Size of a residual coefficient in physical coordinates. -/
def residueBound (l : ℕ) (U H : ℝ) : ℝ := 2 * l * loopBound l U * H

/-- The precision needed to separate two rational representatives.
The last summand also makes the prescribed integer unique. -/
def clearance (l : ℕ) (U H : ℝ) : ℝ :=
  loopBound l U ^ 2 * (H + 2 * U * residueBound l U H) + 2 * H

/-- Bounds on the labels, degrees, scales and accuracy used in the loop argument. -/
structure LoopBudget (E : Edges ι) (P : Finset ℕ) (V : Finset ι)
    (N M l : ℕ) (U H : ℝ) : Prop where
  labels : Labelling E P
  degree : ∀ y ∈ V, capacity l P.card ≤ (row E V y).card
  size : V.card < P.card ^ l
  first : 1 ≤ U
  power : ∀ p ∈ P, (p : ℝ) ^ N ≤ U
  scale : 0 ≤ H
  precision : clearance l U H < M

theorem LoopBudget.label_power (h : LoopBudget E P V N M l U H)
    (hd : d ≤ N) : ∀ p ∈ P, (p : ℝ) ^ d ≤ U := by
  intro p hp
  have h₁ : (1 : ℝ) ≤ p := by exact_mod_cast (h.labels.primes p hp).one_le
  exact (pow_le_pow_right₀ h₁ hd).trans (h.power p hp)

theorem LoopBudget.small (h : LoopBudget E P V N M l U H) (hd : 0 < d) :
    0 < (M : ℝ) ^ d ∧ 2 * (H / (M : ℝ) ^ d) < 1 ∧
    loopBound l U ^ 2 * (H / (M : ℝ) ^ d +
      2 * U * (2 * l * loopBound l U * (H / (M : ℝ) ^ d))) < 1 := by
  have hu : 0 < U := zero_lt_one.trans_le h.first
  have hh := h.scale
  have he : 0 ≤ loopBound l U ^ 2 * (H + 2 * U * residueBound l U H) := by
    unfold residueBound loopBound; positivity
  have hM : (0 : ℝ) < M := by
    exact lt_of_le_of_lt (by unfold clearance; linarith) h.precision
  have hm : (1 : ℝ) ≤ M := by
    have : 0 < M := by exact_mod_cast hM
    exact_mod_cast this
  have hprec : clearance l U H < (M : ℝ) ^ d :=
    h.precision.trans_le (by simpa using pow_le_pow_right₀ hm hd)
  have hp : 0 < (M : ℝ) ^ d := by positivity
  refine ⟨hp, ?_, ?_⟩
  · rw [← mul_div_assoc, div_lt_one hp]
    unfold clearance at hprec
    linarith
  · rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, ← mul_div_assoc, div_lt_one hp]
    exact lt_of_le_of_lt (le_add_of_nonneg_right (by positivity)) hprec

/-- Closeness to one specified integer and to a second integer implies
they agree, as soon as the two error bars have total length below one. -/
theorem prescribed_integer {a b ε : ℝ} {m : ℤ} (ha : |a - m| ≤ ε) (hb : Near b 0)
    (hab : |a - b| ≤ ε) (hε : 2 * ε < 1) : b = m := by
  obtain ⟨n, rfl⟩ := Near.exact_iff.mp hb
  have h : n - m = 0 := by
    apply Near.int_eq_of_abs_lt
    rw [Int.cast_sub]
    rw [abs_le] at ha hab
    exact abs_lt.mpr ⟨by linarith, by linarith⟩
  exact congrArg (fun r : ℤ => (r : ℝ)) (sub_eq_zero.mp h)

end Chowla.PrimeTwist.Spectrum
