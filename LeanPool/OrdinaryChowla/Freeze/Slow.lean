/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Freeze.Coordinates
public import LeanPool.OrdinaryChowla.Progressions.Nilpotent.BCHSmoothPartitionBudget
public import LeanPool.OrdinaryChowla.Progressions.Estimates.RationalPowerHeight
public import LeanPool.OrdinaryChowla.Progressions.Polynomial.PolynomialDensityBudget
import Mathlib.Tactic.Linarith

/-! # Metric estimates for the left polynomial factor -/

@[expose] public section
noncomputable section
open OAI.Erdos3 OAI.Erdos3.NilpotentLieBCHGroup
open scoped TensorProduct NNReal

namespace Chowla.Freeze

private def cost (s : ℕ) (p : ℝ) : ℝ :=
  p + 1 + (p + s * p) + (terms s : ℝ) + s

private lemma cost_bounds (s : ℕ) {p : ℝ} (hp : 0 ≤ p) :
    p + 1 ≤ cost s p ∧
    (terms s : ℝ) * Real.exp (p + s * p) ≤ Real.exp (cost s p) ∧
    (terms s : ℝ) * Real.exp (p + s * p) * s ≤ Real.exp (cost s p) := by
  have ht : (terms s : ℝ) ≤ Real.exp (terms s) := by linarith [Real.add_one_le_exp (terms s)]
  have hs : (s : ℝ) ≤ Real.exp s := by linarith [Real.add_one_le_exp s]
  have hu := mul_le_mul_of_nonneg_right ht (Real.exp_pos (p + s * p)).le
  have hsp : 0 ≤ (s : ℝ) * p := by positivity
  unfold cost
  refine ⟨by linarith [Nat.cast_nonneg (α := ℝ) (terms s), Nat.cast_nonneg (α := ℝ) s],
    hu.trans ?_, (mul_le_mul hu hs (Nat.cast_nonneg s) (by positivity)).trans ?_⟩
  · rw [← Real.exp_add, Real.exp_le_exp]
    linarith [Nat.cast_nonneg (α := ℝ) s]
  · rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
    linarith

theorem exists_slow (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {L : Type*} [LieRing L] [LieAlgebra ℚ L]
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
      {d : ℕ} (D : RationalFilteredNilmanifold L s d)
      (p H N : ℝ), 0 ≤ p → D.GeometryComplexityLE p → 0 < H → 0 < N →
      N ≤ Real.exp p * H → ∀ E : Poly D,
      D.filtration.PolynomialSlowBound D.basis wt (fun _ => H) (Real.exp p) E →
      (∀ x : ℕ, (x : ℝ) ≤ N → Bounded D (valAt D x E) (Real.exp ((p + C) ^ C))) ∧
      ∀ x y : ℕ, (x : ℝ) ≤ N → (y : ℝ) ≤ N → ∀ δ : ℝ, 0 ≤ δ → |(x : ℝ) - y| ≤ N * δ →
        letI := rightMetricSpace (hnil := D.filtration.realification.lowerCentralSeries_eq_bot)
          (D.basis.baseChange ℝ)
        dist (valAt D x E) (valAt D y E) ≤ Real.exp ((p + C) ^ C) * δ := by
  obtain ⟨a, _, hbch⟩ := exists_bchBoxMetricConstant_exp_bound s 1
  let X : Polynomial ℕ := Polynomial.X
  let U := X + 1 + (X + Polynomial.C s * X) + Polynomial.C (terms s) + Polynomial.C s
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget (U + (U + Polynomial.C a) ^ a)
  refine ⟨C, hC, ?_⟩
  intro L _ _ _ _ _ _ d D p H N hp hD hH hN hNH E hE
  let u := cost s p
  obtain ⟨hu, hsize, hdiff⟩ := cost_bounds s hp
  have hpu : p ≤ u := (le_add_of_nonneg_right zero_le_one).trans hu
  have hup := hp.trans hpu
  have htotal : u + (u + a) ^ a ≤ (p + C) ^ C := by
    simpa [U, X, u, cost, Polynomial.eval₂_pow] using hbudget p hp
  let B : ℝ≥0 := ⟨Real.exp u, (Real.exp_pos _).le⟩
  have hB : 1 ≤ B := Real.one_le_exp hup
  have hx (x : ℕ) (h : (x : ℝ) ≤ N) : Bounded D (valAt D x E) B :=
    fun k => (slow_size hp hH hN hNH hE h k).trans hsize
  have hb := hbch d ⌈Real.exp p⌉₊ B u hup (hD.1.trans hpu)
    ((ceil_exp_le_exp_add_one hp).trans (Real.exp_le_exp.mpr hu))
    (by rw [pow_one]; exact Real.exp_le_exp.mpr (by linarith : u ≤ u + 2))
  constructor
  · intro x h k
    exact (hx x h k).trans (Real.exp_le_exp.mpr
      ((le_add_of_nonneg_right (by positivity : 0 ≤ (u + a) ^ a)).trans htotal))
  intro x y hxn hyn δ hδ hxy
  have h := dist_le_bchBoxMetricConstant (D.basis.baseChange ℝ) (lieStructureConstants D.basis)
    (fun i j k => (realLieBasis_structure D.basis i j k).symm)
    (fun i j k => rationalHeightLE_ceil_exp (hD.2.2.1 i j k)) B hB
    (mul_nonneg (Real.exp_pos u).le hδ) (valAt D x E) (valAt D y E) (hx _ hxn) (hx _ hyn)
    (fun i => (slow_difference hp hH hN hNH hE hxn hyn hδ hxy i).trans
      (mul_le_mul_of_nonneg_right hdiff hδ))
  rw [Fintype.card_fin, ← mul_assoc] at h
  refine h.trans (mul_le_mul_of_nonneg_right ?_ hδ)
  refine (mul_le_mul_of_nonneg_right hb (Real.exp_pos u).le).trans ?_
  rw [← Real.exp_add, add_comm _ u]
  exact Real.exp_le_exp.mpr htotal

end Chowla.Freeze
