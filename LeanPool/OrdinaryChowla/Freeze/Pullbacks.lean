/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Freeze.Distortion
public import LeanPool.OrdinaryChowla.Freeze.Cover
public import LeanPool.OrdinaryChowla.Freeze.Period
public import LeanPool.OrdinaryChowla.Freeze.Slow
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! # One child model per denominator, selected before the trajectories -/

@[expose] public section
noncomputable section
open OAI.Erdos3
open scoped TensorProduct

namespace Chowla.Freeze

private theorem pullback_limits (a b c d : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ p : ℝ, 0 ≤ p →
      (p + a) ^ a ≤ (p + C) ^ C ∧ Real.exp ((p + b) ^ b) ≤ Real.exp ((p + C) ^ C) ∧
        ∃ M : ℕ, (M : ℝ) ≤ Real.exp ((p + C) ^ C) ∧
          Real.exp ((p + c) ^ c) ≤ M ∧ Real.exp ((p + d) ^ d) ≤ M := by
  let X : Polynomial ℕ := Polynomial.X
  let U := (X + Polynomial.C a) ^ a + (X + Polynomial.C b) ^ b +
    (X + Polynomial.C c) ^ c + (X + Polynomial.C d) ^ d
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget (U + 1)
  refine ⟨C, hC, fun p hp => ?_⟩
  let u := (p + a) ^ a + (p + b) ^ b + (p + c) ^ c + (p + d) ^ d
  have hu : 0 ≤ u := by unfold u; positivity
  have ha : 0 ≤ (p + a) ^ a := by positivity
  have hb : 0 ≤ (p + b) ^ b := by positivity
  have hc : 0 ≤ (p + c) ^ c := by positivity
  have hd : 0 ≤ (p + d) ^ d := by positivity
  have ht : u + 1 ≤ (p + C) ^ C := by simpa [U, X, u, Polynomial.eval₂_pow] using hbudget p hp
  refine ⟨?_, Real.exp_le_exp.mpr ?_, ⌈Real.exp u⌉₊,
    (ceil_exp_le_exp_add_one hu).trans (Real.exp_le_exp.mpr ht),
    (Real.exp_le_exp.mpr ?_).trans (Nat.le_ceil _),
    (Real.exp_le_exp.mpr ?_).trans (Nat.le_ceil _)⟩
  all_goals unfold u at *; linarith

theorem exists_pullbacks (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {K L : Type*} [LieRing K] [LieAlgebra ℚ K] [LieRing L] [LieAlgebra ℚ L]
      [TopologicalSpace (ℝ ⊗[ℚ] K)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] K)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] K)] [T2Space (ℝ ⊗[ℚ] K)]
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
      {d e : ℕ} (B : RationalFilteredNilmanifold K s e) (D : RationalFilteredNilmanifold L s d)
      (ι : K →ₗ⁅ℚ⁆ L) (p : ℝ),
      1 ≤ p → B.GeometryComplexityLE p → D.GeometryComplexityLE p →
      (∀ i j, rationalLogHeight (D.basis.repr (ι (B.basis j)) i) ≤ p) →
      ∀ q : ℕ, 0 < q → (q : ℝ) ≤ Real.exp p →
        ∃ E : RationalFilteredNilmanifold K s e,
          E.filtration = B.filtration ∧ E.basis = B.basis ∧
          E.GeometryComplexityLE ((p + C) ^ C) ∧
          ∃ t M : ℕ, 0 < t ∧ (t : ℝ) ≤ Real.exp ((p + C) ^ C) ∧ (M : ℝ) ≤ Real.exp ((p + C) ^ C) ∧
          ∀ hι : ∀ j x, x ∈ E.filtration.layer j → ι x ∈ D.filtration.layer j,
          ∀ N : ℕ, 0 < N → ∀ a r : Transport.Orbit D.filtration.realification,
            D.filtration.PolynomialSlowBound D.basis wt (fun _ => (N : ℝ)) (Real.exp p)
              (orbitCoord D a) →
            D.filtration.PolynomialRationalGrid D.basis wt q (orbitCoord D r) →
            Pullback E D ι hι N t M a r := by
  obtain ⟨A, _, hmodel⟩ := exists_cover s
  obtain ⟨B', _, hperiod⟩ := exists_period s
  obtain ⟨a, _, hslow⟩ := exists_slow s
  obtain ⟨b, _, hmaps⟩ := exists_maps s a
  obtain ⟨C, hC, hlimit⟩ := pullback_limits A B' a b
  refine ⟨C, hC, ?_⟩
  intro K L _ _ _ _ _ _ _ _ _ _ _ _ d e B D ι p hp hB hD hι q hq hqp
  have hp0 := zero_le_one.trans hp
  obtain ⟨hA, hB', M, hM, ha, hb⟩ := hlimit p hp0
  obtain ⟨E, hEF, hEb, hE, hcompat⟩ := hmodel B D ι p hp0 hB hD hι q hq hqp
  obtain ⟨t, ht, htb, hper⟩ := hperiod D p hp hD q hq hqp
  have hm := hmaps E D ι p hp0 hB.1 hD (by rw [hEb]; exact hι) q hcompat
  refine ⟨E, hEF, hEb, hE.mono E hA, t, M, ht, htb.trans hB', hM, ?_⟩
  intro hπ N hN A₀ R₀ hslowA hrat
  have hN' : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  obtain ⟨hs, hd⟩ := hslow D p N N hp0 hD hN' hN'
    (le_mul_of_one_le_left hN'.le (Real.one_le_exp hp0)) (orbitCoord D A₀) hslowA
  exact pullback_of_maps E D ι hπ A₀ R₀ hN ha hb hm
    (fun _ h => hs _ (Nat.cast_le.mpr h.le))
    (fun _ h _ k => hd _ _ (Nat.cast_le.mpr h.le) (Nat.cast_le.mpr k.le))
    hrat (hper _ hrat)

end Chowla.Freeze
