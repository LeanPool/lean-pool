/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Freeze.Basic
public import LeanPool.OrdinaryChowla.Progressions.Polynomial.PolynomialDensityBudget
public import LeanPool.OrdinaryChowla.Progressions.Nilpotent.BCHUniformQuotientCharts
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! # Retaining an arbitrary weighted signal during freezing -/

@[expose] public section
noncomputable section
open OAI.Erdos3 OAI.Erdos3.NilpotentLieBCHGroup Finset
open scoped TensorProduct NNReal BigOperators

namespace Chowla.Freeze

theorem limits (a b c : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ p : ℝ, 0 ≤ p →
      ∃ B : ℝ, 1 ≤ B ∧ Real.exp p ≤ B ∧
        Real.exp p * Real.exp ((p + a) ^ a) ≤ B ∧
        Real.exp ((p + a) ^ a) ≤ B ∧ Real.exp ((p + b) ^ b) ≤ B ∧
        Real.exp ((p + c) ^ c) ≤ B ∧ 8 * B ^ 4 ≤ Real.exp ((p + C) ^ C) := by
  let X : Polynomial ℕ := Polynomial.X
  let U := X + (X + Polynomial.C a) ^ a + (X + Polynomial.C b) ^ b + (X + Polynomial.C c) ^ c
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget (8 + 4 * U)
  refine ⟨C, hC, fun p hp => ?_⟩
  let u := p + (p + a) ^ a + (p + b) ^ b + (p + c) ^ c
  have ha : 0 ≤ (p + a) ^ a := by positivity
  have hb : 0 ≤ (p + b) ^ b := by positivity
  have hc : 0 ≤ (p + c) ^ c := by positivity
  have hs : 8 + 4 * u ≤ (p + C) ^ C := by
    simpa [U, X, u, Polynomial.eval₂_pow] using hbudget p hp
  refine ⟨Real.exp u, Real.one_le_exp (by unfold u; linarith),
    Real.exp_le_exp.mpr (by unfold u; linarith), ?_,
    Real.exp_le_exp.mpr (by unfold u; linarith),
    Real.exp_le_exp.mpr (by unfold u; linarith),
    Real.exp_le_exp.mpr (by unfold u; linarith), ?_⟩
  · rw [← Real.exp_add, Real.exp_le_exp]
    unfold u
    linarith
  have h8 : 8 ≤ Real.exp 8 := by linarith [Real.add_one_le_exp 8]
  refine (mul_le_mul_of_nonneg_right h8 (pow_nonneg (Real.exp_pos u).le 4)).trans ?_
  rw [← Real.exp_natCast_mul, ← Real.exp_add]
  exact Real.exp_le_exp.mpr (by norm_num; exact hs)

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}
  [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
  (D : RationalFilteredNilmanifold L s d)

lemma dist_change (a a₀ b r r₀ : D.RealGroup)
    (hr : (QuotientGroup.mk r : D.Space) = QuotientGroup.mk r₀) :
    letI := D.metricSpace
    letI := rightMetricSpace (hnil := D.filtration.realification.lowerCentralSeries_eq_bot)
      (D.basis.baseChange ℝ)
    dist (QuotientGroup.mk (a * b * r) : D.Space)
      (QuotientGroup.mk (a₀ * b * r₀)) ≤ dist a a₀ := by
  let := D.metricSpace
  let := rightMetricSpace (hnil := D.filtration.realification.lowerCentralSeries_eq_bot)
    (D.basis.baseChange ℝ)
  have he := congrArg (fun x : D.Space => (a * b) • x) hr
  change (QuotientGroup.mk (a * b * r) : D.Space) = QuotientGroup.mk (a * b * r₀) at he
  rw [he, mul_assoc, mul_assoc]
  let y : D.Space := QuotientGroup.mk (b * r₀)
  have hL : LipschitzWith 1 (fun z : D.RealGroup => z • y) :=
    quotientMetricSpace_lipschitz_orbit (D.basis.baseChange ℝ) D.realLattice
      D.realLattice_closed_discrete.1 y
  change dist (a • y) (a₀ • y) ≤ dist a a₀
  simpa only [NNReal.coe_one, one_mul] using hL.dist_le_mul a a₀

variable {D} {H B V : ℝ} {ℓ t : ℕ}

theorem weighted_of_bounds (T : D.Niltest wt) (E b R : Poly D) (w : ℕ → ℂ)
    (hw : ∀ i < ℓ, ‖w i‖ ≤ 1)
    (hfac : ∀ i < ℓ, T.eval (fun _ => i) =
      sample D T.observable b (valAt D i E) (valAt D i R) i)
    (hB : 1 ≤ B) (hV : 8 * B ^ 4 ≤ V) (hH : V ≤ H) (hℓ : H ≤ ℓ * B)
    (hsig : B⁻¹ ≤ ‖𝔼 j ∈ range ℓ, w j * T.eval (fun _ => j)‖)
    (ht : 0 < t) (htB : (t : ℝ) ≤ B)
    (hs : ∀ a < ℓ, Bounded D (valAt D a E) V)
    (hd : ∀ x < ℓ, ∀ y < ℓ, ∀ δ : ℝ, 0 ≤ δ → |(x : ℝ) - y| ≤ ℓ * δ →
      letI := rightMetricSpace (hnil := D.filtration.realification.lowerCentralSeries_eq_bot)
        (D.basis.baseChange ℝ)
      (T.lipBound : ℝ) * dist (valAt D x E) (valAt D y E) ≤ B * δ)
    (hr : ∀ a < ℓ, ∃ r : D.RealGroup, Bounded D r V ∧ Rational D r V ∧
      ∀ j : ℕ, (QuotientGroup.mk (valAt D (a + t * j) R) : D.Space) = QuotientGroup.mk r) :
    Weighted D T.observable b H ℓ V w := by
  have h2 := big hB hV
  obtain ⟨a, n, h⟩ := exists_cell ht htB hB hV hH hℓ hsig
  obtain ⟨r, hbr, hqr, hper⟩ := hr a h.start
  refine ⟨valAt D a E, r, hs _ h.start, hbr, hqr, a, t, n, ht,
    htB.trans (by linarith), h.pos, h.last, h.long, h.retain hB h2 ?_⟩
  intro j hj
  let := D.metricSpace
  let := rightMetricSpace (hnil := D.filtration.realification.lowerCentralSeries_eq_bot)
    (D.basis.baseChange ℝ)
  have hj' := h.lt hj
  rw [hfac _ hj', ← mul_sub, norm_mul]
  refine (mul_le_of_le_one_left (norm_nonneg _) (hw _ hj')).trans ?_
  rw [sample, sample, ← dist_eq_norm]
  refine (T.lipschitz.dist_le_mul _ _).trans ?_
  exact (mul_le_mul_of_nonneg_left
    (dist_change D _ _ _ _ _ (hper j)) T.lipBound.coe_nonneg).trans
      (hd _ hj' _ h.start _ (by positivity) (h.distance hj))

end Chowla.Freeze
