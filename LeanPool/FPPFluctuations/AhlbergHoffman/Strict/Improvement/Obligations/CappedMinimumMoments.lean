/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.SetTheory.Cardinal.Continuum
public import LeanPool.FPPLimitShape.AhlbergHoffman.Statements.IsIIDWeights
public import LeanPool.FPPLimitShape.AhlbergHoffman.Statements.IsShapeNorm
public import LeanPool.FPPLimitShape.AhlbergHoffman.Strict.Statements.WeightEssInf
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Scale
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Detours
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.DetourCostLaw
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.CappedMinimumMomentsAuxBasic
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.CappedMinimumMomentsAux

/-!
# Moments and tails of the capped bounded minimum (Part V, Proposition 2.3)

Source: Part V, Section 2. For `R = |z|₁ ≥ 1`, `M = R^{1/4}`, an integer `k ≥ 10` and
`F = boundedMinimum (min(ω_e, M)) 0 z (kR)` (the minimum of the capped costs over simple words of at
most `kR` steps):
`F ≤ M R` pointwise (the coordinate path), `E F ≤ w R` (the coordinate path with detours, of at most
`9R ≤ kR` steps after
erasing loops, capped cost at most raw cost, `E W_b = w` for every bond), and the two tails of `F`
from Lemma 2.2 with
`L = kR`, `M = R^{1/4}` (so `L M² = k R^{3/2}`, `M R = R^{5/4}`): `P(F - EF > R) ≤ 2 exp(-c
R^{1/2})` (Part V, Section 2: "its distance
above `E F` is at least `R`") and the lower tail at `t = R^{7/8}`, `P(F < EF - R^{7/8}) ≤ 2 exp(-c
R^{1/4})` (Part V, Section 2).
The constant `c` depends on `k` only (`c = 1/(C(k+1))`), not on `z`. The weights `min(ω_e, M)` are
independent with laws in
`[0, M]`; `F` depends on the finitely many edges of the paths of `boundedPaths 0 z (kR)`.
Uses: `entropy_concentration`, `detourCost_law`, `meanPassage_lipschitz` (finiteness of `w`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Strict.Improvement

/-- Mean and concentration of the capped bounded-length minimum (Part V, Section 2). -/
theorem cappedMinimum_moments
    (P : Measure Config)
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hPF : IsIIDWeights P F) (p : ℝ) (hp : 1 < p)
    (hMoment : ∫⁻ t, (t : ℝ≥0∞) ^ p ∂F < ∞)
    (hAtom : F {weightEssInf F} < (1 / 2 : ℝ≥0∞))
    (μ : PlaneNorm) (hμ : IsShapeNorm P μ)
    (k : ℕ) (hk : 10 ≤ k) :
    ∃ c : ℝ, 0 < c ∧ ∀ R : ℕ, 1 ≤ R → ∀ z : ℤ × ℤ, z.1.natAbs + z.2.natAbs = R →
      ∀ M : ℝ≥0, M = (R : ℝ≥0) ^ (1 / 4 : ℝ) →
        (∀ ω : Config, boundedMinimum (fun e => min (ω e) M) 0 z (k * R) ≤ (M : ℝ≥0∞) * R) ∧
        ∫⁻ ω, boundedMinimum (fun e => min (ω e) M) 0 z (k * R) ∂P ≤
          (∫⁻ ω, (detourCost ω 0 false : ℝ≥0∞) ∂P) * R ∧
        P {ω | (∫ ω', (boundedMinimum (fun e => min (ω' e) M) 0 z (k * R)).toReal ∂P) + R <
            (boundedMinimum (fun e => min (ω e) M) 0 z (k * R)).toReal} ≤
          ENNReal.ofReal (2 * Real.exp (-(c * (R : ℝ) ^ (1 / 2 : ℝ)))) ∧
        P {ω | (boundedMinimum (fun e => min (ω e) M) 0 z (k * R)).toReal <
            (∫ ω', (boundedMinimum (fun e => min (ω' e) M) 0 z (k * R)).toReal ∂P) -
              (R : ℝ) ^ (7 / 8 : ℝ)} ≤
          ENNReal.ofReal (2 * Real.exp (-(c * (R : ℝ) ^ (1 / 4 : ℝ)))) := by
  obtain ⟨C, hC, hconc⟩ := cappedMinimum_tail_aux P F hPF
  refine ⟨1 / (C * ((k : ℝ) + 1)), by positivity, ?_⟩
  intro R hR z hz M hM
  have hz' : (z.1 - (0 : ℤ × ℤ).1).natAbs + (z.2 - (0 : ℤ × ℤ).2).natAbs = R := by simpa using hz
  have hRk : R ≤ k * R := by nlinarith
  have hne : (boundedPaths 0 z (k * R)).Nonempty := boundedPaths_nonempty (hz'.le.trans hRk)
  -- the coordinate path
  have hA : ∀ ω : Config, boundedMinimum (fun e => min (ω e) M) 0 z (k * R) ≤ (M : ℝ≥0∞) * R := by
    intro ω
    obtain ⟨γ, hγ⟩ := exists_walk_length_eq (0 : ℤ × ℤ) z
    have hlen : γ.length = R := by rw [hγ]; exact hz'
    refine (boundedMinimum_le_of_walk _ γ (hlen ▸ hRk)).trans ?_
    have := walkCost_le_mul_length (ω := fun e => min (ω e) M) (M := M) (fun e => min_le_right _ _)
      γ
    rw [hlen] at this
    exact_mod_cast this
  -- the coordinate path with detours
  obtain ⟨bonds, hlen, hb⟩ := exists_detour_walk R 0 z hz'
  have hB1 : ∀ ω : Config, boundedMinimum (fun e => min (ω e) M) 0 z (k * R) ≤
      (bonds.map fun b => (detourCost ω b.1 b.2 : ℝ≥0∞)).sum := by
    intro ω
    obtain ⟨γ, h9, hcost⟩ := hb ω
    refine (boundedMinimum_le_of_walk _ γ (h9.trans ?_)).trans ?_
    · exact Nat.mul_le_mul_right R (by omega)
    · refine le_trans ?_ hcost
      exact_mod_cast walkCost_mono (fun e => min_le_left _ _) γ
  have hbond : ∀ b ∈ bonds, ∫⁻ ω, (detourCost ω b.1 b.2 : ℝ≥0∞) ∂P =
      ∫⁻ ω, (detourCost ω 0 false : ℝ≥0∞) ∂P := by
    intro b _
    rw [← lintegral_map measurable_coe_nnreal_ennreal (measurable_detourCost b.1 b.2),
      detourCost_law P F hPF p hp hMoment hAtom μ hμ b.1 b.2,
      lintegral_map measurable_coe_nnreal_ennreal (measurable_detourCost 0 false)]
  have hB : ∫⁻ ω, boundedMinimum (fun e => min (ω e) M) 0 z (k * R) ∂P ≤
      (∫⁻ ω, (detourCost ω 0 false : ℝ≥0∞) ∂P) * R :=
    calc ∫⁻ ω, boundedMinimum (fun e => min (ω e) M) 0 z (k * R) ∂P
        ≤ ∫⁻ ω, (bonds.map fun b => (detourCost ω b.1 b.2 : ℝ≥0∞)).sum ∂P := lintegral_mono hB1
      _ = bonds.length * ∫⁻ ω, (detourCost ω 0 false : ℝ≥0∞) ∂P := lintegral_bonds_sum P _ bonds
        hbond
      _ = (∫⁻ ω, (detourCost ω 0 false : ℝ≥0∞) ∂P) * R := by rw [hlen, mul_comm]
  -- the scales as powers of the eighth root of `R`
  have hR0 : (0 : ℝ) ≤ R := Nat.cast_nonneg R
  have hRpos : (0 : ℝ) < R := by exact_mod_cast hR
  obtain ⟨b, hbdef⟩ : ∃ b : ℝ, b = (R : ℝ) ^ (1 / 8 : ℝ) := ⟨_, rfl⟩
  have hb1 : 1 ≤ b := by
    rw [hbdef]
    exact Real.one_le_rpow (by exact_mod_cast hR) (by norm_num)
  have hRb : (R : ℝ) = b ^ 8 := by
    have := rpow_eighth hR0 8 (q := 1) (by norm_num)
    rwa [Real.rpow_one, ← hbdef] at this
  have hMb : (M : ℝ) = b ^ 2 := by
    have := rpow_eighth hR0 2 (q := 1 / 4) (by norm_num)
    rw [← hbdef] at this
    rw [hM, NNReal.coe_rpow, NNReal.coe_natCast]
    exact this
  have hhalf : (R : ℝ) ^ (1 / 2 : ℝ) = b ^ 4 := by
    have := rpow_eighth hR0 4 (q := 1 / 2) (by norm_num)
    rwa [← hbdef] at this
  have hquarter : (R : ℝ) ^ (1 / 4 : ℝ) = b ^ 2 := by
    have := rpow_eighth hR0 2 (q := 1 / 4) (by norm_num)
    rwa [← hbdef] at this
  have hseven : (R : ℝ) ^ (7 / 8 : ℝ) = b ^ 7 := by
    have := rpow_eighth hR0 7 (q := 7 / 8) (by norm_num)
    rwa [← hbdef] at this
  have hL : ((k * R : ℕ) : ℝ) = k * b ^ 8 := by
    push_cast
    rw [hRb]
  refine ⟨hA, hB, ?_, ?_⟩
  · -- upper tail
    refine le_trans (measure_mono ?_) ((hconc M z (k * R) hne R hRpos).trans ?_)
    · intro ω hω
      simp only [Set.mem_ofPred_eq] at hω ⊢
      rw [lt_abs]
      left
      linarith
    · refine ENNReal.ofReal_le_ofReal ?_
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg ?_)) (by norm_num)
      have key := exponent_ge hC k hb1 (s := 8) (e := 4) (by norm_num) (by norm_num)
      rw [hL, hMb, hhalf, hRb]
      exact key
  · -- lower tail
    have ht : (0 : ℝ) < (R : ℝ) ^ (7 / 8 : ℝ) := Real.rpow_pos_of_pos hRpos _
    refine le_trans (measure_mono ?_) ((hconc M z (k * R) hne _ ht).trans ?_)
    · intro ω hω
      simp only [Set.mem_ofPred_eq] at hω ⊢
      rw [lt_abs]
      right
      linarith
    · refine ENNReal.ofReal_le_ofReal ?_
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg ?_)) (by norm_num)
      have key := exponent_ge hC k hb1 (s := 7) (e := 2) (by norm_num) (by norm_num)
      rw [hL, hMb, hseven, hquarter]
      exact key

end AhlbergHoffman.Strict.Improvement
