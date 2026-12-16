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
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.PathMinimum
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.CappedMinimumMoments
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.CheapLongPaths
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.ProxySurgery
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.ProxySurgeryMean
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.MeanPassageLipschitz
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.CappedMinimumPassageAuxBasic
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.CappedMinimumPassageAux

/-!
# The capped bounded minimum and the passage time (Part V, Proposition 2.3)

Source: Part V, Section 2. Let `ε₀` be the constant of `cheapLongPaths` (Part V, Section 2) and `w =
E W_b`. For every integer `k`
with `ε₀ k > w + 1` (so for all `k ≥ k₀`, hence the existential `k₀` below), `F = boundedMinimum
(min(ω_e, M)) 0 z (kR)`
and `M = R^{1/4}`, uniformly over `|z|₁ = R` as `R → ∞`:
`E (F - T(0,z))₊ → 0` and `|E F - g(z)| → 0`.
Proof: `T < F` forces a simple raw path of more than `kR` edges and raw cost `< F`; if `F ≤ ε₀ k R`
this is the cheap
long path event (`cheapLongPaths`, one start vertex, `m = kR + 1`); `P(F > ε₀ k R) ≤ P(F - EF > R)`
(`E F ≤ wR`,
`ε₀ k > w + 1`) is the tail of `cappedMinimum_moments`; and `F ≤ MR`, so `E (F - T)₊ ≤ M R P(T < F)
= o(1)`. Next
`T ≤ boundedMinimum ω 0 z (521 k R) ≤ F + B_z` (`proxy_surgery`) and `E B_z → 0`
(`proxy_surgery_mean`) bound `E (T - F)₊`,
and `E F - g = E (F - T)₊ - E (T - F)₊`. The subtraction in `ℝ≥0∞` is the positive part.
Uses: `cappedMinimum_moments`, `cheapLongPaths`, `proxy_surgery`, `proxy_surgery_mean`,
`meanPassage_lipschitz`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Strict.Improvement

/-- The capped bounded-length minimum is asymptotically the mean passage time (Part V, Section 2).
-/
theorem cappedMinimum_passage
    (P : Measure Config) [IsProbabilityMeasure P]
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hPF : IsIIDWeights P F) (p : ℝ) (hp : 1 < p)
    (hMoment : ∫⁻ t, (t : ℝ≥0∞) ^ p ∂F < ∞)
    (hAtom : F {weightEssInf F} < (1 / 2 : ℝ≥0∞))
    (μ : PlaneNorm) (hμ : IsShapeNorm P μ)
    :
    ∃ k₀ : ℕ, 10 ≤ k₀ ∧ ∀ k : ℕ, k₀ ≤ k → ∀ ε : ℝ, 0 < ε →
      ∃ R₀ : ℕ, ∀ R : ℕ, R₀ ≤ R → 1 ≤ R → ∀ z : ℤ × ℤ, z.1.natAbs + z.2.natAbs = R →
        ∀ M : ℝ≥0, M = (R : ℝ≥0) ^ (1 / 4 : ℝ) →
          ∫⁻ ω, (boundedMinimum (fun e => min (ω e) M) 0 z (k * R) - (passageTime ω 0 z : ℝ≥0∞)) ∂P
            ≤
            ENNReal.ofReal ε ∧
          |(∫ ω, (boundedMinimum (fun e => min (ω e) M) 0 z (k * R)).toReal ∂P) -
              (meanPassage P z).toReal| ≤ ε := by
  classical
  -- the constants: `w = E W_b`, the constant `ε₀` of `cheapLongPaths`, and the threshold `k₀` with
  -- `ε₀ k₀ > w + 1`
  obtain ⟨w, hw0, hwE, hwL⟩ := meanPassage_lipschitz P F hPF p hp hMoment hAtom μ hμ
  obtain ⟨ε₀, c₁, C₁, hε₀, hc₁, hC₁, M₀, -, hcheap⟩ := cheapLongPaths F hAtom
  refine ⟨max 10 (⌈(w + 1) / ε₀⌉₊ + 1), le_max_left _ _, ?_⟩
  intro k hk ε hε
  have hk10 : 10 ≤ k := (le_max_left _ _).trans hk
  have hkw : w + 1 < ε₀ * k := by
    have h1 : ⌈(w + 1) / ε₀⌉₊ + 1 ≤ k := (le_max_right _ _).trans hk
    have h3 : ((⌈(w + 1) / ε₀⌉₊ + 1 : ℕ) : ℝ) ≤ k := by exact_mod_cast h1
    push_cast at h3
    have h2 : (w + 1) / ε₀ < k := lt_of_le_of_lt (Nat.le_ceil _) (by linarith)
    rwa [div_lt_iff₀ hε₀, mul_comm] at h2
  obtain ⟨c₂, hc₂, hmom⟩ := cappedMinimum_moments P F hPF p hp hMoment hAtom μ hμ k hk10
  obtain ⟨R₁, hR₁⟩ := proxy_surgery_mean P F hPF p hp hMoment hAtom μ hμ k hk10 ε hε
  obtain ⟨R₂, hR₂⟩ := CappedMinimumPassage.tail_small k (by omega) c₁ c₂ C₁ hc₁ hc₂ ε hε
  refine ⟨max R₁ R₂, fun R hR hR1 z hz M hM => ?_⟩
  have hRR₁ : R₁ ≤ R := (le_max_left _ _).trans hR
  have hRR₂ : R₂ ≤ R := (le_max_right _ _).trans hR
  have hR0 : (0 : ℝ) < R := by exact_mod_cast hR1
  have hMpos : 0 < M := by rw [hM]; exact NNReal.rpow_pos (by exact_mod_cast hR1)
  have hMreal : (M : ℝ) = (R : ℝ) ^ (1 / 4 : ℝ) := by rw [hM, NNReal.coe_rpow, NNReal.coe_natCast]
  obtain ⟨hbd, hmean, hup, -⟩ := hmom R hR1 z hz M hM
  -- measurability and finiteness of the capped minimum
  have hmeasF : Measurable fun ω : Config => boundedMinimum (fun e => min (ω e) M) 0 z (k * R) :=
    CappedMinimumPassage.measurable_boundedMinimum_cap M 0 z (k * R)
  have hmeasT : Measurable fun ω : Config => (passageTime ω 0 z : ℝ≥0∞) :=
    (AhlbergHoffman.Shape.measurable_passageTime 0 z).coe_nnreal_ennreal
  have hMR : (M : ℝ≥0∞) * R = ENNReal.ofReal ((R : ℝ) ^ (1 / 4 : ℝ) * R) := by
    rw [ENNReal.ofReal_mul (Real.rpow_nonneg (Nat.cast_nonneg _) _), ← hMreal,
      ENNReal.ofReal_coe_nnreal,
      ENNReal.ofReal_natCast]
  have hfin : ∀ ω : Config, boundedMinimum (fun e => min (ω e) M) 0 z (k * R) < ⊤ := fun ω =>
    lt_of_le_of_lt (hbd ω) (by rw [hMR]; exact ENNReal.ofReal_lt_top)
  -- `E F ≤ w R`
  have hEF : ∫ ω, (boundedMinimum (fun e => min (ω e) M) 0 z (k * R)).toReal ∂P ≤ w * R := by
    rw [integral_toReal hmeasF.aemeasurable (Filter.Eventually.of_forall hfin)]
    rw [hwE] at hmean
    calc (∫⁻ ω, boundedMinimum (fun e => min (ω e) M) 0 z (k * R) ∂P).toReal
        ≤ (ENNReal.ofReal w * (R : ℝ≥0∞)).toReal :=
          ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.natCast_ne_top R))
            hmean
      _ = w * R := by rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hw0, ENNReal.toReal_natCast]
  -- `T < F` forces a long cheap simple path, or a large deviation of `F`
  have hsub : {ω : Config | (passageTime ω 0 z : ℝ≥0∞) <
        boundedMinimum (fun e => min (ω e) M) 0 z (k * R)} ⊆
      {ω : Config | ∃ x ∈ ({0} : Finset (ℤ × ℤ)), ∃ y : ℤ × ℤ, ∃ γ : grid.Walk x y,
          γ.IsPath ∧ k * R + 1 ≤ γ.length ∧
          (γ.darts.map fun d => (min (ω ⟨d.edge, d.edge_mem⟩ : ℝ≥0∞) ⊤).toReal).sum ≤
            ε₀ * γ.length} ∪
      {ω : Config | (∫ ω', (boundedMinimum (fun e => min (ω' e) M) 0 z (k * R)).toReal ∂P) + R <
          (boundedMinimum (fun e => min (ω e) M) 0 z (k * R)).toReal} := by
    intro ω hω
    by_cases hE2 : (∫ ω', (boundedMinimum (fun e => min (ω' e) M) 0 z (k * R)).toReal ∂P) + R <
        (boundedMinimum (fun e => min (ω e) M) 0 z (k * R)).toReal
    · exact Or.inr hE2
    · left
      obtain ⟨γ, hγp, hγl, hγc⟩ := CappedMinimumPassage.exists_long_path (ω := ω)
        (ω' := fun e => min (ω e) M) (fun e => min_le_left _ _) hω
      refine ⟨0, Finset.mem_singleton_self _, z, γ, hγp, hγl, ?_⟩
      rw [← CappedMinimumPassage.walkCost_eq_sum_min_top]
      have h1 : (walkCost ω γ : ℝ) <
          (boundedMinimum (fun e => min (ω e) M) 0 z (k * R)).toReal := by
        have := ENNReal.toReal_strict_mono (hfin ω).ne hγc
        simpa using this
      have h2 := not_lt.1 hE2
      have h3 : ((k * R : ℕ) : ℝ) ≤ γ.length := by exact_mod_cast hγl.le
      push_cast at h3
      have h4 : (w + 1) * R < ε₀ * k * R := mul_lt_mul_of_pos_right hkw hR0
      have h5 : ε₀ * (k * R) ≤ ε₀ * γ.length := mul_le_mul_of_nonneg_left h3 hε₀.le
      linarith
  -- the probability of `{T < F}`
  have hPE1 := hcheap P hPF {0} (k * R + 1) (by omega) ⊤ le_top
  rw [Finset.card_singleton, Nat.cast_one, mul_one] at hPE1
  have hPT : P {ω : Config | (passageTime ω 0 z : ℝ≥0∞) <
        boundedMinimum (fun e => min (ω e) M) 0 z (k * R)} ≤
      ENNReal.ofReal (C₁ * Real.exp (-c₁ * ((k * R + 1 : ℕ) : ℝ)) +
        2 * Real.exp (-(c₂ * (R : ℝ) ^ (1 / 2 : ℝ)))) := by
    refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
    rw [ENNReal.ofReal_add (by positivity) (by positivity)]
    exact add_le_add hPE1 hup
  -- `E (F - T)₊ ≤ M R P(T < F) = o(1)`
  have h1 : ∫⁻ ω, (boundedMinimum (fun e => min (ω e) M) 0 z (k * R) - (passageTime ω 0 z : ℝ≥0∞))
    ∂P ≤
      ENNReal.ofReal ε := by
    calc ∫⁻ ω, (boundedMinimum (fun e => min (ω e) M) 0 z (k * R) - (passageTime ω 0 z : ℝ≥0∞)) ∂P
        ≤ ENNReal.ofReal ((R : ℝ) ^ (1 / 4 : ℝ) * R) * P {ω : Config | (passageTime ω 0 z : ℝ≥0∞) <
            boundedMinimum (fun e => min (ω e) M) 0 z (k * R)} :=
          CappedMinimumPassage.lintegral_sub_le_of_subset _ _ _ (fun ω => hMR ▸ hbd ω) subset_rfl
      _ ≤ ENNReal.ofReal ((R : ℝ) ^ (1 / 4 : ℝ) * R) * ENNReal.ofReal (C₁ * Real.exp (-c₁ * ((k * R
        + 1 : ℕ) : ℝ)) +
            2 * Real.exp (-(c₂ * (R : ℝ) ^ (1 / 2 : ℝ)))) := mul_le_mul_right hPT _
      _ = ENNReal.ofReal ((R : ℝ) ^ (1 / 4 : ℝ) * R * (C₁ * Real.exp (-c₁ * ((k * R + 1 : ℕ) : ℝ)) +
            2 * Real.exp (-(c₂ * (R : ℝ) ^ (1 / 2 : ℝ))))) := (ENNReal.ofReal_mul (by
              positivity)).symm
      _ ≤ ENNReal.ofReal ε := ENNReal.ofReal_le_ofReal (hR₂ R hRR₂ hR1)
  -- `E (T - F)₊ ≤ E B_z = o(1)` by the surgery bound
  have h2 : ∫⁻ ω, ((passageTime ω 0 z : ℝ≥0∞) - boundedMinimum (fun e => min (ω e) M) 0 z (k * R))
    ∂P ≤
      ENNReal.ofReal ε := by
    refine le_trans (lintegral_mono fun ω => ?_) (hR₁ R hRR₁ hR1 z hz M hM (k * R) rfl)
    rw [tsub_le_iff_left]
    exact (CappedMinimumPassage.passageTime_le_boundedMinimum ω 0 z (521 * (k * R))).trans
      (proxy_surgery ω k hk10 R hR1 z hz (k * R) rfl M hMpos)
  refine ⟨h1, ?_⟩
  have hgfin : ∫⁻ ω, (passageTime ω 0 z : ℝ≥0∞) ∂P ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hwL z 0).1
  exact CappedMinimumPassage.abs_integral_toReal_sub_le hmeasF hmeasT hgfin hε.le h1 h2

end AhlbergHoffman.Strict.Improvement
