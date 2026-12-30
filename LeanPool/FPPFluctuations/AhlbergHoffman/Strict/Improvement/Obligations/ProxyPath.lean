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
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.CappedMinimumPassage
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.ProxySurgery
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.ProxySurgeryMean
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.CheapLongPaths
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.MeanPassageLipschitz
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.ProxyPathAuxBasic
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.ProxyPathAux

/-!
# A bounded-length proxy for passage time

Source: Part V, Proposition 2.3 and Section 2, estimates Part V, (2.3) and Part V, (2.4) (Part V,
Proposition 2.3). There are an integer
`K₀ ≥ 1` and constants `C, c > 0` such that for every `z ≠ 0` with `R = |z|₁`, the raw cost
`C_z = boundedMinimum ω 0 z (K₀ R)` of the first raw minimizer `boundedMinimizer ω 0 z (K₀ R)` (a
simple path of at most
`K₀ R` edges, translation covariant and determined in the `ℓ¹`-ball of radius `K₀ R` by definition)
satisfies: `0 ≤ E C_z - g(z) ≤ C`; `sup_{|z|₁=R} (E C_z - g(z)) → 0`; `P(T(0,z) < g(z) - C R^{7/8})
≤ C exp(-c R^{1/4})`;
`sup_{|z|₁=R} R⁻¹ E |C_z - g(z)| → 0`. A single `C` serves for the mean bound and both tails
(increase `C`).
`C_z` is integrable (`T ≤ C_z ≤ F + B_z`). Proof: `K₀ = 521 k`, `k = k₀` of `cappedMinimum_passage`;
`T ≤ C_z ≤ F + B_z`
(`proxy_surgery`) gives the mean bounds from `cappedMinimum_passage` and `proxy_surgery_mean`
(bounded `R` is absorbed in `C`);
the lower tail of `T` follows from `P(T < F)` (as in `cappedMinimum_passage`) and the lower tail of
`F` in
`cappedMinimum_moments` at `t = R^{7/8}` (`g - C R^{7/8} ≤ E F - R^{7/8}` for `C ≥ 2` and `R`
large); finally
`E |C_z - g| = E (C_z - T) + 2 E (g - C_z)₊ ≤ E (C_z - T) + 2 E (g - T)₊` with `E (g - T)₊ ≤ C
R^{7/8} + w R · C e^{-c R^{1/4}}`.
Uses: `cappedMinimum_moments`, `cappedMinimum_passage`, `proxy_surgery`,
`proxy_surgery_mean`, `cheapLongPaths`, `meanPassage_lipschitz`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Strict.Improvement

private theorem proxy_tail_of_threshold {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (E : Set Ω)
    {R N : ℕ} {C₁ C c : ℝ} (hc : 0 < c) (hC₁ : C₁ ≤ C)
    (hCexp : Real.exp (c * (N : ℝ) ^ (1 / 4 : ℝ)) ≤ C)
    (hTail : N ≤ R → P E ≤ ENNReal.ofReal (C₁ * Real.exp (-(c * (R : ℝ) ^ (1 / 4 : ℝ))))) :
    P E ≤ ENNReal.ofReal (C * Real.exp (-(c * (R : ℝ) ^ (1 / 4 : ℝ)))) := by
  by_cases hR : N ≤ R
  · exact (hTail hR).trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right hC₁ (Real.exp_pos _).le))
  · have hRs : (R : ℝ) ^ (1 / 4 : ℝ) ≤ (N : ℝ) ^ (1 / 4 : ℝ) :=
      Real.rpow_le_rpow (Nat.cast_nonneg R) (by exact_mod_cast (lt_of_not_ge hR).le) (by norm_num)
    have h₁ : 1 ≤ Real.exp (c * (N : ℝ) ^ (1 / 4 : ℝ)) *
        Real.exp (-(c * (R : ℝ) ^ (1 / 4 : ℝ))) := by
      rw [← Real.exp_add]
      exact Real.one_le_exp (by linarith only [mul_le_mul_of_nonneg_left hRs hc.le])
    refine prob_le_one.trans (ENNReal.ofReal_one.symm.le.trans (ENNReal.ofReal_le_ofReal ?_))
    exact h₁.trans (mul_le_mul_of_nonneg_right hCexp (Real.exp_pos _).le)

/-- The conclusion of `proxy_path`. -/
private abbrev ProxyPathConclusion (P : Measure Config) : Prop :=
    ∃ K₀ : ℕ, 1 ≤ K₀ ∧ ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      (∀ R : ℕ, 1 ≤ R → ∀ z : ℤ × ℤ, z.1.natAbs + z.2.natAbs = R →
        Integrable (fun ω => (boundedMinimum ω 0 z (K₀ * R)).toReal) P ∧
        0 ≤ (∫ ω, (boundedMinimum ω 0 z (K₀ * R)).toReal ∂P) - (meanPassage P z).toReal ∧
        (∫ ω, (boundedMinimum ω 0 z (K₀ * R)).toReal ∂P) - (meanPassage P z).toReal ≤ C ∧
        P {ω | (passageTime ω 0 z : ℝ) < (meanPassage P z).toReal - C * (R : ℝ) ^ (7 / 8 : ℝ)} ≤
          ENNReal.ofReal (C * Real.exp (-(c * (R : ℝ) ^ (1 / 4 : ℝ))))) ∧
      (∀ ε : ℝ, 0 < ε → ∃ R₀ : ℕ, ∀ R : ℕ, R₀ ≤ R → 1 ≤ R → ∀ z : ℤ × ℤ,
        z.1.natAbs + z.2.natAbs = R →
          (∫ ω, (boundedMinimum ω 0 z (K₀ * R)).toReal ∂P) - (meanPassage P z).toReal ≤ ε ∧
          ∫ ω, |(boundedMinimum ω 0 z (K₀ * R)).toReal - (meanPassage P z).toReal| ∂P ≤ ε * R)

private theorem proxy_path_core_hbase (P : Measure Config) (w : ℝ) (hw0 : 0 ≤ w) (k : ℕ)
    (hbase0 : ∀ (R : ℕ), 1 ≤ R → ∀ (z : ℤ × ℤ), z.1.natAbs + z.2.natAbs = R → (Measurable fun (ω :
        Config) ↦ boundedMinimum ω 0 z (521 * k * R)) ∧ (∀ (ω : Config), boundedMinimum ω 0 z (521
        * k * R) < ∞) ∧ ∫⁻ (ω : Config), boundedMinimum ω 0 z (521 * k * R) ∂P ≤ ENNReal.ofReal w
        * (↑R : ℝ≥0∞)) :
    ∀ (R : ℕ), 1 ≤ R → ∀ (z : ℤ × ℤ), z.1.natAbs + z.2.natAbs = R → Integrable (fun (ω : Config) ↦
        (boundedMinimum ω 0 z (521 * k * R)).toReal) P ∧ (meanPassage P z).toReal ≤ ∫ (ω :
        Config), (boundedMinimum ω 0 z (521 * k * R)).toReal ∂P ∧ ∫ (ω : Config), (boundedMinimum
        ω 0 z (521 * k * R)).toReal ∂P ≤ w * (↑R : ℝ) := by
  intro R hR1 z hz
  obtain ⟨hmeasC, -, hlint⟩ := hbase0 R hR1 z hz
  have hCfin : ∫⁻ ω, boundedMinimum ω 0 z (521 * k * R) ∂P ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.natCast_ne_top R))
      hlint
  obtain ⟨hint, hge⟩ := ProxyPath.integrable_toReal_and_mean_le
    (T := fun ω => (passageTime ω 0 z : ℝ≥0∞)) hmeasC
    (fun ω => CappedMinimumPassage.passageTime_le_boundedMinimum ω 0 z _) hCfin
  refine ⟨hint, hge, ?_⟩
  rw [integral_toReal hmeasC.aemeasurable (ae_lt_top hmeasC hCfin)]
  calc (∫⁻ ω, boundedMinimum ω 0 z (521 * k * R) ∂P).toReal
      ≤ (ENNReal.ofReal w * (R : ℝ≥0∞)).toReal :=
        ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.natCast_ne_top R))
          hlint
    _ = w * R := by rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hw0, ENNReal.toReal_natCast]

/-- The proof of `proxy_path`, stated with names for its long hypotheses and its conclusion. -/
private theorem proxy_path_core (P : Measure Config) [IsProbabilityMeasure P] (F : Measure ℝ≥0)
    [IsProbabilityMeasure F] (hPF : IsIIDWeights P F) (p : ℝ) (hp : 1 < p)
    (hMoment : ∫⁻ t, (t : ℝ≥0∞) ^ p ∂F < ∞) (hAtom : F {weightEssInf F} < (1 / 2 : ℝ≥0∞))
    (μ : PlaneNorm) (hμ : IsShapeNorm P μ) :
    ProxyPathConclusion P := by
  unfold ProxyPathConclusion
  classical
  -- the constants: `w = E W_b`, `ε₀, c₁, C₁` of `cheapLongPaths`, `k₀` of `cappedMinimum_passage`,
  -- and `k ≥ k₀`
  -- with `ε₀ k > w + 1`
  obtain ⟨w, hw0, hwE, -⟩ := meanPassage_lipschitz P F hPF p hp hMoment hAtom μ hμ
  obtain ⟨ε₀, c₁, C₁, hε₀, hc₁, hC₁, M₀, -, hcheap⟩ := cheapLongPaths F hAtom
  obtain ⟨k₀, hk₀, hpass⟩ := cappedMinimum_passage P F hPF p hp hMoment hAtom μ hμ
  obtain ⟨n, hn⟩ := exists_nat_gt ((w + 1) / ε₀)
  obtain ⟨k, hkk₀, hnk⟩ : ∃ k : ℕ, k₀ ≤ k ∧ n ≤ k := ⟨max k₀ n, le_max_left _ _, le_max_right _ _⟩
  have hkw : w + 1 < ε₀ * k := by
    have h1 : w + 1 < n * ε₀ := (div_lt_iff₀ hε₀).1 hn
    have h2 : (n : ℝ) ≤ k := by exact_mod_cast hnk
    nlinarith
  have hk10 : 10 ≤ k := hk₀.trans hkk₀
  have hk1 : 1 ≤ k := by omega
  obtain ⟨c₂, hc₂, hmom⟩ := cappedMinimum_moments P F hPF p hp hMoment hAtom μ hμ k hk10
  have hsurg := proxy_surgery_mean P F hPF p hp hMoment hAtom μ hμ k hk10
  have hpassk := hpass k hkk₀
  -- the raw bounded minimum `C_z` for every `R ≥ 1`: measurable, finite, of mean at most `w R`
  have hbase0 : ∀ R : ℕ, 1 ≤ R → ∀ z : ℤ × ℤ, z.1.natAbs + z.2.natAbs = R →
      Measurable (fun ω : Config => boundedMinimum ω 0 z (521 * k * R)) ∧
      (∀ ω : Config, boundedMinimum ω 0 z (521 * k * R) < ⊤) ∧
      ∫⁻ ω, boundedMinimum ω 0 z (521 * k * R) ∂P ≤ ENNReal.ofReal w * R := by
    intro R hR1 z hz
    have hlint := ProxyPath.lintegral_boundedMinimum_le P F hPF p hp hMoment hAtom μ hμ (521 * k)
      (by omega) R z hz
    rw [hwE] at hlint
    refine ⟨ProxyPath.measurable_boundedMinimum 0 z _, fun ω => ?_, hlint⟩
    have hz' : (z.1 - (0 : ℤ × ℤ).1).natAbs + (z.2 - (0 : ℤ × ℤ).2).natAbs = R := by simpa using hz
    obtain ⟨γ, hγ⟩ := exists_walk_length_eq (0 : ℤ × ℤ) z
    have hlen : γ.length ≤ 521 * k * R := by
      rw [hγ, hz']
      nlinarith
    exact lt_of_le_of_lt (boundedMinimum_le_of_walk ω γ hlen) ENNReal.coe_lt_top
  have hbase : ∀ R : ℕ, 1 ≤ R → ∀ z : ℤ × ℤ, z.1.natAbs + z.2.natAbs = R →
      Integrable (fun ω => (boundedMinimum ω 0 z (521 * k * R)).toReal) P ∧
      (meanPassage P z).toReal ≤ ∫ ω, (boundedMinimum ω 0 z (521 * k * R)).toReal ∂P ∧
      ∫ ω, (boundedMinimum ω 0 z (521 * k * R)).toReal ∂P ≤ w * R := by
    exact proxy_path_core_hbase P w hw0 k hbase0
  -- the capped bounded minimum `F` for every `R ≥ 1`: measurable, finite, of mean at most `w R`
  have hFfacts : ∀ R : ℕ, 1 ≤ R → ∀ z : ℤ × ℤ, z.1.natAbs + z.2.natAbs = R →
      ∀ M : ℝ≥0, M = (R : ℝ≥0) ^ (1 / 4 : ℝ) →
      Measurable (fun ω : Config => boundedMinimum (fun e => min (ω e) M) 0 z (k * R)) ∧
      (∀ ω : Config, boundedMinimum (fun e => min (ω e) M) 0 z (k * R) < ⊤) ∧
      ∫⁻ ω, boundedMinimum (fun e => min (ω e) M) 0 z (k * R) ∂P ≤ ENNReal.ofReal w * R ∧
      ∫ ω, (boundedMinimum (fun e => min (ω e) M) 0 z (k * R)).toReal ∂P ≤ w * R := by
    intro R hR1 z hz M hM
    obtain ⟨hbd, hmean, -, -⟩ := hmom R hR1 z hz M hM
    rw [hwE] at hmean
    have hmeasF := CappedMinimumPassage.measurable_boundedMinimum_cap M 0 z (k * R)
    have hfin : ∀ ω : Config, boundedMinimum (fun e => min (ω e) M) 0 z (k * R) < ⊤ := fun ω =>
      lt_of_le_of_lt (hbd ω)
        (lt_top_iff_ne_top.2 (ENNReal.mul_ne_top ENNReal.coe_ne_top (ENNReal.natCast_ne_top R)))
    refine ⟨hmeasF, hfin, hmean, ?_⟩
    rw [integral_toReal hmeasF.aemeasurable (Filter.Eventually.of_forall hfin)]
    calc (∫⁻ ω, boundedMinimum (fun e => min (ω e) M) 0 z (k * R) ∂P).toReal
        ≤ (ENNReal.ofReal w * (R : ℝ≥0∞)).toReal :=
          ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.natCast_ne_top R))
            hmean
      _ = w * R := by rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hw0, ENNReal.toReal_natCast]
  -- the mean of `C_z` exceeds `g` by at most `ε` for large `R`
  have hmean_small : ∀ ε : ℝ, 0 < ε → ∃ R₀ : ℕ, ∀ R : ℕ, R₀ ≤ R → 1 ≤ R → ∀ z : ℤ × ℤ,
      z.1.natAbs + z.2.natAbs = R →
      (∫ ω, (boundedMinimum ω 0 z (521 * k * R)).toReal ∂P) - (meanPassage P z).toReal ≤ ε := by
    intro ε hε
    obtain ⟨R₁, hR₁⟩ := hsurg (ε / 2) (by positivity)
    obtain ⟨R₂, hR₂⟩ := hpassk (ε / 2) (by positivity)
    refine ⟨max R₁ R₂, fun R hR hR1 z hz => ?_⟩
    have hRR₁ : R₁ ≤ R := (le_max_left _ _).trans hR
    have hRR₂ : R₂ ≤ R := (le_max_right _ _).trans hR
    obtain ⟨M, hM⟩ : ∃ M : ℝ≥0, M = (R : ℝ≥0) ^ (1 / 4 : ℝ) := ⟨_, rfl⟩
    have hMpos : 0 < M := by rw [hM]; exact NNReal.rpow_pos (by exact_mod_cast hR1)
    obtain ⟨hmeasF, -, hFl, -⟩ := hFfacts R hR1 z hz M hM
    obtain ⟨hmeasC, -, hCl⟩ := hbase0 R hR1 z hz
    have hFfin : ∫⁻ ω, boundedMinimum (fun e => min (ω e) M) 0 z (k * R) ∂P ≠ ⊤ :=
      ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.natCast_ne_top R)) hFl
    have hCfin : ∫⁻ ω, boundedMinimum ω 0 z (521 * k * R) ∂P ≠ ⊤ :=
      ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.natCast_ne_top R)) hCl
    obtain ⟨-, hFT⟩ := hR₂ R hRR₂ hR1 z hz M hM
    have hB := hR₁ R hRR₁ hR1 z hz M hM (k * R) rfl
    have key : (∫ ω, (boundedMinimum ω 0 z (521 * k * R)).toReal ∂P) - (meanPassage P z).toReal ≤
        2 * (ε / 2) := ProxyPath.integral_le_add_of_surgery (T := fun ω => (passageTime ω 0 z :
          ℝ≥0∞))
      (F := fun ω => boundedMinimum (fun e => min (ω e) M) 0 z (k * R))
      (C := fun ω => boundedMinimum ω 0 z (521 * k * R)) hmeasF hmeasC
      (by
        intro ω
        rw [mul_assoc]
        exact proxy_surgery ω k hk10 R hR1 z hz (k * R) rfl M hMpos)
      hFfin hCfin (ε := ε / 2) (by positivity) hB hFT
    linarith
  -- the lower tail of the passage time
  obtain ⟨Rt, hRt⟩ := hpassk 1 one_pos
  have hTail : ∀ Cc : ℝ, 2 ≤ Cc → ∀ R : ℕ, Rt ≤ R → 1 ≤ R → ∀ z : ℤ × ℤ,
      z.1.natAbs + z.2.natAbs = R →
      P {ω | (passageTime ω 0 z : ℝ) < (meanPassage P z).toReal - Cc * (R : ℝ) ^ (7 / 8 : ℝ)} ≤
        ENNReal.ofReal ((C₁ + 4) * Real.exp (-(min c₁ c₂ * (R : ℝ) ^ (1 / 4 : ℝ)))) := by
    intro Cc hCc R hRtR hR1 z hz
    obtain ⟨M, hM⟩ : ∃ M : ℝ≥0, M = (R : ℝ≥0) ^ (1 / 4 : ℝ) := ⟨_, rfl⟩
    obtain ⟨-, hFfin, -, hEF⟩ := hFfacts R hR1 z hz M hM
    obtain ⟨-, -, hup, hlow⟩ := hmom R hR1 z hz M hM
    obtain ⟨-, hFT⟩ := hRt R hRtR hR1 z hz M hM
    have hPE1 := hcheap P hPF {0} (k * R + 1) (by omega) ⊤ le_top
    rw [Finset.card_singleton, Nat.cast_one, mul_one] at hPE1
    have hPT := ProxyPath.prob_passage_lt_cap P ε₀ c₁ C₁ c₂ w hε₀ hC₁.le k R hR1 z M hkw hFfin hEF
      hPE1 hup
    have hs : (1 : ℝ) ≤ (R : ℝ) ^ (7 / 8 : ℝ) :=
      Real.one_le_rpow (by exact_mod_cast hR1) (by norm_num)
    have hmeanF : (meanPassage P z).toReal ≤
        (∫ ω, (boundedMinimum (fun e => min (ω e) M) 0 z (k * R)).toReal ∂P) + 1 := by
      have := (abs_le.1 hFT).1
      linarith
    have key := ProxyPath.prob_lt_sub_le (Tn := fun ω => passageTime ω 0 z)
      (Fe := fun ω => boundedMinimum (fun e => min (ω e) M) 0 z (k * R))
      (g := (meanPassage P z).toReal) (s := (R : ℝ) ^ (7 / 8 : ℝ)) (Cc := Cc)
      (a := C₁ * Real.exp (-c₁ * ((k * R + 1 : ℕ) : ℝ)) + 2 * Real.exp (-(c₂ * (R : ℝ) ^ (1 / 2 :
        ℝ))))
      (b := 2 * Real.exp (-(c₂ * (R : ℝ) ^ (1 / 4 : ℝ)))) (by positivity) (by positivity) hPT hlow
      hmeanF hs hCc
    exact key.trans (ENNReal.ofReal_le_ofReal (ProxyPath.tail_combine C₁ c₁ c₂ hC₁.le hc₁ hc₂ k R
      hk1 hR1))
  -- the threshold for the mean bound and the constant `C`
  obtain ⟨Rm, hRm⟩ := hmean_small 1 one_pos
  have hc : 0 < min c₁ c₂ := lt_min hc₁ hc₂
  obtain ⟨C, hCdef⟩ : ∃ C : ℝ, C = 7 + C₁ + w * (max Rt Rm : ℕ) +
      Real.exp (min c₁ c₂ * ((max Rt Rm : ℕ) : ℝ) ^ (1 / 4 : ℝ)) := ⟨_, rfl⟩
  have hwRs : 0 ≤ w * ((max Rt Rm : ℕ) : ℝ) := mul_nonneg hw0 (Nat.cast_nonneg _)
  have hexp : 0 < Real.exp (min c₁ c₂ * ((max Rt Rm : ℕ) : ℝ) ^ (1 / 4 : ℝ)) := Real.exp_pos _
  have hC7 : 7 + C₁ ≤ C := by rw [hCdef]; linarith
  have hCw : w * ((max Rt Rm : ℕ) : ℝ) ≤ C := by rw [hCdef]; linarith
  have hCexp : Real.exp (min c₁ c₂ * ((max Rt Rm : ℕ) : ℝ) ^ (1 / 4 : ℝ)) ≤ C := by
    rw [hCdef]
    linarith
  have hCpos : 0 < C := by linarith
  have hC2 : 2 ≤ C := by linarith
  refine ⟨521 * k, by omega, C, min c₁ c₂, hCpos, hc, ?_, ?_⟩
  · intro R hR1 z hz
    obtain ⟨hint, hge, hle⟩ := hbase R hR1 z hz
    have hg0 : 0 ≤ (meanPassage P z).toReal := ENNReal.toReal_nonneg
    refine ⟨hint, by linarith, ?_, ?_⟩
    · -- the mean bound
      by_cases hR : max Rt Rm ≤ R
      · have := hRm R ((le_max_right _ _).trans hR) hR1 z hz
        linarith
      · have hR := not_le.1 hR
        have hRs : (R : ℝ) ≤ ((max Rt Rm : ℕ) : ℝ) := by exact_mod_cast hR.le
        nlinarith
    · exact proxy_tail_of_threshold P _ hc (by linarith : C₁ + 4 ≤ C) hCexp
        (fun hR => hTail C hC2 R ((le_max_left _ _).trans hR) hR1 z hz)
  · intro ε hε
    obtain ⟨R₁, hR₁⟩ := hmean_small (ε / 2) (by positivity)
    obtain ⟨R₂, hR₂⟩ := ProxyPath.l1_small C (min c₁ c₂) w (ε / 2) hc (by positivity)
    refine ⟨max R₁ (max Rt R₂), fun R hR hR1 z hz => ?_⟩
    have hRR₁ : R₁ ≤ R := (le_max_left _ _).trans hR
    have hRRt : Rt ≤ R := ((le_max_left _ _).trans (le_max_right _ _)).trans hR
    have hRR₂ : R₂ ≤ R := ((le_max_right _ _).trans (le_max_right _ _)).trans hR
    have hmean := hR₁ R hRR₁ hR1 z hz
    obtain ⟨hint, hge, hle⟩ := hbase R hR1 z hz
    have hR0 : (0 : ℝ) < R := by exact_mod_cast hR1
    have hR1' : (1 : ℝ) ≤ R := by exact_mod_cast hR1
    refine ⟨by linarith, ?_⟩
    have hg0 : 0 ≤ (meanPassage P z).toReal := ENNReal.toReal_nonneg
    have hgw : (meanPassage P z).toReal ≤ w * R := hge.trans hle
    have hs0 : 0 ≤ C * (R : ℝ) ^ (7 / 8 : ℝ) :=
      mul_nonneg hCpos.le (Real.rpow_nonneg hR0.le _)
    obtain ⟨-, hCtop, -⟩ := hbase0 R hR1 z hz
    have hmeasT : Measurable fun ω : Config => (passageTime ω 0 z : ℝ) :=
      measurable_coe_nnreal_real.comp (AhlbergHoffman.Shape.measurable_passageTime 0 z)
    have hTC : ∀ ω : Config, (passageTime ω 0 z : ℝ) ≤ (boundedMinimum ω 0 z (521 * k * R)).toReal
      := by
      intro ω
      have := ENNReal.toReal_mono (hCtop ω).ne
        (CappedMinimumPassage.passageTime_le_boundedMinimum ω 0 z (521 * k * R))
      simpa using this
    have hL1 := ProxyPath.integral_abs_sub_le hint hmeasT (fun ω => NNReal.coe_nonneg _) hTC hg0 hs0
    -- the tail probability
    have hA := hTail C hC2 R hRRt hR1 z hz
    have hAreal : P.real {ω | (passageTime ω 0 z : ℝ) < (meanPassage P z).toReal - C * (R : ℝ) ^ (7
      / 8 : ℝ)} ≤
        C * Real.exp (-(min c₁ c₂ * (R : ℝ) ^ (1 / 4 : ℝ))) := by
      refine (ENNReal.toReal_mono ENNReal.ofReal_ne_top hA).trans ?_
      refine (ENNReal.toReal_ofReal (by positivity)).le.trans ?_
      exact mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
    have hAnn : 0 ≤ P.real {ω | (passageTime ω 0 z : ℝ) < (meanPassage P z).toReal - C * (R : ℝ) ^
      (7 / 8 : ℝ)} :=
      measureReal_nonneg
    have hgA : (meanPassage P z).toReal *
        P.real {ω | (passageTime ω 0 z : ℝ) < (meanPassage P z).toReal - C * (R : ℝ) ^ (7 / 8 : ℝ)}
          ≤
        w * R * (C * Real.exp (-(min c₁ c₂ * (R : ℝ) ^ (1 / 4 : ℝ)))) :=
      mul_le_mul hgw hAreal hAnn (mul_nonneg hw0 hR0.le)
    have hsmall := hR₂ R hRR₂ hR1
    have hmean' := hmean
    nlinarith

/-- The bounded-length raw minimizer is a physical proxy path for the passage time (Part V,
Proposition 2.3).
-/
theorem proxy_path
    (P : Measure Config) [IsProbabilityMeasure P]
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hPF : IsIIDWeights P F) (p : ℝ) (hp : 1 < p)
    (hMoment : ∫⁻ t, (t : ℝ≥0∞) ^ p ∂F < ∞)
    (hAtom : F {weightEssInf F} < (1 / 2 : ℝ≥0∞))
    (μ : PlaneNorm) (hμ : IsShapeNorm P μ)
    :
    ∃ K₀ : ℕ, 1 ≤ K₀ ∧ ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      (∀ R : ℕ, 1 ≤ R → ∀ z : ℤ × ℤ, z.1.natAbs + z.2.natAbs = R →
        Integrable (fun ω => (boundedMinimum ω 0 z (K₀ * R)).toReal) P ∧
        0 ≤ (∫ ω, (boundedMinimum ω 0 z (K₀ * R)).toReal ∂P) - (meanPassage P z).toReal ∧
        (∫ ω, (boundedMinimum ω 0 z (K₀ * R)).toReal ∂P) - (meanPassage P z).toReal ≤ C ∧
        P {ω | (passageTime ω 0 z : ℝ) < (meanPassage P z).toReal - C * (R : ℝ) ^ (7 / 8 : ℝ)} ≤
          ENNReal.ofReal (C * Real.exp (-(c * (R : ℝ) ^ (1 / 4 : ℝ))))) ∧
      (∀ ε : ℝ, 0 < ε → ∃ R₀ : ℕ, ∀ R : ℕ, R₀ ≤ R → 1 ≤ R → ∀ z : ℤ × ℤ,
        z.1.natAbs + z.2.natAbs = R →
          (∫ ω, (boundedMinimum ω 0 z (K₀ * R)).toReal ∂P) - (meanPassage P z).toReal ≤ ε ∧
          ∫ ω, |(boundedMinimum ω 0 z (K₀ * R)).toReal - (meanPassage P z).toReal| ∂P ≤ ε * R) :=
  proxy_path_core P F hPF p hp hMoment hAtom μ hμ

end AhlbergHoffman.Strict.Improvement
