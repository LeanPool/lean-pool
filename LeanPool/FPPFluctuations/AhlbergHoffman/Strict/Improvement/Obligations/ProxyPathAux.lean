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
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Scale
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Detours
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.DetourCostLaw
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.CappedMinimumMomentsAuxBasic
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.CappedMinimumMomentsAux
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.CappedMinimumPassageAuxBasic
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.CappedMinimumPassageAux
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.ProxyPathAuxBasic

/-!
# Probabilistic lemmas for `proxy_path`

Source: Part V, Proposition 2.3 and Section 2 (proof of Part V, Proposition 2.3).

* `lintegral_boundedMinimum_le`: the raw bounded minimum over at most `K R ≥ 9 R` steps has mean at
most `w R`
  (the coordinate path with detours, `E W_b = w` for every bond), so it is integrable for every `R`;
* `prob_passage_lt_cap`: `P(T < F)` is at most the cheap-long-path probability plus the upper tail
of `F` (Part V, Section 2);
* `integrable_toReal_and_mean_le`, `integral_le_add_of_surgery`: `T ≤ C ≤ F + B` gives
integrability, `E T ≤ E C`
  and `E C - E T ≤ 2 ε` when `E B ≤ ε` and `|E F - E T| ≤ ε`;
* `prob_lt_sub_le`: `P(T < g - C s) ≤ P(T < F) + P(F < E F - s)` when `g ≤ E F + 1`, `s ≥ 1`, `C ≥
2` (Part V, Section 2).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Strict.Improvement.ProxyPath

/-- The raw bounded minimum over at most `K R ≥ 9 R` steps has mean at most `E W_b · R`. -/
theorem lintegral_boundedMinimum_le
    (P : Measure Config)
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hPF : IsIIDWeights P F) (p : ℝ) (hp : 1 < p)
    (hMoment : ∫⁻ t, (t : ℝ≥0∞) ^ p ∂F < ∞)
    (hAtom : F {weightEssInf F} < (1 / 2 : ℝ≥0∞))
    (μ : PlaneNorm) (hμ : IsShapeNorm P μ)
    (K : ℕ) (hK : 9 ≤ K) (R : ℕ) (z : ℤ × ℤ) (hz : z.1.natAbs + z.2.natAbs = R) :
    ∫⁻ ω, boundedMinimum ω 0 z (K * R) ∂P ≤ (∫⁻ ω, (detourCost ω 0 false : ℝ≥0∞) ∂P) * R := by
  have hz' : (z.1 - (0 : ℤ × ℤ).1).natAbs + (z.2 - (0 : ℤ × ℤ).2).natAbs = R := by simpa using hz
  obtain ⟨bonds, hlen, hb⟩ := exists_detour_walk R 0 z hz'
  have hB1 : ∀ ω : Config, boundedMinimum ω 0 z (K * R) ≤
      (bonds.map fun b => (detourCost ω b.1 b.2 : ℝ≥0∞)).sum := by
    intro ω
    obtain ⟨γ, h9, hcost⟩ := hb ω
    exact (boundedMinimum_le_of_walk ω γ (h9.trans (Nat.mul_le_mul_right R hK))).trans hcost
  have hbond : ∀ b ∈ bonds, ∫⁻ ω, (detourCost ω b.1 b.2 : ℝ≥0∞) ∂P =
      ∫⁻ ω, (detourCost ω 0 false : ℝ≥0∞) ∂P := by
    intro b _
    rw [← lintegral_map measurable_coe_nnreal_ennreal (measurable_detourCost b.1 b.2),
      detourCost_law P F hPF p hp hMoment hAtom μ hμ b.1 b.2,
      lintegral_map measurable_coe_nnreal_ennreal (measurable_detourCost 0 false)]
  calc ∫⁻ ω, boundedMinimum ω 0 z (K * R) ∂P
      ≤ ∫⁻ ω, (bonds.map fun b => (detourCost ω b.1 b.2 : ℝ≥0∞)).sum ∂P := lintegral_mono hB1
    _ = bonds.length * ∫⁻ ω, (detourCost ω 0 false : ℝ≥0∞) ∂P := lintegral_bonds_sum P _ bonds hbond
    _ = (∫⁻ ω, (detourCost ω 0 false : ℝ≥0∞) ∂P) * R := by rw [hlen, mul_comm]

/-- `T < F` forces a long cheap simple path, or a large upward deviation of `F` (Part V, Section 2).
-/
theorem prob_passage_lt_cap (P : Measure Config)
    (ε₀ c₁ C₁ c₂ w : ℝ) (hε₀ : 0 < ε₀) (hC₁ : 0 ≤ C₁) (k R : ℕ) (hR1 : 1 ≤ R) (z : ℤ × ℤ) (M : ℝ≥0)
    (hkw : w + 1 < ε₀ * k)
    (hfin : ∀ ω : Config, boundedMinimum (fun e => min (ω e) M) 0 z (k * R) < ⊤)
    (hEF : ∫ ω, (boundedMinimum (fun e => min (ω e) M) 0 z (k * R)).toReal ∂P ≤ w * R)
    (hcheap : P {ω : Config | ∃ x ∈ ({0} : Finset (ℤ × ℤ)), ∃ y : ℤ × ℤ, ∃ γ : grid.Walk x y,
          γ.IsPath ∧ k * R + 1 ≤ γ.length ∧
          (γ.darts.map fun d => (min (ω ⟨d.edge, d.edge_mem⟩ : ℝ≥0∞) ⊤).toReal).sum ≤
            ε₀ * γ.length} ≤
      ENNReal.ofReal (C₁ * Real.exp (-c₁ * ((k * R + 1 : ℕ) : ℝ))))
    (hup : P {ω : Config | (∫ ω', (boundedMinimum (fun e => min (ω' e) M) 0 z (k * R)).toReal ∂P) +
      R <
          (boundedMinimum (fun e => min (ω e) M) 0 z (k * R)).toReal} ≤
      ENNReal.ofReal (2 * Real.exp (-(c₂ * (R : ℝ) ^ (1 / 2 : ℝ))))) :
    P {ω : Config | (passageTime ω 0 z : ℝ≥0∞) < boundedMinimum (fun e => min (ω e) M) 0 z (k * R)}
      ≤
      ENNReal.ofReal (C₁ * Real.exp (-c₁ * ((k * R + 1 : ℕ) : ℝ)) +
        2 * Real.exp (-(c₂ * (R : ℝ) ^ (1 / 2 : ℝ)))) := by
  have hR0 : (0 : ℝ) < R := by exact_mod_cast hR1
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
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
  rw [ENNReal.ofReal_add (by positivity) (by positivity)]
  exact add_le_add hcheap hup

/-- If `T ≤ C` and `C` has finite mean then `C` is integrable and `E T ≤ E C`. -/
theorem integrable_toReal_and_mean_le {P : Measure Config} {T C : Config →
  ℝ≥0∞}
    (hC : Measurable C) (hTC : ∀ ω, T ω ≤ C ω) (hfin : ∫⁻ ω, C ω ∂P ≠ ⊤) :
    Integrable (fun ω => (C ω).toReal) P ∧ (∫⁻ ω, T ω ∂P).toReal ≤ ∫ ω, (C ω).toReal ∂P := by
  refine ⟨integrable_toReal_of_lintegral_ne_top hC.aemeasurable hfin, ?_⟩
  rw [integral_toReal hC.aemeasurable (ae_lt_top hC hfin)]
  exact ENNReal.toReal_mono hfin (lintegral_mono hTC)

/-- `C ≤ F + B` with `E B ≤ ε` and `|E F - E T| ≤ ε` gives `E C - E T ≤ 2 ε`. -/
theorem integral_le_add_of_surgery {P : Measure Config} {T F C B : Config
  → ℝ≥0∞}
    (hF : Measurable F) (hC : Measurable C) (hCFB : ∀ ω, C ω ≤ F ω + B ω)
    (hFfin : ∫⁻ ω, F ω ∂P ≠ ⊤) (hCfin : ∫⁻ ω, C ω ∂P ≠ ⊤) {ε : ℝ} (hε : 0 ≤ ε)
    (hB : ∫⁻ ω, B ω ∂P ≤ ENNReal.ofReal ε)
    (hFT : |(∫ ω, (F ω).toReal ∂P) - (∫⁻ ω, T ω ∂P).toReal| ≤ ε) :
    (∫ ω, (C ω).toReal ∂P) - (∫⁻ ω, T ω ∂P).toReal ≤ 2 * ε := by
  have hBfin : ∫⁻ ω, B ω ∂P ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hB
  rw [integral_toReal hC.aemeasurable (ae_lt_top hC hCfin)]
  rw [integral_toReal hF.aemeasurable (ae_lt_top hF hFfin)] at hFT
  have h1 : ∫⁻ ω, C ω ∂P ≤ ∫⁻ ω, F ω ∂P + ∫⁻ ω, B ω ∂P :=
    (lintegral_mono hCFB).trans (lintegral_add_left hF _).le
  have h2 : (∫⁻ ω, C ω ∂P).toReal ≤ (∫⁻ ω, F ω ∂P).toReal + ε := by
    calc (∫⁻ ω, C ω ∂P).toReal ≤ (∫⁻ ω, F ω ∂P + ∫⁻ ω, B ω ∂P).toReal :=
          ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hFfin, hBfin⟩) h1
      _ = (∫⁻ ω, F ω ∂P).toReal + (∫⁻ ω, B ω ∂P).toReal := ENNReal.toReal_add hFfin hBfin
      _ ≤ (∫⁻ ω, F ω ∂P).toReal + ε := by
          refine add_le_add le_rfl ?_
          exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hB).trans_eq (ENNReal.toReal_ofReal hε)
  have h3 := (abs_le.1 hFT).2
  linarith

/-- The lower tail of `T`: `P(T < g - C s) ≤ P(T < F) + P(F < E F - s)` when `g ≤ E F + 1`, `s ≥ 1`,
`C ≥ 2`.
-/
theorem prob_lt_sub_le {P : Measure Config} {Tn : Config → ℝ≥0}
    {Fe : Config → ℝ≥0∞} {g a b s Cc : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hTF : P {ω | (Tn ω : ℝ≥0∞) < Fe ω} ≤ ENNReal.ofReal a)
    (hF : P {ω | (Fe ω).toReal < (∫ ω', (Fe ω').toReal ∂P) - s} ≤ ENNReal.ofReal b)
    (hmean : g ≤ (∫ ω, (Fe ω).toReal ∂P) + 1) (hs : 1 ≤ s) (hC : 2 ≤ Cc) :
    P {ω | (Tn ω : ℝ) < g - Cc * s} ≤ ENNReal.ofReal (a + b) := by
  have hCs : 1 ≤ (Cc - 1) * s := by nlinarith
  have hsub : {ω | (Tn ω : ℝ) < g - Cc * s} ⊆ {ω | (Tn ω : ℝ≥0∞) < Fe ω} ∪
      {ω | (Fe ω).toReal < (∫ ω', (Fe ω').toReal ∂P) - s} := by
    intro ω hω
    by_cases h1 : (Tn ω : ℝ≥0∞) < Fe ω
    · exact Or.inl h1
    · right
      have h1' : Fe ω ≤ Tn ω := not_lt.1 h1
      have h2 : (Fe ω).toReal ≤ (Tn ω : ℝ) := by
        have := ENNReal.toReal_mono ENNReal.coe_ne_top h1'
        simpa using this
      have hω' : (Tn ω : ℝ) < g - Cc * s := hω
      change (Fe ω).toReal < (∫ ω', (Fe ω').toReal ∂P) - s
      nlinarith
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
  rw [ENNReal.ofReal_add ha hb]
  exact add_le_add hTF hF

end AhlbergHoffman.Strict.Improvement.ProxyPath
