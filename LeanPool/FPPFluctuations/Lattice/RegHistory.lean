/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.RegHistory.Fields
public import Mathlib.Analysis.Calculus.Deriv.Basic
import LeanPool.FPPFluctuations.Lattice.RegHistory.Deterministic
import LeanPool.FPPFluctuations.Lattice.RegHistory.Moments
import LeanPool.FPPFluctuations.Lattice.RegHistory.Ratios
import LeanPool.FPPFluctuations.Lattice.RegSoft.Coercive

/-!
# Testing a proposed crossing from its past

The geometric strip history is past measurable, bounds every crossing-height
sequence simultaneously, and has a uniform exponential estimate
(regularity.tex, lines 374–406).
-/

public section

open MeasureTheory ProbabilityTheory Filter Set CurvatureVariance
open scoped NNReal ENNReal Topology BigOperators

namespace FPPLattice

/-- History estimates conditional on the soft-strip bounds and the scale powers. -/
theorem reg_history_test_of_atom_lt_half_of_inputs
    (h_reg_soft_mean_and_deficit_of_atom_lt_half : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
      (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
      (hatom : F {minWeight F} < 1 / 2)
      (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
      (μ : PtNorm 1) (hμ : IsTimeConstant P μ),
      ∃ a₀ M c C : ℝ, 0 < a₀ ∧ M > 2 * a₀ + 1 ∧ 0 < c ∧ 0 < C ∧
        ∃ (N : ℕ) (_hN : 2 ≤ N),
        ∀ t : ℝ, |t| ≤ 1 → ∀ (s : ℕ) (_hs : N ≤ s), ∀ h : ℝ, ∀ a a' : ℤ, |a' - a| = s →
          let b := deriv (slopeCost μ) t
          let q := scaleR μ s t
          let hq : 0 < q := (scaleR_spec μ (by exact_mod_cast (show 0 < s by omega)) t).1
          let G := fun ω => (regSoft μ t b M h q hq a a' ω).toReal
          let Z := fun ω => (regDeficit μ t b a₀ h q hq a a' ω).toReal
          (∀ᵐ ω ∂P,
            ⊥ < regSoft μ t b M h q hq a a' ω ∧ regSoft μ t b M h q hq a a' ω < ⊤ ∧
            regDeficit μ t b a₀ h q hq a a' ω < ⊤ ∧ 0 ≤ Z ω ∧ -Z ω ≤ G ω) ∧
          Integrable G P ∧ Integrable (fun ω => (G ω) ^ 2) P ∧
          Integrable (fun ω => Real.exp (c * Z ω)) P ∧
          c ≤ (∫ ω, G ω ∂P) ∧ (∫ ω, (G ω) ^ 2 ∂P) ≤ C ∧
          (∫ ω, Real.exp (c * Z ω) ∂P) ≤ C)
    (h_reg_tangent_and_scale_powers_of_atom_lt_half : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
      (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
      (_hatom : F {minWeight F} < 1 / 2)
      (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
      (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
      ∃ p₀ P₀ β₀ β₁ c C u₀ : ℝ,
        1 < p₀ ∧ p₀ ≤ P₀ ∧ 0 < β₀ ∧ β₀ ≤ β₁ ∧ β₁ < 1 / 2 ∧
        0 < c ∧ 0 < C ∧ 0 < u₀ ∧
        ∀ t : ℝ, |t| ≤ 1 →
          (∀ u : ℝ, 0 < u → u ≤ u₀ →
            let b := deriv (slopeCost μ) t
            c * secondDiff μ t u ≤ regTangent μ t b u ∧
            regTangent μ t b u ≤ 2 * secondDiff μ t u ∧
            c * secondDiff μ t u ≤ regTangent μ t b (-u) ∧
            regTangent μ t b (-u) ≤ 2 * secondDiff μ t u) ∧
          (∀ u v : ℝ, 0 < u → u ≤ v → v ≤ u₀ →
            c * (v / u) ^ p₀ * secondDiff μ t u ≤ secondDiff μ t v ∧
            secondDiff μ t v ≤ C * (v / u) ^ P₀ * secondDiff μ t u) ∧
          (∀ r s : ℝ, 1 ≤ r → r ≤ s →
            c * (s / r) ^ β₀ * scaleR μ r t ≤ scaleR μ s t ∧
            scaleR μ s t ≤ C * (s / r) ^ β₁ * scaleR μ r t))
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hatom : F {minWeight F} < 1 / 2)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    ∃ (L : ℕ) (M a₀ ε lam γ c C : ℝ) (hL : 2 ≤ L),
      0 < a₀ ∧ 2 * a₀ + 1 < M ∧ 0 < ε ∧ 0 < lam ∧ 0 < γ ∧ 0 < c ∧ 0 < C ∧
      ∃ (N : ℕ) (_hN : 6 ≤ N),
      ∀ (n : ℕ) (_hn : N ≤ n), ∀ t : ℝ, |t| ≤ 1 → ∀ i y : ℤ,
        let b := deriv (slopeCost μ) t
        let J := regHistoryIndices L n
        let H := regHistory μ t b M a₀ ε L n hL (by omega) i y
        c * Real.log n ≤ J.card ∧ StronglyMeasurable[regPast i] H ∧
        Integrable H P ∧ Integrable (fun ω => H ω ^ 2) P ∧
        Integrable (fun ω => Real.exp (-lam * H ω)) P ∧
        (∫ ω, H ω ^ 2 ∂P) ≤ C * (J.card : ℝ) ^ 2 ∧
        (∫ ω, Real.exp (-lam * H ω) ∂P) ≤ Real.exp (-γ * J.card) ∧
        (∀ᵐ ω ∂P, ∀ hgt : ℕ → ℤ, hgt 0 = y →
          H ω ≤ ∑ l ∈ J,
            (∑ j ∈ Finset.range (l + 1),
              (regStripCost μ t b (i - (regLag L n j : ℤ)) (i - (regLag L n (j + 1) : ℤ))
                (hgt j) (hgt (j + 1)) ω).toReal) / regLagScale μ t L n l) := by
  obtain ⟨a₀, M, c₀, C₀, ha₀, hM, hc₀, hC₀, S, hS, hsoft⟩ :=
    h_reg_soft_mean_and_deficit_of_atom_lt_half F hexp hatom P hP μ hμ
  obtain ⟨_, _, β, _, d, _, _, _, _, hβ, _, _, hd, _, _, hpowers⟩ :=
    h_reg_tangent_and_scale_powers_of_atom_lt_half F hexp hatom P hP μ hμ
  obtain ⟨ε, lam, γ, B, hε, hlam, hγ, hB, hmoment⟩ :=
    reg_history_step_moments c₀ C₀ hc₀ hC₀
  let ρ := max ((M + 2 * a₀) / a₀) ((1 + ε) / ε)
  have hρ : 0 < ρ :=
    (div_pos (by linarith only [hε]) hε).trans_le (le_max_right _ _)
  have hρM : M ≤ a₀ * ρ := by
    have h : M + 2 * a₀ ≤ ρ * a₀ := (div_le_iff₀ ha₀).mp (le_max_left _ _)
    rw [mul_comm ρ] at h
    linarith only [h, ha₀]
  have hρε : 1 + ε ≤ ρ * ε := (div_le_iff₀ hε).mp (le_max_right _ _)
  obtain ⟨L, hL, hscale⟩ := reg_history_exists_scale_ratio μ hβ hd hρ
  have hlog : 0 < Real.log (L : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < L by omega))
  refine ⟨L, M, a₀, ε, lam, γ, (8 * Real.log (L : ℝ))⁻¹, B, hL, ha₀, hM, hε, hlam,
    hγ, by positivity, hB, max 16 (S ^ 4), by omega, ?_⟩
  intro n hn t ht i y b J H
  have hn₁ : 1 ≤ n := by omega
  have hn₁₆ : 16 ≤ n := (le_max_left _ _).trans hn
  have hgap (j : ℕ) : S ≤ regLag L n (j + 1) - regLag L n j :=
    reg_history_gap_ge hL ((le_max_right _ _).trans hn) j
  have hscale' := hscale t (fun r s hr hrs => ((hpowers t ht).2.2 r s hr hrs).1) n hn₁
  let a := fun j => i - (regLag L n j : ℤ)
  let h := (y : ℝ) - t * i
  let q := regLagScale μ t L n
  let hq := regLagScale_pos μ t hL hn₁
  let G := fun j ω => (regSoft μ t b M h (q j) (hq j) (a j) (a (j + 1)) ω).toReal
  let Z := fun j ω => (regDeficit μ t b a₀ h (q j) (hq j) (a j) (a (j + 1)) ω).toReal
  let X := fun j ω => G j ω - ε * Z j ω
  have hwidth (j : ℕ) : |a (j + 1) - a j| =
      ((regLag L n (j + 1) - regLag L n j : ℕ) : ℤ) :=
    regHistory_cut_abs_sub hL hn₁ j i
  have hdata (j : ℕ) :=
    hsoft t ht (regLag L n (j + 1) - regLag L n j) (hgap j) h (a j) (a (j + 1)) (hwidth j)
  have hG (j : ℕ) : Measurable (G j) := (regSoft_measurable μ t b M h (q j) (hq j) _ _).ereal_toReal
  have hZ (j : ℕ) : Measurable (Z j) := (regDeficit_measurable μ t b a₀ h (q j) (hq j) _
    _).ereal_toReal
  have hm (j : ℕ) :=
    hmoment P (G j) (Z j) (hG j) (hZ j) ((hdata j).1.mono fun _ hw => hw.2.2.2)
      (hdata j).2.1 (hdata j).2.2.1 (hdata j).2.2.2.1
      (hdata j).2.2.2.2.1 (hdata j).2.2.2.2.2.1 (hdata j).2.2.2.2.2.2
  have hX (j : ℕ) : Measurable (X j) := (hG j).sub ((hZ j).const_mul ε)
  have hind : iIndepFun X P := regHistory_iIndepFun F P hP μ t b M a₀ ε hL hn₁ i y
  obtain ⟨hi, hi₂, hie, h₂, he⟩ := reg_history_sum_moments J X hX hind lam γ B (fun j _ => hm j)
  refine ⟨regHistory_log_le_card hL hn₁₆, regHistory_stronglyMeasurable μ t b M a₀ ε hL hn₁ i y,
    hi, hi₂, hie, h₂, he, ?_⟩
  have hae : ∀ᵐ ω ∂P, ∀ j : ℕ,
      ⊥ < regSoft μ t b M h (q j) (hq j) (a j) (a (j + 1)) ω ∧
        regSoft μ t b M h (q j) (hq j) (a j) (a (j + 1)) ω < ⊤ ∧
        regDeficit μ t b a₀ h (q j) (hq j) (a j) (a (j + 1)) ω < ⊤ ∧ 0 ≤ Z j ω := by
    rw [ae_all_iff]
    intro j
    exact (hdata j).1.mono fun _ hw => ⟨hw.1, hw.2.1, hw.2.2.1, hw.2.2.2.1⟩
  filter_upwards [hae] with ω hw hgt hy
  exact reg_history_le_sum_prefixes μ t b M a₀ ε hL hn₁ i y ω ha₀
    (by linarith only [hM]) hε hρε hρM hscale' (fun j => hS.trans (hgap j)) (fun j _ => hw j) hgt hy

end FPPLattice
