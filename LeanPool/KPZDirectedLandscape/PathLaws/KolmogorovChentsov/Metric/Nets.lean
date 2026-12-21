/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import Mathlib.Topology.MetricSpace.CoveringNumbers
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic
import Mathlib.Topology.MetricSpace.Pseudo.Basic

/-!
# KC-18: internal nets of a finite set and a chain into them

Interface of helper item KC-18. Uses `Metric.coveringNumber_subset_le` (covering numbers are not
monotone in the set; K–U slip KU1).
-/

@[expose] public section

namespace PathLaws

open scoped ENNReal NNReal

/-- Internal nets with dyadic covering bounds give eventually stationary chains
for finite sets (Krätschmer–Urusov, Theorem 1.1, chaining step). -/
theorem exists_kc_net_chain {Θ : Type*} [MetricSpace Θ] {C₀ Q : ℝ} (hC₀ : 0 < C₀)
    (hcov : ∀ η : ℝ≥0, 0 < η → (η : ℝ) ≤ Metric.diam (Set.univ : Set Θ) →
      (Metric.coveringNumber η (Set.univ : Set Θ) : ℝ≥0∞) ≤ ENNReal.ofReal (C₀ * (η : ℝ) ^ (-Q)))
    (hΔ : 0 < Metric.diam (Set.univ : Set Θ)) (J : Finset Θ) :
    ∃ (N : ℕ → Finset Θ) (φ : ℕ → Θ → Θ),
      (∀ n, ((N n).card : ℝ) ≤
        C₀ * 2 ^ Q * Metric.diam (Set.univ : Set Θ) ^ (-Q) * 2 ^ ((n : ℝ) * Q)) ∧
      (∀ n, ∀ u ∈ J, φ n u ∈ N n ∧ dist u (φ n u) ≤ Metric.diam (Set.univ : Set Θ) / 2 ^ n) ∧
      ∀ u ∈ J, ∃ N₀, ∀ n ≥ N₀, φ n u = u := by
  classical
  let Δ := Metric.diam (Set.univ : Set Θ)
  let ε (n : ℕ) : ℝ≥0 := ⟨Δ / 2 ^ n, by positivity⟩
  have hfin (n : ℕ) : Metric.coveringNumber (ε n) (J : Set Θ) ≠ ⊤ := by
    have hb := Metric.coveringNumber_le_encard_self (ε := ε n) (J : Set Θ)
    rw [Set.encard_coe_eq_coe_finsetCard] at hb
    exact ne_top_of_le_ne_top (by simp) hb
  let S (n : ℕ) := Metric.minimalCover (ε n) (J : Set Θ)
  have hsfin (n : ℕ) : (S n).Finite := Metric.finite_minimalCover
  let N (n : ℕ) := (hsfin n).toFinset
  have hsub (n : ℕ) : (N n : Set Θ) ⊆ (J : Set Θ) := by
    simpa only [N, Set.Finite.coe_toFinset] using
      (Metric.minimalCover_subset (ε := ε n) (A := (J : Set Θ)))
  have hcover (n : ℕ) (u : Θ) (hu : u ∈ J) :
      ∃ v ∈ N n, dist u v ≤ Δ / 2 ^ n := by
    obtain ⟨v, hv, hd⟩ := Metric.isCover_minimalCover (hfin n) hu
    refine ⟨v, (hsfin n).mem_toFinset.mpr hv, ?_⟩
    have hd' := edist_le_coe.mp hd
    exact NNReal.coe_le_coe.mpr hd'
  let φ (n : ℕ) (u : Θ) := if hu : u ∈ J then (hcover n u hu).choose else u
  have hφ (n : ℕ) (u : Θ) (hu : u ∈ J) :
      φ n u ∈ N n ∧ dist u (φ n u) ≤ Δ / 2 ^ n := by
    simpa only [φ, hu, dite_true] using (hcover n u hu).choose_spec
  refine ⟨N, φ, ?_, hφ, ?_⟩
  · intro n
    have hεpos : 0 < ε n / 2 := by
      apply NNReal.coe_pos.mp
      change 0 < Δ / 2 ^ n / 2
      exact div_pos (div_pos hΔ (by positivity)) (by norm_num)
    have hεle : ((ε n / 2 : ℝ≥0) : ℝ) ≤ Δ := by
      change Δ / 2 ^ n / 2 ≤ Δ
      have hp : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
      have hdiv : Δ / 2 ^ n ≤ Δ := div_le_self (le_of_lt hΔ) hp
      have hh : Δ / 2 ^ n / 2 ≤ Δ / 2 ^ n := div_le_self (by positivity) (by norm_num)
      exact hh.trans hdiv
    have hb := Metric.coveringNumber_subset_le (ε := ε n) (Set.subset_univ (J : Set Θ))
    have hc : ((N n).card : ℝ≥0∞) ≤ ENNReal.ofReal (C₀ * ((ε n / 2 : ℝ≥0) : ℝ) ^ (-Q)) := by
      have he : ((N n).card : ℕ∞) = Metric.coveringNumber (ε n) (J : Set Θ) := by
        rw [← Metric.encard_minimalCover (hfin n)]
        exact (hsfin n).encard_eq_coe_toFinset_card.symm
      rw [← he] at hb
      exact (ENat.toENNReal_le.mpr hb).trans (hcov (ε n / 2) hεpos hεle)
    have hr := ENNReal.toReal_le_of_le_ofReal
      (mul_nonneg hC₀.le (Real.rpow_nonneg (by positivity) _)) hc
    simp only [ENNReal.toReal_natCast] at hr
    have heq : C₀ * ((ε n / 2 : ℝ≥0) : ℝ) ^ (-Q) =
        C₀ * 2 ^ Q * Δ ^ (-Q) * 2 ^ ((n : ℝ) * Q) := by
      change C₀ * (Δ / 2 ^ n / 2) ^ (-Q) = _
      rw [Real.div_rpow (by positivity) (by norm_num),
        Real.div_rpow hΔ.le (by positivity),
        Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
        ← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 2),
        show (n : ℝ) * -Q = -((n : ℝ) * Q) by ring,
        Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
      simp only [div_eq_mul_inv, inv_inv]
      dsimp only [Δ]
      ring
    rw [heq] at hr
    exact hr
  · intro u hu
    obtain ⟨r, hr, hball⟩ := Metric.exists_ball_inter_eq_singleton_of_mem_discrete
      J.finite_toSet.isDiscrete hu
    obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (div_pos hr hΔ)
      (by norm_num : (1 / 2 : ℝ) < 1)
    refine ⟨k, fun n hn => ?_⟩
    have hd : Δ / 2 ^ n < r := by
      have hp : (1 / 2 : ℝ) ^ n ≤ (1 / 2 : ℝ) ^ k :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) hn
      have hh : (1 / 2 : ℝ) ^ n < r / Δ := lt_of_le_of_lt hp hk
      have hh' := (lt_div_iff₀ hΔ).mp hh
      simpa only [div_pow, one_pow, div_eq_mul_inv, one_mul, inv_pow, mul_comm] using hh'
    have hv := hφ n u hu
    have hm : φ n u ∈ Metric.ball u r ∩ (J : Set Θ) :=
      ⟨by rw [Metric.mem_ball, dist_comm]; exact lt_of_le_of_lt hv.2 hd,
        hsub n hv.1⟩
    rw [hball] at hm
    exact Set.mem_singleton_iff.mp hm

end PathLaws

end
