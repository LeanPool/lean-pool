/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Arr.Defs
import LeanPool.FPPFluctuations.Arr.Abstract.Limit
import LeanPool.FPPFluctuations.Arr.Limit.Core
import LeanPool.FPPFluctuations.Arr.Pressure.Domination
import LeanPool.FPPFluctuations.Arr.Pressure.Main
import LeanPool.FPPFluctuations.Record.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! # The pressure bound for record limits -/

public section

open Filter MeasureTheory Topology
open IsotropicVariance IsotropicVariance.Paper FPPFluctuations.Record
open scoped ENNReal

namespace FPPFluctuations.Arr.ArrLimit

universe u

private theorem eventually_pressure_cutoff {X : Setting.{u} 1} (hnorm : X.IsNormalized)
    {m M : ℝ} (hm : 0 < m) (hX : ∀ ω x, m ≤ X.ρ ω x ∧ X.ρ ω x ≤ M)
    {L : ℕ → ℝ} (hL : IsRecordSeq X L) {B r h : ℝ} (hB : 0 < B) (hr : 0 < r)
    (j : ℤ) :
    ∀ᶠ k in atTop, |(j : ℝ)| * h * arrW (L k) (envelope X (L k)) ≤ B * r * L k := by
  have ht := ((Real.continuous_sqrt.tendsto 0).comp
    ((tendsto_envelope_div X hnorm hm hX).comp hL.2)).const_mul (|(j : ℝ)| * h)
  rw [Real.sqrt_zero, mul_zero] at ht
  filter_upwards [hL.2.eventually_ge_atTop (1 : ℝ),
    ht.eventually_lt_const (mul_pos hB hr)] with k hk hsmall
  have hLpos : 0 < L k := zero_lt_one.trans_le hk
  have hW : arrW (L k) (envelope X (L k)) =
      L k * Real.sqrt (envelope X (L k) / L k) := by
    calc
      _ = Real.sqrt ((L k) ^ 2 * (envelope X (L k) / L k)) := by
        unfold arrW
        congr 1
        field_simp [hLpos.ne']
      _ = _ := by rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hLpos.le]
  change |(j : ℝ)| * h * Real.sqrt (envelope X (L k) / L k) < B * r at hsmall
  rw [hW, mul_left_comm (|(j : ℝ)| * h)]
  simpa only [mul_comm (B * r)] using mul_le_mul_of_nonneg_left hsmall.le hLpos.le

private theorem summable_pressure_envelope {a : ℝ} (ha : 0 < a) (D : ℝ) :
    Summable fun j : ℤ => D * Real.exp (-a * |(j : ℝ)|) := by
  apply Summable.mul_left
  rw [summable_int_iff_summable_nat_and_neg]
  have hs := Real.summable_exp_nat_mul_iff.mpr (neg_lt_zero.mpr ha)
  constructor
  · simpa only [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _), mul_comm (-a)] using
    hs
  · simpa only [Int.cast_neg, Int.cast_natCast, abs_neg, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _),
      mul_comm (-a)] using hs

/-- (3) (pressure), l.272–275: a fixed integer `b₀` (depending only on the deterministic bounds)
such that for every positive rational `r` and all `h, λ > 0`,
`Σ_j (E e^{−λ Y_j})^{1/b₀} ≥ 1`, `Y_j = min_{x ∈ I₀, y ∈ I_j} 𝒟_{0,r}(x, y)`. -/
theorem pressure (m M : ℝ) : ∃ b₀ : ℕ, 0 < b₀ ∧
    ∀ (X : Setting.{u} 1) (_ : X.IsNormalized) (_ : 0 < m)
    (_ : ∀ ω x, m ≤ X.ρ ω x ∧ X.ρ ω x ≤ M) (L : ℕ → ℝ) (_ : IsRecordSeq X L)
    (μ : ProbabilityMeasure FieldArray) (_ : IsArrLimit X L μ) (r : ℚ) (hr : 0 < r) (h lam : ℝ),
    0 < h → 0 < lam →
      1 ≤ ∑' j : ℤ, (∫⁻ ζ, ENNReal.ofReal (Real.exp (-lam * cellMin ζ (pair 0 r hr) h j))
        ∂(μ : Measure FieldArray)) ^ ((b₀ : ℝ)⁻¹) := by
  obtain ⟨b₀, B₀, c₀, hb₀, hB₀, hc₀, hpre⟩ := pressure_prelim_of_trialScale m M
  refine ⟨b₀, hb₀, ?_⟩
  intro X hnorm hm hX L hL μ hμ r hr h lam hh hlam
  let p := pair 0 r hr
  have hrR : (0 : ℝ) < r := by exact_mod_cast hr
  let A (k : ℕ) := envelope X (L k)
  let Y (k : ℕ) (j : ℤ) (ζ : FieldArray) :=
    if |(j : ℝ)| * h * arrW (L k) (A k) ≤ B₀ * r * L k then cellMin ζ p h j
    else c₀ * |(j : ℝ)| * h * arrW (L k) (A k) / A k
  have heq (j : ℤ) : ∀ᶠ k in atTop, Y k j = fun ζ => cellMin ζ p h j := by
    filter_upwards [eventually_pressure_cutoff hnorm hm hX hL hB₀ hrR (h := h) j] with k hk
    funext ζ
    exact ite_eq_left hk
  have hmap (ℓ : ℝ) (k : ℕ) (j : ℤ) :
      ∫⁻ ζ, ENNReal.ofReal (Real.exp (-ℓ * Y k j ζ)) ∂(prelimLaw X (L k) (A k) : Measure FieldArray)
      =
        ∫⁻ ω, ENNReal.ofReal (Real.exp (-ℓ * cellMinTrunc X (L k) (A k) r h B₀ c₀ j ω)) ∂X.P := by
    have hc : Continuous (Y k j) := by
      by_cases hj : |(j : ℝ)| * h * arrW (L k) (A k) ≤ B₀ * r * L k
      · simpa only [Y, ite_eq_left hj] using continuous_cellMin p hh.le j
      · simpa only [Y, ite_eq_right hj] using
          (continuous_const : Continuous fun _ : FieldArray =>
            c₀ * |(j : ℝ)| * h * arrW (L k) (A k) / A k)
    rw [lintegral_prelimLaw X _ _ (hc.const_mul (-ℓ)).rexp.measurable.ennreal_ofReal]
    congr 1
    funext ω
    have he : Y k j (prelimField X (L k) (A k) ω) =
        cellMinTrunc X (L k) (A k) r h B₀ c₀ j ω := by
      unfold Y cellMinTrunc
      split_ifs
      · simp only [cellMin, cellMinPrelim, prelimField, ContinuousMap.coe_mk]
        change (⨅ (x : Set.Icc (-h / 2) (h / 2))
          (y : Set.Icc (h * j - h / 2) (h * j + h / 2)),
          prelimReal X (L k) (A k) ω (↑(0 : ℚ)) r ((x : ℝ), (y : ℝ))) = _
        rw [Rat.cast_zero]
      · rfl
    rw [he]
  obtain ⟨ε₀, L₀, hε₀, hpre⟩ := hpre r h lam hrR hh hlam
  obtain ⟨C, c, ε₁, L₁, hc, hε₁, hdom⟩ :=
    lintegral_exp_cellMinTrunc_le_of_trialScale m M B₀ c₀ r h lam hB₀ hc₀ hrR hh hlam
  let b : ℝ := (b₀ : ℝ)⁻¹
  have hb : 0 < b := inv_pos.mpr (by exact_mod_cast hb₀)
  let g (j : ℤ) := ENNReal.ofReal (max C 0 ^ b * Real.exp (-(c * b) * |(j : ℝ)|))
  refine pressure_of_tendsto hμ p hh hlam b₀ hb₀ Y ?_ heq g ?_ ?_ ?_
  · filter_upwards [eventually_record_trialScale hnorm hm hX hL L₀ hε₀] with k hk
    change 1 ≤ ∑' j : ℤ,
      (∫⁻ ζ, ENNReal.ofReal (Real.exp (-lam * Y k j ζ)) ∂(prelimLaw X (L k) (A k) : Measure
      FieldArray)) ^
        ((b₀ : ℝ)⁻¹)
    simp_rw [hmap]
    exact hpre X hnorm hm hX _ _ hk.1 hk.2.1 hk.2.2
  · exact (summable_pressure_envelope (mul_pos hc hb) _).tsum_ofReal_ne_top
  · filter_upwards [eventually_record_trialScale hnorm hm hX hL L₁ hε₁] with k hk
    intro j
    rw [hmap]
    apply (ENNReal.rpow_le_rpow
      ((hdom X hnorm hm hX _ _ hk.1 hk.2.1 hk.2.2 j).trans
        (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left ..)
          (Real.exp_nonneg _)))) hb.le).trans_eq
    rw [ENNReal.ofReal_rpow_of_nonneg (mul_nonneg (le_max_right C 0) (Real.exp_nonneg _)) hb.le,
      Real.mul_rpow (le_max_right C 0) (Real.exp_nonneg _), ← Real.exp_mul]
    rw [show -c * |(j : ℝ)| * b = -(c * b) * |(j : ℝ)| by ring]
  · intro j
    obtain ⟨D, d, ε₂, L₂, _hd, hε₂, hsq⟩ :=
      lintegral_exp_cellMinTrunc_le_of_trialScale m M B₀ c₀ r h (2 * lam)
        hB₀ hc₀ hrR hh (mul_pos two_pos hlam)
    refine ⟨ENNReal.ofReal (D * Real.exp (-d * |(j : ℝ)|)), ENNReal.ofReal_ne_top, ?_⟩
    filter_upwards [eventually_record_trialScale hnorm hm hX hL L₂ hε₂, heq j] with k hk he
    have hbound := hsq X hnorm hm hX _ _ hk.1 hk.2.1 hk.2.2 j
    rw [← hmap, he, show -(2 * lam) = -2 * lam by ring] at hbound
    exact hbound

end FPPFluctuations.Arr.ArrLimit
