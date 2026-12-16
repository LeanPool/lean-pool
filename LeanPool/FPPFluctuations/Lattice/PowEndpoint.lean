/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import LeanPool.FPPFluctuations.Lattice.PowPinCore
public import LeanPool.FPPFluctuations.Lattice.CorIncrement.Isometry
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.TimeConstant.IsTimeConstant
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import LeanPool.FPPFluctuations.Lattice.PowEndpoint.Confinement
import LeanPool.FPPFluctuations.Lattice.PowPinCore.LowerTail
import LeanPool.FPPFluctuations.Lattice.PowEndpoint.Oscillation
import LeanPool.FPPFluctuations.Lattice.PowEndpoint.StartProbability
import LeanPool.FPPFluctuations.Lattice.PowEndpoint.MeanIncrement
import LeanPool.FPPFluctuations.Lattice.PowEndpoint.Rates
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Model

/-! A common endpoint for the two pinned strip costs (power.tex, lines 390–417,
and intrinsic.tex, lines 345–346). -/

public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology BigOperators

namespace FPPLattice

open CurvatureVariance CurvatureVariance.Infra.FPP

private theorem pow_endpoint_eventually_derivative_gap :
    ∀ᶠ n : ℕ in atTop, (Real.log n) ^ (-50 : ℝ) ≤ (Real.log n) ^ (-4 : ℝ) / 6 := by
  have ht : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hs := ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 46)).comp ht).eventually
    (eventually_le_nhds (show (0 : ℝ) < 1 / 6 by norm_num))
  filter_upwards [ht.eventually_ge_atTop 1, hs] with n hn hs
  simp only [Function.comp_apply] at hs
  have hp := mul_le_mul_of_nonneg_right hs (Real.rpow_nonneg (zero_le_one.trans hn) (-4 : ℝ))
  rw [← Real.rpow_add (zero_lt_one.trans_le hn), show (-46 : ℝ) + -4 = -50 by norm_num] at hp
  linarith only [hp]

private theorem pow_endpoint_div_lam_sq_le {n : ℕ} (hlog : 1 ≤ Real.log n)
    {lam : ℝ} (hlam : (Real.log n) ^ (-4 : ℝ) ≤ lam) :
    (5 / 8 : ℝ) ^ powEndpointDepth n / lam ^ (2 : ℕ) ≤ (Real.log n) ^ (-8 / 3 : ℝ) := by
  have hlog₀ := zero_lt_one.trans_le hlog
  have hpos : 0 < (Real.log n) ^ (-4 : ℝ) := Real.rpow_pos_of_pos hlog₀ _
  calc
    _ ≤ (Real.log n) ^ (-32 / 3 : ℝ) / ((Real.log n) ^ (-4 : ℝ)) ^ (2 : ℕ) :=
      (div_le_div_of_nonneg_right (pow_endpoint_dyadic_decay hlog) (sq_nonneg _)).trans
        (div_le_div_of_nonneg_left (Real.rpow_nonneg hlog₀.le _) (sq_pos_of_pos hpos)
          (pow_le_pow_left₀ hpos.le hlam 2))
    _ = _ := by
      rw [← Real.rpow_mul_natCast hlog₀.le, ← Real.rpow_sub hlog₀]
      norm_num

private theorem pow_endpoint_radius_times_error_tendsto (B : ℝ) (hB : 0 ≤ B) :
    Tendsto (fun n : ℕ => 4 * (powEndpointRadius n : ℝ) *
      (B * (n : ℝ) ^ (-1 / 16 : ℝ) + (Real.log n) ^ (-50 : ℝ))) atTop (𝓝 0) := by
  have hn := tendsto_natCast_atTop_atTop (R := ℝ)
  have hl := Real.tendsto_log_atTop.comp hn
  have ht₁ := ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 32)).comp hn).const_mul B
  have ht₂ := ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 34)).comp hl).const_mul 64
  have ht : Tendsto (fun n : ℕ => B * (n : ℝ) ^ (-1 / 32 : ℝ) +
    64 * (Real.log n) ^ (-34 : ℝ)) atTop (𝓝 0) := by
    simpa only [Function.comp_apply, mul_zero, add_zero, neg_div] using ht₁.add ht₂
  apply squeeze_zero' (Eventually.of_forall (fun n => by positivity)) ?_ ht
  filter_upwards [pow_endpoint_eventually_radius (1 / 32) (by norm_num) 4 (by norm_num),
    hl.eventually_gt_atTop 1, eventually_ge_atTop (1 : ℕ)] with n hr hlog hn₁
  have hn₀ : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hlog₀ : 0 < Real.log n := zero_lt_one.trans hlog
  have hr' := pow_endpoint_radius_le_log hlog
  rw [mul_add]
  apply add_le_add
  · have hh := mul_le_mul_of_nonneg_right hr (mul_nonneg hB (Real.rpow_nonneg hn₀.le (-1 / 16 : ℝ)))
    exact hh.trans_eq (by
      rw [mul_left_comm, ← Real.rpow_add hn₀]
      norm_num)
  · have hh := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr' (by norm_num : (0 : ℝ) ≤
    4))
      (Real.rpow_nonneg hlog₀.le (-50 : ℝ))
    refine hh.trans_eq ?_
    rw [← mul_assoc, mul_assoc (4 * 16 : ℝ), ← Real.rpow_natCast,
      ← Real.rpow_add hlog₀]
    norm_num

/-- Under the published reversed linear-increment and circle-regularity inputs,
the optimizer for the first start is within one of optimal for the second start. -/
theorem pow_common_endpoint_of_atom_lt_half_of_inputs
    (h_integral_sq_sub_corLinearEntry_le :
      ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F],
        (∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F) →
        F {minWeight F} < 1 / 2 → ∀ (P : Measure (Config 1)) [IsProbabilityMeasure P],
          IsIIDWeights P F → ∀ μ : PtNorm 1, IsTimeConstant P μ →
            ∀ κ : ℝ, 0 < κ →
              ∃ C : ℝ, 0 < C ∧ ∀ (k N : ℤ), |k| ≤ 1 → 2 ≤ N →
                ∀ q : ℝ, |q| ≤ corVertical μ k - κ → ∀ i j : ℤ,
                  (∀ᵐ ω ∂P, ∃ u v : ℝ, corLinearEntry k N q i ω = (u : EReal) ∧
                    corLinearEntry k N q j ω = (v : EReal)) ∧
                  Integrable (fun ω => ((corLinearEntry k N q i ω).toReal -
                    (corLinearEntry k N q j ω).toReal) ^ 2) P ∧
                  (∫ ω, ((corLinearEntry k N q i ω).toReal -
                    (corLinearEntry k N q j ω).toReal) ^ 2 ∂P) ≤ C * |(i : ℝ) - j|)
    (h_isC1HolderOnCircle_of_atom_lt_half :
      ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F],
        (∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F) →
        F {minWeight F} < 1 / 2 → ∀ (P : Measure (Config 1)) [IsProbabilityMeasure P],
          IsIIDWeights P F → ∀ μ : PtNorm 1, IsTimeConstant P μ →
            ∀ ε : ℝ, 0 < ε → ε < 1 / 2 → IsC1HolderOnCircle μ (1 / 2 - ε))
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hatom : F {minWeight F} < 1 / 2)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ)
    (κ : ℝ) (hκ : 0 < κ) :
    ∃ lam₀ : ℝ, 0 < lam₀ ∧ lam₀ ≤ κ ∧ ∀ c₀ : ℝ, 0 < c₀ →
      ∀ (t w p lam : ℕ → ℝ) (i j a : ℕ → ℤ),
      Tendsto (fun n => w n / n) atTop (𝓝 0) →
      (∀ᶠ n in atTop, |t n| ≤ 3 / 2 ∧ (n : ℝ) ^ c₀ ≤ w n ∧
        |p n| ≤ μ.1 (pt2 0 1) - 4 * κ ∧
        (Real.log n) ^ (-4 : ℝ) ≤ lam n ∧ lam n ≤ lam₀ ∧
        |(i n : ℝ)| ≤ w n / 8 ∧ |(j n : ℝ)| ≤ w n / 8 ∧
        i n < j n ∧ |(a n : ℝ) - n * t n| ≤ w n / 8 ∧
        (∀ u : ℝ, |u| ≤ w n / (2 * n) →
          |deriv (slopeCost μ) (t n + u) - p n| ≤ (Real.log n) ^ (-50 : ℝ))) →
      Tendsto (fun n => P {ω | ¬ ∃ y : ℤ,
        let f := fun y : ℤ => -(n * slopeCost μ (t n)) - p n * ((y : ℝ) - n * t n) +
          lam n * |(y : ℝ) - a n|
        ((stripTime 0 n ω (vtx 0 (i n)) (vtx n y) : EReal) + ↑(p n * i n + f y) =
          powPinCost μ n (t n) (p n) (lam n) (i n) (a n) ω) ∧
        ((stripTime 0 n ω (vtx 0 (j n)) (vtx n y) : EReal) + ↑(p n * j n + f y) ≤
          powPinCost μ n (t n) (p n) (lam n) (j n) (a n) ω + 1)}) atTop (𝓝 0) := by
  have hC1 : IsC1HolderOnCircle μ (1 / 4) := by
    simpa only [show (1 / 2 : ℝ) - 1 / 4 = 1 / 4 by norm_num] using
      h_isC1HolderOnCircle_of_atom_lt_half F hexp hatom P hP μ hμ (1 / 4) (by norm_num) (by
      norm_num)
  obtain ⟨C, hC, hmoment⟩ := h_integral_sq_sub_corLinearEntry_le F hexp hatom P hP μ hμ κ hκ
  obtain ⟨D, hD, hstart⟩ := pow_endpoint_measure_wrong_start F hexp hatom P hP μ hμ hC1 hκ
  obtain ⟨B, hB, hmean⟩ := pow_endpoint_mean_increment F hexp hatom P hP μ hμ hC1
  obtain ⟨b, hb, hF⟩ := hexp
  have hF₁ := integrable_coe_of_exp hb hF
  let lam₀ := min κ (1 / 2)
  refine ⟨lam₀, lt_min hκ (by norm_num), min_le_left _ _, ?_⟩
  intro c₀ hc₀ t w p lam i j a hw hprem
  let E (n : ℕ) := B * (n : ℝ) ^ (-1 / 16 : ℝ) + (Real.log n) ^ (-50 : ℝ)
  let A (n : ℕ) := (2 * D) * (n : ℝ)⁻¹ ^ (2 : ℕ) +
    (640000 / 3 * C) * (Real.log n) ^ (-8 / 3 : ℝ) + 4 * (powEndpointRadius n : ℝ) * E n
  have hn := tendsto_natCast_atTop_atTop (R := ℝ)
  have hl := Real.tendsto_log_atTop.comp hn
  have hA : Tendsto A atTop (𝓝 0) := by
    have hInv : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) := hn.inv_tendsto_atTop
    have h₁ := (hInv.pow 2).const_mul (2 * D)
    have h₂ := ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 8 / 3)).comp hl).const_mul
      (640000 / 3 * C)
    simpa only [A, E, Function.comp_apply, neg_div, zero_pow (by decide : (2 : ℕ) ≠ 0),
      mul_zero, add_zero] using (h₁.add h₂).add (pow_endpoint_radius_times_error_tendsto B hB.le)
  have hA' : Tendsto (fun n => ENNReal.ofReal (A n)) atTop (𝓝 0) := by
    change Tendsto (ENNReal.ofReal ∘ A) atTop (𝓝 0)
    simpa only [ENNReal.ofReal_zero] using (ENNReal.continuous_ofReal.tendsto 0).comp hA
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hA'
    (Eventually.of_forall fun _ => bot_le)
  have hwsmall := hw.eventually (eventually_le_nhds (show (0 : ℝ) < 1 / 5 by norm_num))
  filter_upwards [hprem, hwsmall, eventually_ge_atTop (2 : ℕ), hl.eventually_ge_atTop 1,
    pow_endpoint_eventually_radius c₀ hc₀ 8 (by norm_num), pow_endpoint_eventually_derivative_gap,
    hstart, hmean] with n hprem hnsmall hn₂ hnlog hr hgap hstart hmean
  obtain ⟨ht, hwn, hp, hlam, hlam₁, hi, hj, hij, ha, hder⟩ := hprem
  have hn₀ : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hlam₀' : 0 < lam n := (Real.rpow_pos_of_pos (zero_lt_one.trans_le hnlog) _).trans_le hlam
  have hwsmall' : w n ≤ n / 5 := by
    have h := (div_le_iff₀ hn₀).mp hnsmall
    linarith only [h]
  let m := powEndpointDepth n
  let L : ℕ := powEndpointRadius n
  let l := a n - (L : ℤ)
  let u := a n + (L : ℤ)
  have hL : (L : ℝ) ≤ w n / 8 := by
    change 8 * (L : ℝ) ≤ _ at hr
    linarith only [hr, hwn]
  have hshift (k y : ℤ) (hk : k = i n ∨ k = j n) (hy : l ≤ y ∧ y ≤ u) :
      |((y : ℝ) - k) / n - t n| ≤ w n / (2 * n) ∧ |(y : ℝ) - k| ≤ (8 / 5 : ℝ) * n := by
    have hk' : |(k : ℝ)| ≤ w n / 8 := by rcases hk with rfl | rfl <;> assumption
    have hyl : (a n : ℝ) - L ≤ y := by exact_mod_cast hy.1
    have hyu : (y : ℝ) ≤ a n + L := by exact_mod_cast hy.2
    have hya : |(y : ℝ) - a n| ≤ L := abs_le.mpr ⟨by linarith only [hyl], by linarith only [hyu]⟩
    have hya' := abs_sub_le (y : ℝ) (a n : ℝ) (n * t n)
    have hxy := abs_sub ((y : ℝ) - n * t n) (k : ℝ)
    rw [show (y : ℝ) - n * t n - k = (y : ℝ) - k - n * t n by ring] at hxy
    have hz : |(y : ℝ) - k - n * t n| ≤ 3 * w n / 8 :=
      le_trans hxy (by linarith only [hya', hya, ha, hk', hL])
    constructor
    · rw [div_sub', abs_div, abs_of_pos hn₀,
        show w n / (2 * n) = (w n / 2) / n by rw [div_div],
        div_le_div_iff_of_pos_right hn₀]
      · linarith only [hz, abs_nonneg ((y : ℝ) - k - n * t n)]
      · exact hn₀.ne'
    · have htri := abs_sub ((y : ℝ) - k - n * t n) (-(n * t n))
      rw [sub_neg_eq_add, sub_add_cancel, abs_neg, abs_mul, abs_of_pos hn₀] at htri
      linarith only [htri, hz, hwsmall', mul_le_mul_of_nonneg_left ht hn₀.le]
  have hu₀ : l ≤ a n ∧ a n ≤ u := by dsimp [l, u]; omega
  have hder' (k y : ℤ) (hk : k = i n ∨ k = j n) (hy : l ≤ y ∧ y ≤ u) :
      |deriv (slopeCost μ) (((y : ℝ) - k) / n) - p n| ≤ (Real.log n) ^ (-50 : ℝ) := by
    have h := hder _ (hshift k y hk hy).1
    rwa [add_sub_cancel] at h
  have hstart' (k : ℤ) (hk : k = i n ∨ k = j n) (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) :=
    hstart (a n) k (p n) (lam n) σ hp hlam hlam₁ hσ
      (by
        rw [abs_div, abs_of_pos hn₀]
        exact (div_le_iff₀ hn₀).mpr ((hshift k (a n) hk hu₀).2.trans (by linarith only [hn₀])))
      ((hder' k (a n) hk hu₀).trans (hgap.trans (div_le_div_of_nonneg_right hlam (by norm_num))))
  have hminus := hstart' (j n) (Or.inr rfl) 1 (Or.inl rfl)
  have hplus := hstart' (i n) (Or.inl rfl) (-1) (Or.inr rfl)
  simp only [one_mul, sub_pos, Int.cast_lt] at hminus
  simp only [neg_mul, one_mul, neg_pos, sub_lt_zero, Int.cast_lt, neg_div, sub_neg_eq_add] at hplus
  let Q : Set ℝ := {p n - lam n / 2, p n + lam n / 2}
  have hvertical : corVertical μ 0 = μ.1 (pt2 0 1) := by
    rw [corVertical, corVtx, zero_mul, sub_zero]
    congr 1
    have hz : point (vtx 0 0) = 0 := by
      change point (0 : Vertex 1) = 0
      exact point_zero
    simpa only [zero_add, hz, sub_zero, Int.cast_zero, Int.cast_one] using pow_point_vtx_sub 0 1 0
  have hq (q : ℝ) (h : q ∈ Q) : |q| ≤ corVertical μ 0 - κ := by
    have hqabs : |q| ≤ |p n| + lam n / 2 := by
      rcases h with h | h
      · change q = p n - lam n / 2 at h
        rw [h]
        exact (abs_sub _ _).trans_eq (by rw [abs_of_pos (half_pos hlam₀')])
      · change q = p n + lam n / 2 at h
        rw [h]
        exact (abs_add_le _ _).trans_eq (by rw [abs_of_pos (half_pos hlam₀')])
    rw [hvertical]
    linarith only [hqabs, hp, hlam₁.trans (min_le_left _ _), hκ]
  have hlin (q : ℝ) (hq₀ : q ∈ Q) (x y : ℤ) := hmoment 0 n (by norm_num)
    (by exact_mod_cast hn₂) q (hq q hq₀) x y
  have hbound := pow_endpoint_measure_not_confined P hn₂ (a := a n) hij (p n) hlam₀' hC.le m
    (by
      have hfin (q : ℝ) (hq₀ : q ∈ Q) : ∀ᵐ ω ∂P, ∀ y : ℤ, ∃ r : ℝ, powLinearCost n q y ω = (r :
      EReal) :=
        ae_all_iff.mpr fun y => (hlin q hq₀ y y).1.mono fun ω ⟨r, _, hr, _⟩ =>
          ⟨r, by rw [pow_endpoint_linear_eq_corLinearEntry, hr]⟩
      filter_upwards [hfin (p n - lam n / 2) (mem_insert _ _),
        hfin (p n + lam n / 2) (mem_insert_of_mem _ (mem_singleton _))] with ω h₁ h₂ q h
      rcases h with h | h
      · change q = p n - lam n / 2 at h
        exact h ▸ h₁
      · change q = p n + lam n / 2 at h
        exact h ▸ h₂)
    (fun q h x y => by simpa only [pow_endpoint_linear_eq_corLinearEntry] using (hlin q h x y).2.1)
    (fun q h x y => by simpa only [pow_endpoint_linear_eq_corLinearEntry] using (hlin q h x y).2.2)
  have hu : l + ((2 * L : ℕ) : ℤ) = u := by dsimp [l, u]; omega
  have hos := pow_endpoint_measure_oscillation F hF₁ P hP hn₂ hij l (2 * L) (b := p n) (E := E n)
    (fun k hk y hyl hyu => by
      rw [hu] at hyu
      have hh := hmean (y - k) (by rw [Int.cast_sub]; exact (hshift k y hk ⟨hyl, hyu.le⟩).2)
      have hd := hder' k y hk ⟨hyl, hyu.le⟩
      rw [Int.cast_sub] at hh
      have htri := abs_sub_le
        ((∫ ω, powEndpointTime n ω 0 (y - k + 1) ∂P) - (∫ ω, powEndpointTime n ω 0 (y - k) ∂P))
        (deriv (slopeCost μ) (((y : ℝ) - k) / n)) (p n)
      exact htri.trans (add_le_add hh hd))
  dsimp only at hos
  rw [hu] at hos
  let GMinus := {ω | ∃ s : ℤ, j n < s ∧ powLinearCost n (p n - lam n / 2) (a n) ω =
    ((powEndpointTime n ω s (a n) + (p n - lam n / 2) * ((s : ℝ) - a n) : ℝ) : EReal)}
  let GPlus := {ω | ∃ s : ℤ, s < i n ∧ powLinearCost n (p n + lam n / 2) (a n) ω =
    ((powEndpointTime n ω s (a n) + (p n + lam n / 2) * ((s : ℝ) - a n) : ℝ) : EReal)}
  let G := GMinus ∩ GPlus
  have hG : P Gᶜ ≤ ENNReal.ofReal ((2 * D) * (n : ℝ)⁻¹ ^ (2 : ℕ)) := by
    change P (GMinus ∩ GPlus)ᶜ ≤ _
    rw [compl_inter]
    refine (measure_union_le _ _).trans ((add_le_add hminus hplus).trans_eq ?_)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    ring
  let N := {ω | ∃ k : ℤ, (k = i n ∨ k = j n) ∧ ∃ y : ℤ, (y < l ∨ u < y) ∧
    powEndpointTime n ω k y - powEndpointTime n ω k (a n) -
      p n * ((y : ℝ) - a n) + lam n * |(y : ℝ) - a n| < 0}
  let O := {ω | 1 < powEndpointTime n ω (i n) u - powEndpointTime n ω (j n) u -
    (powEndpointTime n ω (i n) l - powEndpointTime n ω (j n) l)}
  have hN : P N ≤ P Gᶜ +
      ENNReal.ofReal ((640000 / 3 * C) * (Real.log n) ^ (-8 / 3 : ℝ)) := by
    refine hbound.trans (add_le_add_right (ENNReal.ofReal_le_ofReal ?_) _)
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (pow_endpoint_div_lam_sq_le hnlog hlam) (by positivity)
  have hO : P O ≤ ENNReal.ofReal (4 * (L : ℝ) * E n) := by
    refine hos.trans_eq ?_
    congr 1
    push_cast
    ring
  refine (measure_mono (t := N ∪ O) ?_).trans ((measure_union_le _ _).trans ?_)
  · intro ω hw
    by_contra hb
    exact hw (pow_endpoint_exists_of_confined hn₂ ω μ (t n) (p n) (lam n) hij hu₀
      (fun k hk y hy => le_of_not_gt fun h => hb (Or.inl ⟨k, hk, y, hy, h⟩))
      (le_of_not_gt fun h => hb (Or.inr h)))
  · refine (add_le_add (hN.trans (add_le_add_left hG _)) hO).trans_eq ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity)
    (by positivity)]

end FPPLattice
