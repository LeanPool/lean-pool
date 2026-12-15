/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Brownian.Loc.Defs
public import LeanPool.FPPFluctuations.Curvature.Found.Useful.Defs
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.TimeConstant.IsTimeConstant
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
import LeanPool.FPPFluctuations.Curvature.Brownian.Loc.Finw08
import LeanPool.FPPFluctuations.Curvature.Brownian.Match.JoinedMean
import LeanPool.FPPFluctuations.Curvature.Brownian.Match.Mean
import LeanPool.FPPFluctuations.Curvature.Brownian.Match.Normalize
import LeanPool.FPPFluctuations.Curvature.Brownian.Match.ProfileWindow
import LeanPool.FPPFluctuations.Curvature.Brownian.Match.Telescope
import LeanPool.FPPFluctuations.Curvature.Brownian.Match.WindowLimit
import LeanPool.FPPFluctuations.Curvature.Brownian.Tilts.Finw08
import LeanPool.FPPFluctuations.Curvature.Lower.Angle.Finw08
import LeanPool.FPPFluctuations.Curvature.Natural.Swap.Finw08
import LeanPool.FPPFluctuations.Lattice.Strip.Fields
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Order.Lattice

/-! The truncated profile value at each deterministic remaining length (pl:3212–3216). -/

public section

open MeasureTheory ProbabilityTheory Filter Set CurvatureVariance FPPLattice
open scoped NNReal ENNReal Topology

namespace FPPCurvature

private theorem match_exp_le_neg_eighth {c θ : ℝ} (hc : 0 < c) (hθ : 0 < θ) :
    ∃ n₀ : ℝ, ∀ n : ℝ, max 1 n₀ ≤ n → Real.exp (-(c * n ^ θ)) ≤ n ^ (-(1 / 8 : ℝ)) := by
  have ht := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((1 / 8) / θ) c hc).comp
    (tendsto_rpow_atTop hθ)
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.mp (ht.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1)))
  refine ⟨n₀, fun n hn => ?_⟩
  have hn₀' := zero_lt_one.trans_le ((le_max_left 1 n₀).trans hn)
  have he := (hn₀ n ((le_max_right 1 _).trans hn)).le
  change (n ^ θ) ^ ((1 / 8) / θ) * Real.exp (-c * n ^ θ) ≤ 1 at he
  rw [← Real.rpow_mul hn₀'.le, show θ * ((1 / 8) / θ) = 1 / 8 by field_simp [hθ.ne'],
    neg_mul, mul_comm] at he
  rw [Real.rpow_neg hn₀'.le, ← one_div]
  exact (le_div_iff₀ (Real.rpow_pos_of_pos hn₀' _)).mpr he

private theorem match_join_error_div {n Q c C : ℝ} (hn : 1 ≤ n) (hc : 0 < c) (hC : 0 ≤ C)
    (hQ : c * n ^ (1 / 4 : ℝ) ≤ Q) :
    C * n ^ (1 / 16 : ℝ) / Q ≤ (C / c) * n ^ (-(1 / 8 : ℝ)) := by
  have hn' := zero_lt_one.trans_le hn
  have hD : 0 < c * n ^ (1 / 4 : ℝ) := mul_pos hc (Real.rpow_pos_of_pos hn' _)
  calc
    _ ≤ C * n ^ (1 / 16 : ℝ) / (c * n ^ (1 / 4 : ℝ)) :=
      div_le_div_of_nonneg_left (by positivity) hD hQ
    _ = (C / c) * n ^ (-(3 / 16 : ℝ)) := by
      rw [mul_div_mul_comm, ← Real.rpow_sub hn', show (1 / 16 : ℝ) - 1 / 4 = -(3 / 16) by norm_num]
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn (by norm_num)) (by
      positivity)

private theorem match_profileField_measurable (μ : PtNorm 1) (k m : ℕ) (t x : ℝ) (i : ℤ) :
    Measurable fun z => matchProfileField μ k m t x z i := by
  let n : ℕ := k ^ 20
  have hc : Measurable fun ω => costField μ n t ω i :=
    (((measurable_stripTime 0 n (vtx 0 0) (vtx n (round ((n : ℝ) * t) +
      i))).ennreal_toReal.sub_const
      (n * dualSlopeCost μ (deriv (slopeCost μ) t))).sub_const
        (deriv (slopeCost μ) t * ((round ((n : ℝ) * t) + i : ℤ) : ℝ))).div_const (scaleR μ n t)
  exact ((hc.comp measurable_fst).sub_const _).add
    ((match_measurable_profileProcess μ k m t x i).comp measurable_snd)

/-- The normalized error at a single remaining length, after truncation to (|Y| le n). -/
theorem match_single_profile_window_of_useful (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ) (ζ : ℝ) (hζ : 0 < ζ)
    (hζ' : ζ < 1 / 100) :
    ∃ C : ℝ, 0 < C ∧ ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 1 → ∀ x : ℝ, |x| ≤ 1 →
      ∀ m : ℕ, respLayers ζ k ≤ m → m < 2 * respLayers ζ k →
      let n := k ^ 20
      let N := m * k ^ 19
      let q := respTilt μ k t x
      let Q := scaleR μ ((k : ℝ)^20) t
      let e := fun s : ℕ => ∫ ω, (corLinearExit 0 s q 0 ω).toReal ∂P
      let d := ((k : ℝ)^20) * dualSlopeCost μ (deriv (slopeCost μ) t) -
        x * (round (((k : ℝ)^20) * t) : ℤ) / Q
      |jValue P P (costField μ n t) (profileProcess μ k m t x) (scaleW μ ((k : ℝ)^20) t) n x -
        (d - (e (n + N) - e N)) / Q| ≤ C * (n : ℝ) ^ (-(1 / 8 : ℝ)) := by
  obtain ⟨Cj, hCj, kj, hjoin⟩ := joinedStrip_mean_of_useful F hU P hP μ hμ ζ hζ hζ'
  obtain ⟨Cb, cb, θb, hCb, hcb, hθb, hprof⟩ := match_profileProcess_window_tail_of_useful F hU P hP
    μ hμ
  obtain ⟨Cl, cl, θl, hCl, hcl, hθl, kl, hloc⟩ :=
    costField_localize_of_useful F hU P hP μ hμ Cb cb θb hCb hcb hθb 1 le_rfl
  obtain ⟨_, _, _, _, kq, htilt⟩ := respTilt_slope_scales_of_useful F hU P hP μ hμ
  obtain ⟨κ, hκ, htiltGap⟩ := exists_abs_deriv_slopeCost_le_of_useful F hU P hP μ hμ (5 / 4)
  obtain ⟨cq, hcq, hgrowth⟩ := scaleR_growth F hU P hP μ hμ 1 le_rfl
  obtain ⟨_, _, hmean⟩ := linearExit_mean_of_useful F hU P hP μ hμ
  obtain ⟨n₀, hdecay⟩ := match_exp_le_neg_eighth hcl hθl
  let k₀ := max kj (max kl (max kq (max 2 ⌈n₀⌉₊)))
  refine ⟨Cl + Cj / cq, by positivity, k₀, fun k hk t ht x hx m hm hm' => ?_⟩
  have hk' : kj ≤ k ∧ kl ≤ k ∧ kq ≤ k ∧ 2 ≤ k ∧ ⌈n₀⌉₊ ≤ k := by
    simpa only [k₀, max_le_iff] using hk
  obtain ⟨tq, hq, _, _, htq, _, _⟩ := htilt k hk'.2.2.1 t ht x hx
  let n := k ^ 20
  let N := m * k ^ 19
  let q := respTilt μ k t x
  let Q := scaleR μ ((k : ℝ)^20) t
  let W := scaleW μ ((k : ℝ)^20) t
  let d := ((k : ℝ)^20) * dualSlopeCost μ (deriv (slopeCost μ) t) -
    x * (round (((k : ℝ)^20) * t) : ℤ) / Q
  let V (z : Config 1 × Config 1) := ⨅ y : ℤ, matchJoinedAt n N q z y
  let e (s : ℕ) := ∫ ω, (corLinearExit 0 s q 0 ω).toReal ∂P
  let f := matchProfileField μ k m t x
  let U (z : Config 1 × Config 1) := ⨅ i : ℤ, f z i
  let Uwin (z : Config 1 × Config 1) := ⨅ i : {i : ℤ // |(i : ℝ)| ≤ (n : ℝ) * W}, f z i
  have hkn : k ≤ n := le_self_pow (show 1 ≤ k by omega) (by norm_num : (20 : ℕ) ≠ 0)
  have hn : 2 ≤ n := hk'.2.2.2.1.trans hkn
  have hnR : 1 ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hkM := (match_respLayers_lower hζ (show 1 ≤ k by omega)).2
  have hnN : n ≤ N := by
    change k ^ 20 ≤ m * k ^ 19
    rw [show k ^ 20 = k * k ^ 19 by rw [mul_comm]; rfl]
    exact Nat.mul_le_mul_right _ (hkM.trans hm)
  have hN := hn.trans hnN
  have hQlow : cq * (n : ℝ) ^ (1 / 4 : ℝ) ≤ Q := by
    simpa only [n, Q, Nat.cast_pow] using (hgrowth t ht 1 n le_rfl hnR).2.2
  have hQ : 0 < Q := (mul_pos hcq (Real.rpow_pos_of_pos (zero_lt_one.trans_le hnR) _)).trans_le
    hQlow
  have hW : 0 < W := show 0 < Q^2 from pow_pos hQ _
  have hn₀ : max 1 n₀ ≤ (n : ℝ) := by
    apply max_le hnR
    exact (Nat.le_ceil _).trans (by exact_mod_cast hk'.2.2.2.2.trans hkn)
  obtain ⟨hV, hVlo, hVhi⟩ := hjoin k hk'.1 t ht x hx m hm hm'
  have hE := (hmean tq htq N hN).1
  rw [hq] at hE
  obtain ⟨hB, hUi, hUmean⟩ :=
    match_profile_mean_untruncated_of_useful F hU P hP μ hμ k m t x tq κ hκ hq (htiltGap tq htq)
      hn hN hQ hV hE
  have hUf := match_profileField_measurable μ k m t x
  have hlocal := (hloc k hk'.2.1 t ht P (profileProcess μ k m t x)
    (match_measurable_profileProcess μ k m t x) (fun ω => by simp only [profileProcess, sub_self,
      zero_div])
    (hprof k m (by omega) hN t x tq htq hq) x (hx.trans (by norm_num))).2.2 n hnR
  have hUwinM : Measurable Uwin :=
    Measurable.iInf fun (i : {i : ℤ // |(i : ℝ)| ≤ (n : ℝ) * W}) => hUf i.val
  have hUwin : Integrable Uwin (P.prod P) := by
    refine (integrable_norm_iff hUwinM.aestronglyMeasurable).mp ?_
    simpa only [Uwin, f, matchProfileField, Real.rpow_one, Real.norm_eq_abs] using hlocal.1
  have htrunc := match_integral_window_difference (P.prod P) f hUf hB
    (W := W) (R := n) (A := Cl * Real.exp (-(cl * (n : ℝ)^θl)))
    hW (Nat.cast_nonneg n) hUi hUwin
    (fun r hr => by simpa only [f, matchProfileField, Real.rpow_one] using (hlocal.2.2 r hr).1)
  have htErr : |-(∫ z, Uwin z ∂(P.prod P)) + ∫ z, U z ∂(P.prod P)| ≤ Cl * (n : ℝ)^(-(1 / 8 : ℝ)) :=
    by
    rw [neg_add_eq_sub]
    exact htrunc.trans (mul_le_mul_of_nonneg_left (hdecay n hn₀) hCl.le)
  change e (n + N) ≤ ∫ z, V z ∂(P.prod P) at hVlo
  have hVErr : |e (n + N) - ∫ z, V z ∂(P.prod P)| / Q ≤ (Cj / cq) * (n : ℝ)^(-(1 / 8 : ℝ)) := by
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hVlo)]
    have hh : (∫ z, V z ∂(P.prod P)) - e (n + N) ≤ Cj * (n : ℝ) ^ (1 / 16 : ℝ) := by
      apply sub_le_iff_le_add.mpr
      change (∫ z, V z ∂(P.prod P)) ≤ e (n + N) + Cj * ((k : ℝ)^20) ^ (1 / 16 : ℝ) at hVhi
      rw [Nat.cast_pow, add_comm]
      exact hVhi
    exact (div_le_div_of_nonneg_right hh hQ.le).trans (match_join_error_div hnR hcq hCj.le hQlow)
  change |-(∫ z, Uwin z ∂(P.prod P)) - (d - (e (n + N) - e N)) / Q| ≤ _
  have heq : -(∫ z, Uwin z ∂(P.prod P)) - (d - (e (n + N) - e N)) / Q =
      (-(∫ z, Uwin z ∂(P.prod P)) + ∫ z, U z ∂(P.prod P)) +
        (e (n + N) - ∫ z, V z ∂(P.prod P)) / Q := by
    change (∫ z, U z ∂(P.prod P)) = ((∫ z, V z ∂(P.prod P)) - e N - d) / Q at hUmean
    rw [hUmean]
    field_simp [hQ.ne']
    ring
  rw [heq]
  refine (abs_add_le ..).trans ?_
  rw [abs_div, abs_of_pos hQ]
  exact (add_le_add htErr hVErr).trans_eq (by ring)

end FPPCurvature
