/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import LeanPool.FPPFluctuations.Curvature.Brownian.Defs.Response
public import LeanPool.FPPFluctuations.Curvature.Found.Useful.Defs
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.TimeConstant.IsTimeConstant
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
import LeanPool.FPPFluctuations.Curvature.Brownian.Match.JoinTail
import LeanPool.FPPFluctuations.Curvature.Brownian.Match.Moments
import LeanPool.FPPFluctuations.Curvature.Brownian.Match.Mean
import LeanPool.FPPFluctuations.Curvature.Brownian.Join.Scales
import LeanPool.FPPFluctuations.Curvature.Brownian.Tilts.Finw08
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Expectation comparison for the strip with one joining column (pl:3187–3200). -/

public section

open MeasureTheory ProbabilityTheory Filter Set CurvatureVariance FPPLattice
open scoped NNReal ENNReal Topology

namespace FPPCurvature

private theorem match_integral_le_of_sq_tail {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {g : Ω → ℝ} (hg : Measurable g)
    (hg₀ : ∀ᵐ ω ∂P, 0 ≤ g ω) (hi : Integrable (fun ω => g ω ^ 2) P)
    {A D K b : ℝ} (hA : 0 ≤ A) (hD : 0 < D) (hb : 0 ≤ b) (hK : ∫ ω, g ω ^ 2 ∂P ≤ K)
    (ht : P {ω | A < g ω} ≤ ENNReal.ofReal b) :
    Integrable g P ∧ ∫ ω, g ω ∂P ≤ A + K / D + D * b := by
  let E := {ω | A < g ω}
  have hE : MeasurableSet E := measurableSet_lt measurable_const hg
  have he : P.real E ≤ b := (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top P E) hb).mp ht
  have hgi : Integrable g P := ((integrable_const (1 : ℝ)).add hi).mono'
    hg.aestronglyMeasurable (hg₀.mono fun ω hw => by
      rw [Real.norm_of_nonneg hw]
      change g ω ≤ 1 + g ω ^ 2
      nlinarith only [sq_nonneg (g ω - 1 / 2)])
  let G (ω : Ω) := A + g ω ^ 2 / D + E.indicator (fun _ => D) ω
  have hGi : Integrable G P :=
    ((integrable_const _).add (hi.div_const _)).add ((integrable_const _).indicator hE)
  have hdom (ω : Ω) : g ω ≤ G ω := by
    by_cases hw : ω ∈ E
    · dsimp only [G]
      rw [indicator_of_mem hw]
      have h := (le_div_iff₀ hD).mpr (show (g ω - D) * D ≤ g ω ^ 2 by
        nlinarith only [sq_nonneg (g ω - D / 2), sq_nonneg D])
      linarith only [h, hA]
    · have hw' : g ω ≤ A := le_of_not_gt hw
      dsimp only [G]
      rw [indicator_of_notMem hw, add_zero]
      exact hw'.trans (le_add_of_nonneg_right (div_nonneg (sq_nonneg _) hD.le))
  refine ⟨hgi, (integral_mono hgi hGi hdom).trans ?_⟩
  rw [show (∫ ω, G ω ∂P) = _ from integral_add
    ((integrable_const A).add (hi.div_const D)) ((integrable_const D).indicator hE),
    integral_add (integrable_const A) (hi.div_const D), integral_const, probReal_univ, one_smul,
    integral_div, integral_indicator_const D hE, smul_eq_mul, mul_comm (P.real E)]
  exact add_le_add (add_le_add_right (div_le_div_of_nonneg_right hK hD.le) _)
    (mul_le_mul_of_nonneg_left he hD.le)

/-- j:join and j:single (pl:3187–3201), for an independent second strip. -/
theorem joinedStrip_mean_of_useful (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ) (ζ : ℝ) (hζ : 0 < ζ)
    (hζ' : ζ < 1 / 100) :
    ∃ C : ℝ, 0 < C ∧ ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 1 → ∀ x : ℝ, |x| ≤ 1 →
      ∀ m : ℕ, respLayers ζ k ≤ m → m < 2 * respLayers ζ k →
      let q := respTilt μ k t x
      let N : ℕ := m * k ^ 19
      let V := fun z : Config 1 × Config 1 => ⨅ y : ℤ,
        ((stripTime 0 (k ^ 20 : ℕ) z.1 (vtx 0 0) (vtx (k ^ 20 : ℕ) y)).toReal - q * y +
          (corLinearExit 0 N q y z.2).toReal)
      Integrable V (P.prod P) ∧
      (∫ ω, (corLinearExit 0 ((k ^ 20 + N : ℕ) : ℤ) q 0 ω).toReal ∂P) ≤ ∫ z, V z ∂(P.prod P) ∧
      ∫ z, V z ∂(P.prod P) ≤
        (∫ ω, (corLinearExit 0 ((k ^ 20 + N : ℕ) : ℤ) q 0 ω).toReal ∂P) +
          C * ((k : ℝ) ^ 20) ^ (1 / 16 : ℝ) := by
  obtain ⟨_, _, _, _, k₁, htq⟩ := respTilt_slope_scales_of_useful F hU P hP μ hμ
  obtain ⟨c, C, θ, hc, hC, hθ, n₀, htail⟩ := match_joined_gap_tail_of_useful F hU P hP μ hμ
  obtain ⟨K, hK, hmoment⟩ := match_joined_gap_sq_of_useful F hU P hP μ hμ
  obtain ⟨_, _, hExit⟩ := linearExit_mean_of_useful F hU P hP μ hμ
  have hlim := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (9 / θ) c hc).comp
    (tendsto_rpow_atTop hθ)).const_mul (25 * C)
  rw [mul_zero] at hlim
  obtain ⟨S₀, hS₀⟩ := eventually_atTop.mp (hlim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) <
    1)))
  refine ⟨3 + 25 * K, by positivity, max k₁ (max 2 (max n₀ ⌈S₀⌉₊)), ?_⟩
  intro k hk t ht x hx m hm hm'
  have hk₁ : k₁ ≤ k := (le_max_left _ _).trans hk
  have hk₂ : 2 ≤ k := (le_max_left _ _).trans ((le_max_right _ _).trans hk)
  obtain ⟨tq, hq, _, _, htq', _, _⟩ := htq k hk₁ t ht x hx
  let n : ℕ := k ^ 20
  let N := m * k ^ 19
  let q := deriv (slopeCost μ) tq
  let V (z : Config 1 × Config 1) := ⨅ y : ℤ, matchJoinedAt n N q z y
  let J (ω : Config 1) : ℝ := V (matchStripPair n ω)
  let X (ω : Config 1) : ℝ := (corLinearExit 0 (n + N : ℕ) q 0 ω).toReal
  let g (ω : Config 1) := J ω - X ω
  let a := (n : ℝ) ^ (1 / 16 : ℝ)
  have hkn : k ≤ n := le_self_pow (show 1 ≤ k by omega) (by norm_num : (20 : ℕ) ≠ 0)
  have hn := hk₂.trans hkn
  have hNdata := join_layer_scales hζ hζ' hk₂ hm hm'
  change 1 ≤ m ∧ (k : ℝ)^20 ≤ (m : ℝ) * (k : ℝ)^19 ∧
    (m : ℝ) * (k : ℝ)^19 ≤ 4 * ((k : ℝ)^20) ^ (101 / 100 : ℝ) ∧ _ at hNdata
  have hnN : n ≤ N := by
    have hh : (n : ℝ) ≤ (N : ℝ) := by simpa only [n, N, Nat.cast_pow, Nat.cast_mul] using hNdata.2.1
    exact_mod_cast hh
  have hnR : 1 ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hSN : ((n + N : ℕ) : ℝ) ≤ 5 * (n : ℝ)^2 := by
    have hN' : (N : ℝ) ≤ 4 * (n : ℝ) ^ (101 / 100 : ℝ) := by
      simpa only [n, N, Nat.cast_pow, Nat.cast_mul] using hNdata.2.2.1
    have hp := Real.rpow_le_rpow_of_exponent_le hnR (by norm_num : (101 / 100 : ℝ) ≤ 2)
    rw [Real.rpow_two] at hp
    push_cast
    nlinarith only [hN', hp, mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (sub_nonneg.mpr hnR)]
  have hn₀ : n₀ ≤ n := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
    (hk.trans hkn)))
  have hnS : S₀ ≤ n := (Nat.le_ceil _).trans (by
    exact_mod_cast (le_max_right n₀ ⌈S₀⌉₊).trans ((le_max_right _ _).trans ((le_max_right _
      _).trans (hk.trans hkn))))
  have hX : Integrable X P := (hExit tq htq' (n + N) (by omega)).1
  obtain ⟨hg₀, hg, hgi, hgI⟩ := hmoment n N hn (hn.trans hnN) tq htq'
  have hbig : 0 < (n : ℝ)^5 := by positivity
  have htail' : P {ω | 2 * a < g ω} ≤ ENNReal.ofReal (C * ((n + N : ℕ) : ℝ)^2 * Real.exp (-(c * (n
    : ℝ)^θ))) := by
    have he : {ω | 2 * a < g ω} = {ω | X ω + 2 * a < J ω} := by
      ext ω
      change (2 * a < J ω - X ω) ↔ _
      rw [lt_sub_iff_add_lt, add_comm]
      rfl
    rw [he]
    exact htail n N hn₀ hn hnN tq htq'
  have hnₚ : 0 < (n : ℝ) := zero_lt_one.trans_le hnR
  have hg1 : Integrable g P ∧ ∫ ω, g ω ∂P ≤ _ :=
    match_integral_le_of_sq_tail P hg hg₀ hgi (by positivity) hbig (by positivity) hgI htail'
  have hterm₁ : K * ((n + N : ℕ) : ℝ)^2 / (n : ℝ)^5 ≤ 25 * K := by
    rw [div_le_iff₀ hbig]
    have hSsq := pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) (n + N)) hSN 2
    have hp := pow_le_pow_right₀ hnR (show (4 : ℕ) ≤ 5 by norm_num)
    nlinarith only [mul_le_mul_of_nonneg_left hSsq hK.le,
      mul_le_mul_of_nonneg_left hp (show 0 ≤ 25 * K by positivity)]
  have hterm₂ : (n : ℝ)^5 * (C * ((n + N : ℕ) : ℝ)^2 * Real.exp (-(c * (n : ℝ)^θ))) ≤ 1 := by
    have hh := (hS₀ _ hnS).le
    change 25 * C * (((n : ℝ)^θ) ^ (9 / θ) * Real.exp (-c * (n : ℝ)^θ)) ≤ 1 at hh
    rw [← Real.rpow_mul hnₚ.le, show θ * (9 / θ) = 9 by field_simp [hθ.ne'],
      Real.rpow_ofNat (n : ℝ) 9, neg_mul] at hh
    have hSsq := pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) (n + N)) hSN 2
    refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hSsq hC.le) (Real.exp_nonneg _)) hbig.le) ?_
    convert hh using 1
    ring
  have ha : 1 ≤ a := Real.one_le_rpow hnR (by norm_num)
  have hIg : ∫ ω, g ω ∂P ≤ (3 + 25 * K) * a := by
    have h := mul_le_mul_of_nonneg_left ha (show 0 ≤ 1 + 25 * K by positivity)
    linarith only [hg1.2, hterm₁, hterm₂, h]
  have hJ : Integrable J P := (hg1.1.add hX).congr (ae_of_all _ fun ω => sub_add_cancel (J ω) (X ω))
  have he := match_joined_identDistrib F P hP n N q
  have hV : Integrable V (P.prod P) := he.integrable_iff.mp hJ
  have hInt : (∫ z, V z ∂(P.prod P)) = ∫ ω, g ω ∂P + ∫ ω, X ω ∂P := by
    rw [← he.integral_eq, ← integral_add hg1.1 hX]
    exact integral_congr_ae (ae_of_all _ fun ω => (sub_add_cancel (J ω) (X ω)).symm)
  have hlow : 0 ≤ ∫ ω, g ω ∂P := integral_nonneg_of_ae hg₀
  simp only [← hq]
  change Integrable V (P.prod P) ∧
    (∫ ω, X ω ∂P) ≤ ∫ z, V z ∂(P.prod P) ∧
    ∫ z, V z ∂(P.prod P) ≤ (∫ ω, X ω ∂P) + (3 + 25 * K) * ((k : ℝ)^20) ^ (1 / 16 : ℝ)
  rw [hInt, ← Nat.cast_pow]
  exact ⟨hV, by linarith only [hlow], by linarith only [hIg]⟩

end FPPCurvature
