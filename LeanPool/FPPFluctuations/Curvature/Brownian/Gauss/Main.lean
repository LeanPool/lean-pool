/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Brownian.Move.Condition
public import LeanPool.FPPFluctuations.Curvature.Stability.Gauss.Walk.Defs
public import LeanPool.FPPFluctuations.Curvature.Found.Useful.Defs
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.TimeConstant.IsTimeConstant
import LeanPool.FPPFluctuations.Curvature.Brownian.Gauss.Comparison
import LeanPool.FPPFluctuations.Curvature.Brownian.Gauss.Profile
import LeanPool.FPPFluctuations.Curvature.Brownian.Gauss.Scales
import LeanPool.FPPFluctuations.Curvature.Brownian.Tilts.Finw08
import LeanPool.FPPFluctuations.Curvature.Brownian.Layer.Finw08
import LeanPool.FPPFluctuations.Curvature.Lower.Final.Finw08
import LeanPool.FPPFluctuations.Curvature.Marks.Repair.Sizes
import LeanPool.FPPFluctuations.Curvature.Profile.Rough.Crossings

/-! Gaussian approximation for priced minima of the layered and ordinary exit profiles
(pl:3100–3139). -/

public section

namespace FPPCurvature

open MeasureTheory ProbabilityTheory Filter Set CurvatureVariance FPPLattice
open scoped NNReal ENNReal Topology BigOperators

private theorem gauss_layered_mean {P : Measure (Config 1)} {U : Config 1 → ℤ → ℝ}
    (hU : ∀ i, Measurable (U · i))
    (hstat : ∀ a : ℤ, P.map (fun ω (i : ℤ) => U ω (i + a)) =
      P.map (fun ω (i : ℤ) => U ω i)) (a : ℤ) :
    (∫ ω, U ω a ∂P) = ∫ ω, U ω 0 ∂P := by
  let f (z : ℤ → ℝ) := z 0
  have hf : Measurable f := measurable_pi_apply _
  have hm (a : ℤ) : Measurable (fun ω (i : ℤ) => U ω (i + a)) :=
    measurable_pi_iff.mpr fun i => hU (i + a)
  have hm₀ : Measurable (fun ω (i : ℤ) => U ω i) := measurable_pi_iff.mpr hU
  have e₁ := integral_map (μ := P) (hm a).aemeasurable hf.aestronglyMeasurable
  have e₂ := integral_map (μ := P) hm₀.aemeasurable hf.aestronglyMeasurable
  rw [hstat a, e₂] at e₁
  simpa only [f, zero_add] using e₁.symm

private theorem gauss_abs_of_join (a b c d D R : ℝ)
    (h₁ : |a - b| ≤ D) (h₂ : |c - d| ≤ D) (h₃ : |b - d| ≤ R) :
    |a - c| ≤ R + 2 * D := by
  have h₂' : |d - c| ≤ D := by
    rw [abs_sub_comm]
    exact h₂
  have h := (abs_sub_le a b c).trans (add_le_add h₁ ((abs_sub_le b d c).trans
    (add_le_add h₃ h₂')))
  linarith only [h]

private theorem gauss_window_eventually (β B : ℝ) (hβ : β ≤ 1 / 2) (_hB : 0 < B) :
    ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → 1 ≤ k → ∀ Q : ℝ, 0 ≤ Q →
      Q ≤ B * ((k : ℝ) ^ 20) ^ (1 / 2 : ℝ) →
      ((k : ℝ) ^ 20) ^ β * Q ^ 2 ≤ ((k : ℝ) ^ 20) ^ (2 : ℝ) := by
  have hlim : Tendsto (fun k : ℕ => ((k : ℝ) ^ 20) ^ (1 / 2 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
      ((tendsto_pow_atTop (by norm_num : (20 : ℕ) ≠ 0)).comp
        (tendsto_natCast_atTop_atTop (R := ℝ)))
  obtain ⟨k₀, hk₀⟩ := eventually_atTop.mp (hlim.eventually_ge_atTop (B ^ 2))
  refine ⟨k₀, fun k hk hk₁ Q hQ hu => ?_⟩
  let n := (k : ℝ) ^ 20
  have hn : 1 ≤ n := one_le_pow₀ (by exact_mod_cast hk₁)
  have hn₀ := zero_lt_one.trans_le hn
  change n ^ β * Q ^ 2 ≤ n ^ (2 : ℝ)
  calc
    _ ≤ n ^ (1 / 2 : ℝ) * (B * n ^ (1 / 2 : ℝ)) ^ 2 := by gcongr
    _ = B ^ 2 * n ^ (3 / 2 : ℝ) := by
      have hs : (n ^ (1 / 2 : ℝ)) ^ (2 : ℕ) = n := by
        simpa only [← Real.sqrt_eq_rpow] using Real.sq_sqrt hn₀.le
      rw [mul_pow, hs, show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num,
        Real.rpow_add hn₀, Real.rpow_one]
      ring
    _ ≤ n ^ (1 / 2 : ℝ) * n ^ (3 / 2 : ℝ) :=
      mul_le_mul_of_nonneg_right (hk₀ k hk) (by positivity)
    _ = _ := by rw [← Real.rpow_add hn₀]; norm_num

private theorem gauss_integrable_of_join {P : Measure (Config 1)} {U V J : Config 1 → ℝ}
    (hU : Integrable U P) (hV : Measurable V) (hJ : Integrable J P)
    (hUV : ∀ ω, |U ω - V ω| ≤ J ω) : Integrable V P := by
  apply (hU.abs.add hJ).mono' hV.aestronglyMeasurable
  filter_upwards with ω
  rw [Real.norm_eq_abs]
  have h := abs_sub_le (V ω) (U ω) 0
  rw [sub_zero, sub_zero, abs_sub_comm (V ω)] at h
  change |V ω| ≤ |U ω| + J ω
  exact h.trans (by linarith only [hUV ω])

private theorem gauss_join_minimum {P : Measure (Config 1)} [IsFiniteMeasure P] {r : ℕ}
    (y : Fin (r + 1) → ℤ) (u : Fin (r + 1) → ℝ)
    (U V : Config 1 → ℤ → ℝ) (J : Config 1 → ℝ)
    (hUi : ∀ a, Integrable (U · a) P)
    (hVi : ∀ i, Integrable (V · (y i)) P) (hV₀ : Integrable (V · 0) P)
    (hjoin : ∀ ω i, |U ω (y i) - V ω (y i)| ≤ J ω)
    (hzero : ∀ ω, |U ω 0 - V ω 0| ≤ J ω) (hJ : Integrable J P) :
    Integrable (fun ω => ⨅ i, u i + V ω (y i) - V ω 0) P ∧
      |(∫ ω, ⨅ i, u i + V ω (y i) - V ω 0 ∂P) -
        ∫ ω, ⨅ i, u i + U ω (y i) - U ω 0 ∂P| ≤ 2 * ∫ ω, J ω ∂P := by
  have hfi (i : Fin (r + 1)) : Integrable (fun ω => u i + V ω (y i) - V ω 0) P :=
    ((integrable_const _).add (hVi i)).sub hV₀
  have hui (i : Fin (r + 1)) : Integrable (fun ω => u i + U ω (y i) - U ω 0) P :=
    ((integrable_const _).add (hUi (y i))).sub (hUi 0)
  have hcomp (ω : Config 1) (i : Fin (r + 1)) :
      |(u i + V ω (y i) - V ω 0) - (u i + U ω (y i) - U ω 0)| ≤ 2 * J ω := by
    rw [show (u i + V ω (y i) - V ω 0) - (u i + U ω (y i) - U ω 0) =
      (U ω 0 - V ω 0) - (U ω (y i) - V ω (y i)) by ring]
    exact (abs_sub _ _).trans (by linarith only [hjoin ω i, hzero ω])
  have hdiff := gauss_abs_integral_ciInf_sub_le hfi hui (hJ.const_mul (2 : ℝ))
    (ae_of_all _ hcomp)
  rw [integral_const_mul] at hdiff
  exact ⟨gauss_integrable_ciInf hfi, hdiff⟩

private theorem gauss_step_variance {κ : ℝ} (hκ : 0 ≤ κ) (d : ℕ) :
    Real.toNNReal (2 * κ) * (d : ℝ≥0) = Real.toNNReal (2 * κ * d) := by
  apply NNReal.eq
  rw [NNReal.coe_mul, NNReal.coe_natCast, Real.coe_toNNReal _ (by positivity),
    Real.coe_toNNReal _ (by positivity)]

/-- The statement assumed as `h_noisyMin_one_move_of_useful` in
`minima_gauss_compare_of_useful_of_inputs`. -/
private abbrev NoisyMinOneMoveOfUsefulInput : Prop :=
    ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (_hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (_hP : IsIIDWeights P F) (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
    ∃ ζ a₀ C : ℝ, 0 < ζ ∧ ζ < 1 / 100 ∧ 0 < a₀ ∧ a₀ ≤ 1 / 200 ∧ 0 < C ∧ ∃ k₀ : ℕ,
      ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 1 → ∃ κ : ℝ, 0 ≤ κ ∧ κ ≤ C ∧
      ∀ m : ℕ, respLayers ζ k ≤ m → m < 2 * respLayers ζ k → ∀ x : ℝ, |x| ≤ 1 →
      ∀ ε : ℝ, ((k : ℝ) ^ 20) ^ (-(3 * (a₀ / 20))) ≤ ε → ε ≤ 1 →
      ∀ (j : ℕ) [NeZero j], (j : ℝ) ≤ ((k : ℝ) ^ 20) ^ (a₀ / 20) →
      ∀ y : Fin j → ℤ, StrictMono y →
      (∀ l, |(y l : ℝ)| ≤ ((k : ℝ) ^ 20) ^ (a₀ / 20) * scaleW μ ((k : ℝ) ^ 20) t) →
      ∀ (u : Fin j → ℝ) (v : Fin j → ℝ≥0),
      (∀ l, (ε * scaleR μ ((k : ℝ) ^ 20) t) ^ 2 ≤ (v l : ℝ)) →
      ∀ l₀ : Fin j, ∀ hl₀ : (l₀ : ℕ) + 1 < j,
      (((k : ℝ) ^ 20) ^ (-a₀) * scaleW μ ((k : ℝ) ^ 20) t + respShift μ k t ≤
        (y ⟨l₀ + 1, hl₀⟩ : ℝ) - y l₀) →
      let G := fun (ω : Config 1) (y' : ℤ) =>
        (layeredProfile (k ^ 19) m (respTilt μ k t x) ω y').toReal
      |noisyMin P G (fun l => if l ≤ l₀ then y l + respShift μ k t else y l) u
          (fun l => if l = l₀ then v l + Real.toNNReal (2 * κ * respShift μ k t) else v l) -
        noisyMin P G y u v| ≤
      C * ((respShift μ k t : ℝ) / scaleR μ ((k : ℝ) ^ 20) t * ε ^ (-(2 : ℝ)) *
          ((k : ℝ) ^ 20) ^ (-a₀) +
        (respShift μ k t : ℝ) ^ 2 * (ε * scaleR μ ((k : ℝ) ^ 20) t) ^ (-(3 : ℝ)))

/-- The conclusion of `minima_gauss_compare_of_useful_of_inputs`. -/
private abbrev MinimaGaussCompareOfUsefulOfInputsConclusion (P : Measure (Config 1))
    (μ : PtNorm 1) : Prop :=
    ∃ ζ a₀ C : ℝ, 0 < ζ ∧ ζ < 1 / 100 ∧ 0 < a₀ ∧ a₀ ≤ 1 / 200 ∧ 0 < C ∧ ∃ k₀ : ℕ,
      ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 1 → ∃ κ : ℝ, 0 ≤ κ ∧ κ ≤ C ∧
      ∀ m : ℕ, respLayers ζ k ≤ m → m < 2 * respLayers ζ k → ∀ x : ℝ, |x| ≤ 1 →
      ∀ (j : ℕ) [NeZero j], (j : ℝ) ≤ ((k : ℝ) ^ 20) ^ (a₀ / 20) →
      ∀ y : Fin j → ℤ,
      (∀ l, |(y l : ℝ)| ≤ ((k : ℝ) ^ 20) ^ (a₀ / 20) * scaleW μ ((k : ℝ) ^ 20) t) →
      (∀ l l' : Fin j, l < l' →
        ((k : ℝ) ^ 20) ^ (-a₀) * scaleW μ ((k : ℝ) ^ 20) t ≤ (y l' : ℝ) - y l) →
      ∀ u : Fin j → ℝ, ∀ G : Config 1 → ℤ → ℝ,
      (G = fun ω y' => (layeredProfile (k ^ 19) m (respTilt μ k t x) ω y').toReal) ∨
        (G = fun ω y' => (corLinearExit 0 ((m * k ^ 19 : ℕ) : ℤ) (respTilt μ k t x) y' ω).toReal) →
      Integrable (fun ω => ⨅ l : Fin j, (u l + G ω (y l) - G ω 0)) P ∧
      |(∫ ω, ⨅ l : Fin j, (u l + G ω (y l) - G ω 0) ∂P) -
        ∫ ξ, ⨅ l : Fin j, (u l + gridWalk ξ (y l))
          ∂gaussIncrLaw (GridEdge ⌈((k : ℝ) ^ 20) ^ (a₀ / 20) * scaleW μ ((k : ℝ) ^ 20) t⌉₊)
            (Real.toNNReal (2 * κ))| ≤
        C * ((k : ℝ) ^ 20) ^ (-(a₀ / 20)) * scaleR μ ((k : ℝ) ^ 20) t

/-- The proof of `minima_gauss_compare_of_useful_of_inputs`, stated with names for its long
hypotheses and its conclusion. -/
private theorem minima_gauss_compare_of_useful_of_inputs_core
    (h_noisyMin_one_move_of_useful : NoisyMinOneMoveOfUsefulInput) (F : Measure ℝ≥0)
    [IsProbabilityMeasure F] (hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    MinimaGaussCompareOfUsefulOfInputsConclusion P μ := by
  unfold MinimaGaussCompareOfUsefulOfInputsConclusion
  obtain ⟨ζ, a₀, Cmove, hζ, hζ', ha₀, ha₀', hCm, kMove, hMove⟩ :=
    h_noisyMin_one_move_of_useful F hU P hP μ hμ
  obtain ⟨_, Bd, _, hBd, kUnits, hUnits⟩ := resp_units_of_useful F hU P hP μ hμ
  obtain ⟨_, _, _, _, kTilt, hTilt⟩ := respTilt_slope_scales_of_useful F hU P hP μ hμ
  obtain ⟨kMom, hMom⟩ := layeredProfile_attain_moments_of_useful F hU P hP μ hμ
  obtain ⟨BH, hBH, hH⟩ := gauss_exit_span_of_useful F hU P hP μ hμ
  obtain ⟨BJ, hBJ, kJoin, hJ⟩ := gauss_join_bound_of_useful F hU P hP μ hμ ζ hζ hζ'
  obtain ⟨ξ, c, BQ, hξ, _, hc, hBQ, hQ⟩ :=
    scaleR_envelopeB_rough_of_useful F hU P hP μ hμ 1 le_rfl
  let β := a₀ / 20
  have hβ : 0 < β := by dsimp [β]; positivity
  have hβ' : β ≤ 1 / 4000 := by dsimp [β]; linarith only [ha₀']
  obtain ⟨kWin, hWin⟩ := gauss_window_eventually β BQ (by linarith only [hβ']) hBQ
  let M := ∫ z, |z| ∂gaussianReal 0 1
  let L := Real.sqrt (1 + Bd)
  let C := 1 + Cmove + (M * (2 + Real.sqrt (2 * Cmove) * L) +
    Cmove * (2 + 2 * Bd) + BH * L + 4 * BJ * c⁻¹)
  have hM : 0 ≤ M := integral_nonneg fun _ => abs_nonneg _
  have hL : 0 ≤ L := Real.sqrt_nonneg _
  have hadd : 0 ≤ M * (2 + Real.sqrt (2 * Cmove) * L) +
      Cmove * (2 + 2 * Bd) + BH * L + 4 * BJ * c⁻¹ := by positivity
  have hC : 0 < C := by dsimp only [C]; linarith only [hCm, hadd]
  refine ⟨ζ, a₀, C, hζ, hζ', ha₀, ha₀', hC,
    max 2 (max kMove (max kUnits (max kTilt (max kMom (max kJoin kWin))))), ?_⟩
  intro k hk t ht
  have hk₂ : 2 ≤ k := by omega
  have hk₁ : 1 ≤ k := by omega
  obtain ⟨κ, hκ, hκC, hstep⟩ := hMove k (by omega) t ht
  refine ⟨κ, hκ, hκC.trans (by dsimp only [C]; linarith only [hadd]), ?_⟩
  intro m hm hm' x hx j _ hj y hy hs u G hG
  cases j with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ r =>
    let n := (k : ℝ) ^ 20
    let Q := scaleR μ n t
    let A := n ^ β * Q ^ 2
    let S := n ^ (-a₀) * Q ^ 2
    let d : ℤ := respShift μ k t
    let ε := n ^ (-(3 * β))
    let σ := ε * Q
    let vStep := Real.toNNReal (2 * κ)
    let E := Cmove * ((d : ℝ) / Q * ε ^ (-(2 : ℝ)) * n ^ (-a₀) + (d : ℝ) ^ 2 * σ ^ (-(3 : ℝ)))
    let R := S + (d : ℝ)
    let K := n ^ (-β) * Q
    let N := m * k ^ 19
    let q := respTilt μ k t x
    let U (ω : Config 1) (a : ℤ) := (layeredProfile (k ^ 19) m q ω a).toReal
    let V (ω : Config 1) (a : ℤ) := (corLinearExit 0 (N : ℤ) q a ω).toReal
    have hn : 1 ≤ n := one_le_pow₀ (by exact_mod_cast hk₁)
    have hn₀ := zero_lt_one.trans_le hn
    obtain ⟨hQlo, hQenv, hQhi⟩ := hQ n hn t ht
    have hQpos : 0 < Q := (show 0 < c * n ^ (1 / 6 : ℝ) by positivity).trans_le hQlo
    have hQupper : Q ≤ BQ * n ^ (1 / 2 : ℝ) := (hQenv.trans hQhi).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hn (by linarith only [hξ])) hBQ.le)
    have hA : 0 < A := by dsimp [A]; positivity
    have hAwin : A ≤ n ^ (2 : ℝ) := hWin k (by omega) hk₁ Q hQpos.le hQupper
    have hS : 0 < S := by dsimp [S]; positivity
    have hd₀ := (hUnits k (by omega) t ht).1
    have hd : 0 < d := by
      change 0 < ((respShift μ k t : ℕ) : ℤ)
      exact_mod_cast (show 0 < respShift μ k t by omega)
    have hdR : 0 < (d : ℝ) := by exact_mod_cast hd
    have hdB : (d : ℝ) ≤ Bd * n ^ (-(1 / 100 : ℝ)) * Q ^ 2 := by
      simpa only [d, Int.cast_natCast, Q, n, scaleW] using (hUnits k (by omega) t ht).2.1
    have hε : 0 < ε := Real.rpow_pos_of_pos hn₀ _
    have hε' : ε ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hn (by linarith only [hβ])
    have hσ : 0 ≤ σ := mul_nonneg hε.le hQpos.le
    have hE : 0 ≤ E := by dsimp only [E]; positivity
    have hR : 0 < R := add_pos hS hdR
    have hK : 0 ≤ K := by dsimp only [K]; positivity
    have hβa : 20 * β = a₀ := by dsimp [β]; ring
    have hRsmall : R ≤ (1 + Bd) * (n ^ (-(20 * β)) * Q ^ 2) := by
      have h := gauss_short_span_le (β := β) hn hβ' hBd hdB
      rw [hβa] at h ⊢
      exact h
    have hsite (i : Fin (r + 1)) : |(y i : ℝ)| ≤ A := hy i
    have hspacing (i : Fin (r + 1)) (hi : i.val + 1 < r + 1) : S ≤ (gaussSiteGap y i : ℝ) := by
      rw [gaussSiteGap, dite_eq_left hi, Int.cast_sub]
      exact hs i ⟨i.val + 1, hi⟩ (Nat.lt_succ_self _)
    have hm₁ : 1 ≤ m := (repair_one_le_respLayers hk₁ ζ).trans hm
    have hN : 2 ≤ N := by
      exact (show 2 ≤ k ^ 19 from hk₂.trans (le_self_pow₀ hk₁ (by decide : (19 : ℕ) ≠ 0))).trans
        (Nat.le_mul_of_pos_left _ (by omega))
    obtain ⟨tq, htq, _, _, htqB, _, _⟩ := hTilt k (by omega) t ht x hx
    obtain ⟨_, hUm, hUstat, hUp⟩ := hMom k (by omega) t ht x hx m hm₁
    obtain ⟨_, _, hU1⟩ := hUp 1 le_rfl
    have hUi (a : ℤ) : Integrable (U · a) P := by
      have hh := (hU1 a).1
      rw [show (fun ω => |U ω a| ^ (1 : ℝ)) = fun ω => |U ω a| by
        funext ω; rw [Real.rpow_one]] at hh
      apply hh.mono' (hUm a).ereal_toReal.aestronglyMeasurable
      exact ae_of_all _ fun ω => (Real.norm_eq_abs (U ω a)).le
    have hmean := gauss_layered_mean (fun a => (hUm a).ereal_toReal) hUstat
    obtain ⟨J, hJi, hJb, hBJn⟩ := hJ k (by omega) t ht m hm hm' x hx
    have hb (a : ℤ) (ha : |(a : ℝ)| ≤ A) : ∀ ω, |U ω a - V ω a| ≤ J ω := hJb a (ha.trans hAwin)
    have hzero : |((0 : ℤ) : ℝ)| ≤ A := by simpa using hA.le
    have hVi (a : ℤ) (ha : |(a : ℝ)| ≤ A) : Integrable (V · a) P := by
      have hmV : Measurable (V · a) := by
        simp only [V, corLinearExit_eq_regFlat_add μ tq q N (by omega)]
        exact ((regFlat_measurable μ tq q 0 N a).add_const _).ereal_toReal
      exact gauss_integrable_of_join (hUi a) hmV hJi (hb a ha)
    let H := BH * Real.sqrt ((r + 1 : ℝ) * R) + 2 * (BJ * n ^ (1 / 12 : ℝ))
    have hspan (z : Fin (r + 1) → ℤ) (hz : StrictMono z) (hzw : ∀ i, |(z i : ℝ)| ≤ A)
        (hzW : (z (Fin.last r) : ℝ) - z 0 ≤ (r + 1 : ℝ) * R) :
        ∃ D : Config 1 → ℝ, Integrable D P ∧
          (∀ᵐ ω ∂P, ∀ i, |U ω (z i) - U ω (z 0)| ≤ D ω) ∧ ∫ ω, D ω ∂P ≤ H := by
      let w := (r + 1 : ℝ) * R
      have hw : 0 < w := by dsimp only [w]; positivity
      have hwz (i : Fin (r + 1)) : (z i : ℝ) ∈ Icc (z 0 : ℝ) ((z 0 : ℝ) + w) := by
        refine ⟨?_, ?_⟩
        · exact_mod_cast hz.monotone (Fin.zero_le i)
        · have hh : (z i : ℝ) ≤ z (Fin.last r) := by exact_mod_cast hz.monotone (Fin.le_last i)
          exact hh.trans (by change _ ≤ (z 0 : ℝ) + w; linarith only [hzW])
      obtain ⟨D, hDi, hDb, hDI⟩ := hH tq htqB N hN (z 0) w hw z hwz
      simp only [htq] at hDb
      refine ⟨fun ω => D ω + 2 * J ω, hDi.add (hJi.const_mul _), ae_of_all _ fun ω i => ?_, ?_⟩
      · exact gauss_abs_of_join _ _ _ _ _ _ (hb (z i) (hzw i) ω) (hb (z 0) (hzw 0) ω) (hDb ω i)
      · rw [integral_add hDi (hJi.const_mul _), integral_const_mul]
        exact add_le_add hDI (mul_le_mul_of_nonneg_left hBJn (by norm_num))
    have hτ : vStep * (d.toNat : ℝ≥0) = Real.toNNReal (2 * κ * respShift μ k t) := by
      rw [show d.toNat = respShift μ k t from Int.toNat_natCast _]
      exact gauss_step_variance hκ _
    have hmain := gauss_layered_minimum_bound P U hUi hmean u y A S E σ H hS hE hσ d hd vStep hsite
      hspacing (fun z hz hzw v hv i hi hg => by
        rw [gaussSiteGap, dite_eq_left hi, Int.cast_sub] at hg
        simpa only [hτ, U, q, E, σ, d, Int.cast_natCast] using
          hstep m hm hm' x hx ε le_rfl hε' (r + 1) hj z hz hzw u v hv i hi hg) hspan
    have hj₁ : (1 : ℝ) ≤ (r + 1 : ℝ) := le_add_of_nonneg_left (Nat.cast_nonneg _)
    have hjβ : (r + 1 : ℝ) ≤ n ^ β := by simpa only [Nat.cast_succ] using hj
    have hnoise : (r + 1 : ℝ) * σ ≤ K := gauss_initial_noise_le hn hβ hQpos hjβ
    have ⟨hshort, hres⟩ := gauss_sqrt_short_span_le hn hβ hQpos hBd hR.le hj₁ hjβ hRsmall
    have hvStep : Real.sqrt (vStep : ℝ) ≤ Real.sqrt (2 * Cmove) := by
      apply Real.sqrt_le_sqrt
      change (↑(Real.toNNReal (2 * κ)) : ℝ) ≤ _
      rw [Real.coe_toNNReal _ (by positivity)]
      linarith only [hκC]
    have hcost : 2 * A / d * E ≤ Cmove * (2 + 2 * Bd) * K := by
      dsimp only [A, E, σ, ε, K]
      rw [← hβa]
      have he := gauss_move_error_le hn hβ hβ' hQpos hdR hBd hdB
      dsimp only at he
      calc
        _ = Cmove * (2 * (n ^ β * Q ^ 2) / d *
          ((d : ℝ) / Q * (n ^ (-(3 * β))) ^ (-(2 : ℝ)) * n ^ (-(20 * β)) +
            (d : ℝ) ^ 2 * (n ^ (-(3 * β)) * Q) ^ (-(3 : ℝ)))) := by ring
        _ ≤ _ := by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left he hCm.le
    have hjoin := gauss_join_scale_le hn hβ' hc hQlo
    have hnoiseTotal : M *
        (2 * ((r + 1 : ℝ) * σ) + Real.sqrt (vStep : ℝ) * ((r + 1 : ℝ) * Real.sqrt R)) ≤
        M * (2 + Real.sqrt (2 * Cmove) * L) * K := by
      calc
        _ ≤ M * (2 * K + Real.sqrt (2 * Cmove) * (L * K)) := mul_le_mul_of_nonneg_left
            (add_le_add (mul_le_mul_of_nonneg_left hnoise (by norm_num))
              (mul_le_mul hvStep hres (by positivity) (by positivity))) hM
        _ = _ := by ring
    have hHbound : H ≤ (BH * L + 2 * BJ * c⁻¹) * K := by
      calc
        _ ≤ BH * (L * K) + 2 * (BJ * (c⁻¹ * K)) :=
          add_le_add (mul_le_mul_of_nonneg_left hshort hBH.le)
            (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hjoin hBJ.le) (by norm_num))
        _ = _ := by ring
    let B := M * (2 + Real.sqrt (2 * Cmove) * L) + Cmove * (2 + 2 * Bd) + BH * L + 2 * BJ * c⁻¹
    have hUbound : _ ≤ B * K := hmain.trans (by
      dsimp only [B]
      linarith only [hnoiseTotal, hcost, hHbound, show
        (M * (2 + Real.sqrt (2 * Cmove) * L) + Cmove * (2 + 2 * Bd) + BH * L + 2 * BJ * c⁻¹) * K =
          M * (2 + Real.sqrt (2 * Cmove) * L) * K + Cmove * (2 + 2 * Bd) * K +
            (BH * L + 2 * BJ * c⁻¹) * K by ring])
    have hCbound : (B + 2 * BJ * c⁻¹) * K ≤ C * K := by
      apply mul_le_mul_of_nonneg_right _ hK
      dsimp only [B, C]
      linarith only [hCm]
    obtain hG | hG := hG
    · subst G
      refine ⟨gauss_integrable_ciInf (fun i => ((integrable_const _).add (hUi (y i))).sub (hUi 0)),
        hUbound.trans ?_⟩
      have hb₀ : B ≤ B + 2 * BJ * c⁻¹ := le_add_of_nonneg_right (by positivity)
      simpa only [K, mul_assoc] using (mul_le_mul_of_nonneg_right hb₀ hK).trans hCbound
    · subst G
      obtain ⟨hVi', hdiff⟩ := gauss_join_minimum y u U V J hUi
        (fun i => hVi (y i) (hsite i)) (hVi 0 hzero)
        (fun ω i => hb (y i) (hsite i) ω) (hb 0 hzero) hJi
      have hdiff' := hdiff.trans (mul_le_mul_of_nonneg_left
        (hBJn.trans (mul_le_mul_of_nonneg_left hjoin hBJ.le)) (by norm_num : (0 : ℝ) ≤ 2))
      have hb₁ : 2 * (BJ * (c⁻¹ * K)) + B * K ≤ C * K :=
        (show 2 * (BJ * (c⁻¹ * K)) + B * K = (B + 2 * BJ * c⁻¹) * K by ring).le.trans hCbound
      refine ⟨hVi', ?_⟩
      change |(∫ ω, ⨅ i, u i + V ω (y i) - V ω 0 ∂P) -
        ∫ ξ, ⨅ i, u i + gridWalk ξ (y i) ∂gaussIncrLaw (GridEdge ⌈A⌉₊) vStep| ≤ C * n ^ (-β) * Q
      rw [mul_assoc]
      exact (abs_sub_le _ (∫ ω, ⨅ i, u i + U ω (y i) - U ω 0 ∂P) _).trans
        ((add_le_add hdiff' hUbound).trans hb₁)

/-- h:gauss and h:minima (pl:3100–3104), conditional on the published one-move estimate. -/
theorem minima_gauss_compare_of_useful_of_inputs
    (h_noisyMin_one_move_of_useful : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (_hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (_hP : IsIIDWeights P F) (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
    ∃ ζ a₀ C : ℝ, 0 < ζ ∧ ζ < 1 / 100 ∧ 0 < a₀ ∧ a₀ ≤ 1 / 200 ∧ 0 < C ∧ ∃ k₀ : ℕ,
      ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 1 → ∃ κ : ℝ, 0 ≤ κ ∧ κ ≤ C ∧
      ∀ m : ℕ, respLayers ζ k ≤ m → m < 2 * respLayers ζ k → ∀ x : ℝ, |x| ≤ 1 →
      ∀ ε : ℝ, ((k : ℝ) ^ 20) ^ (-(3 * (a₀ / 20))) ≤ ε → ε ≤ 1 →
      ∀ (j : ℕ) [NeZero j], (j : ℝ) ≤ ((k : ℝ) ^ 20) ^ (a₀ / 20) →
      ∀ y : Fin j → ℤ, StrictMono y →
      (∀ l, |(y l : ℝ)| ≤ ((k : ℝ) ^ 20) ^ (a₀ / 20) * scaleW μ ((k : ℝ) ^ 20) t) →
      ∀ (u : Fin j → ℝ) (v : Fin j → ℝ≥0),
      (∀ l, (ε * scaleR μ ((k : ℝ) ^ 20) t) ^ 2 ≤ (v l : ℝ)) →
      ∀ l₀ : Fin j, ∀ hl₀ : (l₀ : ℕ) + 1 < j,
      (((k : ℝ) ^ 20) ^ (-a₀) * scaleW μ ((k : ℝ) ^ 20) t + respShift μ k t ≤
        (y ⟨l₀ + 1, hl₀⟩ : ℝ) - y l₀) →
      let G := fun (ω : Config 1) (y' : ℤ) =>
        (layeredProfile (k ^ 19) m (respTilt μ k t x) ω y').toReal
      |noisyMin P G (fun l => if l ≤ l₀ then y l + respShift μ k t else y l) u
          (fun l => if l = l₀ then v l + Real.toNNReal (2 * κ * respShift μ k t) else v l) -
        noisyMin P G y u v| ≤
      C * ((respShift μ k t : ℝ) / scaleR μ ((k : ℝ) ^ 20) t * ε ^ (-(2 : ℝ)) *
          ((k : ℝ) ^ 20) ^ (-a₀) +
        (respShift μ k t : ℝ) ^ 2 * (ε * scaleR μ ((k : ℝ) ^ 20) t) ^ (-(3 : ℝ))))
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    ∃ ζ a₀ C : ℝ, 0 < ζ ∧ ζ < 1 / 100 ∧ 0 < a₀ ∧ a₀ ≤ 1 / 200 ∧ 0 < C ∧ ∃ k₀ : ℕ,
      ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 1 → ∃ κ : ℝ, 0 ≤ κ ∧ κ ≤ C ∧
      ∀ m : ℕ, respLayers ζ k ≤ m → m < 2 * respLayers ζ k → ∀ x : ℝ, |x| ≤ 1 →
      ∀ (j : ℕ) [NeZero j], (j : ℝ) ≤ ((k : ℝ) ^ 20) ^ (a₀ / 20) →
      ∀ y : Fin j → ℤ,
      (∀ l, |(y l : ℝ)| ≤ ((k : ℝ) ^ 20) ^ (a₀ / 20) * scaleW μ ((k : ℝ) ^ 20) t) →
      (∀ l l' : Fin j, l < l' →
        ((k : ℝ) ^ 20) ^ (-a₀) * scaleW μ ((k : ℝ) ^ 20) t ≤ (y l' : ℝ) - y l) →
      ∀ u : Fin j → ℝ, ∀ G : Config 1 → ℤ → ℝ,
      (G = fun ω y' => (layeredProfile (k ^ 19) m (respTilt μ k t x) ω y').toReal) ∨
        (G = fun ω y' => (corLinearExit 0 ((m * k ^ 19 : ℕ) : ℤ) (respTilt μ k t x) y' ω).toReal) →
      Integrable (fun ω => ⨅ l : Fin j, (u l + G ω (y l) - G ω 0)) P ∧
      |(∫ ω, ⨅ l : Fin j, (u l + G ω (y l) - G ω 0) ∂P) -
        ∫ ξ, ⨅ l : Fin j, (u l + gridWalk ξ (y l))
          ∂gaussIncrLaw (GridEdge ⌈((k : ℝ) ^ 20) ^ (a₀ / 20) * scaleW μ ((k : ℝ) ^ 20) t⌉₊)
            (Real.toNNReal (2 * κ))| ≤
        C * ((k : ℝ) ^ 20) ^ (-(a₀ / 20)) * scaleR μ ((k : ℝ) ^ 20) t :=
  minima_gauss_compare_of_useful_of_inputs_core h_noisyMin_one_move_of_useful F hU P hP μ hμ

end FPPCurvature
