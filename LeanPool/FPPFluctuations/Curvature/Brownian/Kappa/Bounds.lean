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
import LeanPool.FPPFluctuations.Curvature.Brownian.Crude.Finw08
import LeanPool.FPPFluctuations.Curvature.Brownian.Join.Finw08
import LeanPool.FPPFluctuations.Curvature.Brownian.Layer.Geometry
import LeanPool.FPPFluctuations.Curvature.Brownian.Loc.Tails
import LeanPool.FPPFluctuations.Curvature.Brownian.Tilts.Finw08
import LeanPool.FPPFluctuations.Curvature.Profile.Defs.BasicAPI
import LeanPool.FPPFluctuations.Curvature.Profile.PosLem.StripWindow
import LeanPool.FPPFluctuations.Curvature.Profile.Rough.Crossings
import LeanPool.FPPFluctuations.Curvature.Profile.Rough.Finw08
import LeanPool.FPPFluctuations.Lattice.Scale
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Bounds on the coefficient of the response formula, by summing the constant-test response. -/

public section

namespace FPPCurvature

open MeasureTheory ProbabilityTheory Filter Set CurvatureVariance FPPLattice
open scoped NNReal ENNReal Topology

private theorem kappa_sq_of_scaled_tail {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {c C θ : ℝ} (hc : 0 < c) (hC : 0 < C)
    (hθ : 0 < θ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {X : Ω → ℝ}, Measurable X → ∀ {b : ℝ}, 0 < b →
      (∀ v : ℝ, 1 ≤ v → P {ω | v * b < |X ω|} ≤
        ENNReal.ofReal (C * Real.exp (-(c * v ^ θ)))) →
      Integrable (fun ω => X ω ^ 2) P ∧ ∫ ω, X ω ^ 2 ∂P ≤ B * b ^ 2 := by
  obtain ⟨M, hM, hm⟩ := loc_moment_of_tail hc hθ (r := 2) (by norm_num)
  let A := max C 1 * Real.exp c
  have hA : 0 ≤ A := by dsimp [A]; positivity
  refine ⟨A * M, mul_nonneg hA hM, ?_⟩
  intro X hX b hb ht
  let Z (ω : Ω) := X ω / b
  have hz : Measurable Z := hX.div_const b
  have ht' (v : ℝ) (hv : 0 ≤ v) : P {ω | v < |Z ω|} ≤
      ENNReal.ofReal (A * Real.exp (-(c * v ^ θ))) := by
    by_cases h : 1 ≤ v
    · have heq : {ω | v < |Z ω|} = {ω | v * b < |X ω|} := by
        ext ω
        simp only [Set.mem_ofPred_eq, Z, abs_div, abs_of_pos hb, lt_div_iff₀ hb]
      rw [heq]
      apply (ht v h).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ (by
        positivity)))
      exact (le_max_left _ _).trans (le_mul_of_one_le_right (by positivity) (Real.one_le_exp hc.le))
    · have hvθ := Real.rpow_le_one hv (le_of_not_ge h) hθ.le
      calc
        P {ω | v < |Z ω|} ≤ P univ := measure_mono (subset_univ _)
        _ = ENNReal.ofReal 1 := by rw [measure_univ, ENNReal.ofReal_one]
        _ ≤ ENNReal.ofReal (A * Real.exp (-(c * v ^ θ))) := by
          apply ENNReal.ofReal_le_ofReal
          dsimp [A]
          rw [mul_assoc, ← Real.exp_add]
          exact one_le_mul_of_one_le_of_one_le (le_max_right _ _)
            (Real.one_le_exp (by nlinarith only [hc, hvθ]))
  obtain ⟨hi, hI⟩ := hm P Z hz A hA ht'
  simp only [Real.rpow_two, sq_abs] at hi hI
  have heq (ω : Ω) : X ω ^ 2 = b ^ 2 * Z ω ^ 2 := by
    dsimp [Z]
    rw [div_pow, mul_div_cancel₀ _ (pow_ne_zero _ hb.ne')]
  simp_rw [heq]
  refine ⟨hi.const_mul _, ?_⟩
  rw [integral_const_mul, mul_comm (A * M)]
  exact mul_le_mul_of_nonneg_left hI (sq_nonneg _)

private theorem kappa_regFlat_increment (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t : ℝ, |t| ≤ 5 / 4 → ∀ N : ℕ, 1 ≤ N → ∀ s : ℤ,
      let q := deriv (slopeCost μ) t
      let X := fun ω => (regFlat μ t q 0 N 0 ω).toReal - (regFlat μ t q 0 N s ω).toReal
      Integrable (fun ω => X ω ^ 2) P ∧ ∫ ω, X ω ^ 2 ∂P ≤ B * |(s : ℝ)| := by
  obtain ⟨c, C, θ, hc, hC, hθ, ht⟩ := profile_root_increment_of_useful F hU P hP μ hμ
  obtain ⟨B, hB, hsq⟩ := kappa_sq_of_scaled_tail P hc hC hθ
  refine ⟨B, hB, fun t ht' N hN s => ?_⟩
  dsimp only
  by_cases hs : s = 0
  · subst s
    simp
  have hs' : (0 : ℝ) ≠ (s : ℝ) := by exact_mod_cast Ne.symm hs
  have hb : 0 < Real.sqrt |(s : ℝ)| := Real.sqrt_pos_of_pos (abs_pos.mpr hs'.symm)
  obtain ⟨hi, hI⟩ := hsq
    (((regFlat_measurable μ t (deriv (slopeCost μ) t) 0 N 0).ereal_toReal).sub
      (regFlat_measurable μ t (deriv (slopeCost μ) t) 0 N s).ereal_toReal) hb
    (fun v hv => by
      have h := ht t ht' N hN ((0 : ℤ) : ℝ) (s : ℝ) (by simpa only [Int.cast_zero] using hs') v hv
      simp only [linInterp_intCast] at h
      simpa only [Int.cast_zero, zero_sub, abs_neg, Pi.sub_apply] using h)
  exact ⟨hi, hI.trans_eq (by rw [Real.sq_sqrt (abs_nonneg _)])⟩

private theorem kappa_singleton (L m : ℕ) (q : ℝ) (y s : ℤ) (ω : Config 1) :
    groupValue L m q {y} (fun _ => 0) s ω = (layeredProfile L m q ω (y - s)).toReal := by
  obtain ⟨z, hz, he⟩ := exists_eq_groupMin (Finset.singleton_nonempty y)
    (fun _ => 0) (fun z => (layeredProfile L m q ω (z - s)).toReal)
  rw [Finset.mem_singleton.mp hz, zero_add] at he
  exact he

private theorem kappa_stationarity (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (P : Measure (Config 1)) (hP : IsIIDWeights P F) {L m : ℕ} (hL : 1 ≤ L) (q : ℝ)
    (d s : ℤ) :
    let Y := fun (ω : Config 1) (y : ℤ) => (layeredProfile L m q ω y).toReal
    ∫ ω, (Y ω (-d) - Y ω s) ^ 2 ∂P = ∫ ω, (Y ω 0 - Y ω (s + d)) ^ 2 ∂P := by
  let G (j : ℤ) (ω : Config 1) (y : ℤ) := (layeredProfile L m q ω (y + j)).toReal
  let f (z : ℤ → ℝ) := (z 0 - z (s + d)) ^ 2
  have hG (j : ℤ) : Measurable (G j) :=
    measurable_pi_iff.mpr fun y => (measurable_layeredProfile L m q (y + j)).ereal_toReal
  have hf : Measurable f := ((measurable_pi_apply (0 : ℤ)).sub (measurable_pi_apply (s +
    d))).pow_const _
  have hmap : P.map (G (-d)) = P.map (G 0) := by
    simpa only [G, add_zero] using layeredProfile_map_translate hP hL q (-d)
  have heq : (∫ ω, f (G (-d) ω) ∂P) = ∫ ω, f (G 0 ω) ∂P := by
    rw [← integral_map (hG (-d)).aemeasurable hf.aestronglyMeasurable,
      ← integral_map (hG 0).aemeasurable hf.aestronglyMeasurable, hmap]
  simpa only [G, f, zero_add, add_zero, add_neg_cancel_right] using heq

private theorem kappa_join_increment (P : Measure (Config 1)) (μ : PtNorm 1)
    (t : ℝ) (L m : ℕ) (hN : 1 ≤ m * L) (s : ℤ)
    (hfin : ∀ i : ℤ, ∀ᵐ ω ∂P, ⊥ < regFlat μ t (deriv (slopeCost μ) t) 0 (m * L : ℕ) i ω ∧
      regFlat μ t (deriv (slopeCost μ) t) 0 (m * L : ℕ) i ω < ⊤)
    (H : Config 1 → ℝ) (hH : Integrable H P)
    (hdom : ∀ i : ℤ, i = 0 ∨ i = s → ∀ ω,
      ((layeredProfile L m (deriv (slopeCost μ) t) ω i).toReal -
        (corLinearExit 0 ((m * L : ℕ) : ℤ) (deriv (slopeCost μ) t) i ω).toReal) ^ 2 ≤ H ω)
    (hI : Integrable (fun ω =>
      ((regFlat μ t (deriv (slopeCost μ) t) 0 (m * L : ℕ) 0 ω).toReal -
        (regFlat μ t (deriv (slopeCost μ) t) 0 (m * L : ℕ) s ω).toReal) ^ 2) P) :
    let Y := fun (ω : Config 1) (i : ℤ) => (layeredProfile L m (deriv (slopeCost μ) t) ω i).toReal
    (∫ ω, (Y ω 0 - Y ω s) ^ 2 ∂P) / 2 ≤
      (∫ ω, ((regFlat μ t (deriv (slopeCost μ) t) 0 (m * L : ℕ) 0 ω).toReal -
        (regFlat μ t (deriv (slopeCost μ) t) 0 (m * L : ℕ) s ω).toReal) ^ 2 ∂P) +
      4 * ∫ ω, H ω ∂P := by
  let q := deriv (slopeCost μ) t
  let Y (ω : Config 1) (i : ℤ) := (layeredProfile L m q ω i).toReal
  let X (ω : Config 1) (i : ℤ) := (regFlat μ t q 0 (m * L : ℕ) i ω).toReal
  let T (ω : Config 1) (i : ℤ) := (corLinearExit 0 ((m * L : ℕ) : ℤ) q i ω).toReal
  change (∫ ω, (Y ω 0 - Y ω s) ^ 2 ∂P) / 2 ≤ _
  have hsum : Integrable (fun ω => 2 * (X ω 0 - X ω s) ^ 2 + 8 * H ω) P :=
    (hI.const_mul 2).add (hH.const_mul 8)
  have hle : ∀ᵐ ω ∂P, (Y ω 0 - Y ω s) ^ 2 ≤ 2 * (X ω 0 - X ω s) ^ 2 + 8 * H ω := by
    filter_upwards [hfin 0, hfin s] with ω h₀ hs
    have hT (i : ℤ) (hi₀ : ⊥ < regFlat μ t q 0 (m * L : ℕ) i ω)
        (hit : regFlat μ t q 0 (m * L : ℕ) i ω < ⊤) :
        T ω i = X ω i + (m * L : ℕ) * (slopeCost μ t - q * t) := by
      change (corLinearExit 0 ((m * L : ℕ) : ℤ) q i ω).toReal =
        (regFlat μ t q 0 (m * L : ℕ) i ω).toReal + _
      rw [corLinearExit_eq_regFlat_add μ t q _ hN, EReal.toReal_add hit.ne hi₀.ne'
        (EReal.coe_ne_top _) (EReal.coe_ne_bot _), EReal.toReal_coe]
    have he : T ω 0 - T ω s = X ω 0 - X ω s := by rw [hT 0 h₀.1 h₀.2, hT s hs.1 hs.2]; ring
    let a := T ω 0 - T ω s
    let b := Y ω 0 - T ω 0
    let c := Y ω s - T ω s
    have hb : b ^ 2 ≤ H ω := hdom 0 (Or.inl rfl) ω
    have hc : c ^ 2 ≤ H ω := hdom s (Or.inr rfl) ω
    have hy : Y ω 0 - Y ω s = a + (b - c) := by dsimp [a, b, c]; ring
    rw [hy, ← he]
    change (a + (b - c)) ^ 2 ≤ 2 * a ^ 2 + 8 * H ω
    nlinarith only [sq_nonneg (a - (b - c)), sq_nonneg (b + c), hb, hc]
  have hY (i : ℤ) : Measurable (fun ω => Y ω i) :=
    (measurable_layeredProfile L m q i).ereal_toReal
  have hi : Integrable (fun ω => (Y ω 0 - Y ω s) ^ 2) P :=
    hsum.mono' (((hY 0).sub (hY s)).pow_const (2 : ℕ)).aestronglyMeasurable
      (hle.mono fun ω h => by rwa [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)])
  have h := integral_mono_ae hi hsum hle
  rw [integral_add ((hI.const_mul 2)) (hH.const_mul 8), integral_const_mul, integral_const_mul] at h
  linarith only [h]

private theorem kappa_grid {W : ℝ} {d : ℕ} (hd : 1 ≤ d) (hdW : (d : ℝ) ≤ W / 4)
    {s₀ : ℤ} (hs₀ : (s₀ : ℝ) ≤ W / 4) :
    ∃ J : ℕ, W / 2 ≤ (J : ℝ) * d ∧ (s₀ : ℝ) + (J : ℝ) * d ≤ W := by
  have hd' : 0 < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  let u := (W - s₀) / (d : ℝ)
  have hu : 0 ≤ u := by dsimp [u]; exact div_nonneg (by linarith) hd'.le
  refine ⟨⌊u⌋₊, ?_, ?_⟩
  · have h := (div_lt_iff₀ hd').mp (Nat.lt_floor_add_one u)
    change W - (s₀ : ℝ) < ((⌊u⌋₊ : ℝ) + 1) * d at h
    linarith only [h, hs₀, hdW, show ((⌊u⌋₊ : ℝ) + 1) * d = (⌊u⌋₊ : ℝ) * d + d by ring]
  · have h := (le_div_iff₀ hd').mp (Nat.floor_le hu)
    linarith only [h]

private theorem kappa_telescope (G : ℤ → ℝ) (s₀ : ℤ) (d J : ℕ) (κ E : ℝ)
    (h : ∀ j : ℕ, j < J →
      |(G (s₀ + ((j + 1 : ℕ) : ℤ) * d) - G (s₀ + (j : ℤ) * d)) -
        (d : ℝ) * κ| ≤ d * E) :
    |(G (s₀ + (J : ℤ) * d) - G s₀) - ((J : ℝ) * d) * κ| ≤ ((J : ℝ) * d) * E := by
  induction J with
  | zero => simp
  | succ J ih =>
    have hstep := h J (Nat.lt_succ_self _)
    have hprev := ih (fun j hj => h j (hj.trans (Nat.lt_succ_self _)))
    rw [show (G (s₀ + ((J + 1 : ℕ) : ℤ) * d) - G s₀) - ((↑(J + 1) : ℝ) * d) * κ =
        ((G (s₀ + ((J + 1 : ℕ) : ℤ) * d) - G (s₀ + (J : ℤ) * d)) - (d : ℝ) * κ) +
        ((G (s₀ + (J : ℤ) * d) - G s₀) - ((J : ℝ) * d) * κ) by push_cast; ring]
    exact (abs_add_le ..).trans ((add_le_add hstep hprev).trans_eq (by push_cast; ring))

private theorem kappa_grid_terminal {G U i p W c : ℝ} (hU : 0 ≤ U) (hW : 0 ≤ W) (hc : 0 < c)
    (hG : G ≤ U * (i + p)) (hi : i ≤ W) (hp : p ≤ 1 / c * W) :
    G ≤ U * ((1 + 2 / c) + 1) * W := by
  have hM : 1 + 1 / c ≤ (1 + 2 / c) + 1 := by
    have hh : 0 ≤ 1 / c := by positivity
    linarith only [hh, show 2 / c = 2 * (1 / c) by ring]
  calc
    G ≤ U * (W + 1 / c * W) :=
      hG.trans (mul_le_mul_of_nonneg_left (add_le_add hi hp) hU)
    _ = U * (1 + 1 / c) * W := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hM hU) hW

/-- h:kappa (pl:3085–3098): any coefficient of (R) satisfies `−C n^{−a₀} ≤ κ ≤ C`,
`a₀ = min(a, θ, 1/200)`. -/
private theorem kappa_power_window {n a₀ c W : ℝ}
    (hn : 1 ≤ n) (ha₀max : a₀ ≤ 1 / 200) (hc : 0 < c) (hw : c * n ^ (1 / 2 : ℝ) ≤ W) :
    n ^ (1 / 6 : ℝ) ≤ (1 / c) * (n ^ (-a₀) * W) := by
  let p := n ^ (1 / 6 : ℝ)
  let e := n ^ (-a₀)
  have hn₀ := zero_lt_one.trans_le hn
  have hpow : p ≤ e * n ^ (1 / 2 : ℝ) := by
    dsimp only [p, e]
    rw [← Real.rpow_add hn₀]
    exact Real.rpow_le_rpow_of_exponent_le hn (by linarith only [ha₀max])
  calc
    p ≤ e * n ^ (1 / 2 : ℝ) := hpow
    _ = (1 / c) * (e * (c * n ^ (1 / 2 : ℝ))) := by field_simp
    _ ≤ (1 / c) * (e * W) := by gcongr

private theorem kappa_first_grid_point {W c e p : ℝ} (hW : 0 < W)
    (hp : 1 ≤ p) (hpW : p ≤ (1 / c) * (e * W)) :
    let M := 1 + 2 / c
    M * e ≤ 1 / 4 →
    let s₀ : ℤ := ⌈e * W⌉
    e * W ≤ (s₀ : ℝ) ∧ (s₀ : ℝ) + p ≤ M * (e * W) ∧ (s₀ : ℝ) ≤ W / 4 := by
  intro M heSmall s₀
  have hs₀lo : e * W ≤ (s₀ : ℝ) := Int.le_ceil _
  have hs₀p : (s₀ : ℝ) + p ≤ M * (e * W) := by
    have hceil := (Int.ceil_lt_add_one (e * W)).le
    dsimp only [M]
    linarith only [hceil, hp, hpW, show (1 + 2 / c) * (e * W) =
      e * W + 2 * ((1 / c) * (e * W)) by ring]
  have hs₀hi : (s₀ : ℝ) ≤ W / 4 := by
    have hsmall := mul_le_mul_of_nonneg_right heSmall hW.le
    change M * e * W ≤ 1 / 4 * W at hsmall
    rw [mul_assoc] at hsmall
    linarith only [hs₀p, hp, hsmall]
  exact ⟨hs₀lo, hs₀p, hs₀hi⟩

private theorem kappa_grid_endpoint_bounds {G₀ G₁ U M e W ℓ : ℝ}
    (hU₀ : 0 < U) (hM : 0 < M) (he : 0 < e) (hℓ : 0 < ℓ) (hlen : W / 2 ≤ ℓ)
    (hstart : G₀ ≤ U * (M * (e * W))) (hend : G₁ ≤ U * (M + 1) * W) :
    G₀ ≤ ℓ * ((2 * U * (M + 1)) * e) ∧ G₁ ≤ ℓ * (2 * U * (M + 1)) := by
  have hstart' : G₀ ≤ ℓ * ((2 * U * (M + 1)) * e) := by
    have h := mul_le_mul_of_nonneg_right hlen (show 0 ≤ (2 * U * M) * e by positivity)
    have h' := mul_le_mul_of_nonneg_left
      (show 2 * U * M * e ≤ 2 * U * (M + 1) * e by
        nlinarith only [mul_nonneg hU₀.le he.le]) hℓ.le
    exact (hstart.trans (by nlinarith only [h])).trans h'
  have hend' : G₁ ≤ ℓ * (2 * U * (M + 1)) := by
    have h := mul_le_mul_of_nonneg_right hlen (show 0 ≤ 2 * U * (M + 1) by positivity)
    exact hend.trans (by nlinarith only [h])
  exact ⟨hstart', hend'⟩

private theorem kappa_eventual_small_power {a : ℝ} (M : ℝ) (ha : 0 < a)
    (hnlim : Tendsto (fun k : ℕ => (k : ℝ) ^ 20) atTop atTop) :
    ∀ᶠ k : ℕ in atTop, M * ((k : ℝ) ^ 20) ^ (-a) ≤ 1 / 4 := by
  have h := ((tendsto_rpow_neg_atTop ha).comp hnlim).const_mul M
  rw [mul_zero] at h
  exact h.eventually (eventually_le_nhds (by norm_num : (0 : ℝ) < 1 / 4))

/-- The statement assumed as `h_response_formula_of_useful` in
`response_coeff_bounds_of_useful_of_inputs`. -/
private abbrev ResponseFormulaOfUsefulInput : Prop :=
    ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (_hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (_hP : IsIIDWeights P F) (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
    ∃ ζ a θ C : ℝ, 0 < ζ ∧ ζ < 1 / 100 ∧ 0 < a ∧ 0 < θ ∧ 0 < C ∧ ∃ k₀ : ℕ,
      ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 1 → 1 ≤ respShift μ k t ∧ ∃ κ : ℝ,
      ∀ m : ℕ, respLayers ζ k ≤ m → m < 2 * respLayers ζ k → ∀ x : ℝ, |x| ≤ 1 →
      ∀ IA IB : Finset ℤ, IA.Nonempty → IB.Nonempty →
      (∀ y ∈ IA ∪ IB, |(y : ℝ)| ≤ ((k : ℝ) ^ 20) ^ a * scaleW μ ((k : ℝ) ^ 20) t) →
      (∀ y ∈ IA, ∀ y' ∈ IB,
        ((k : ℝ) ^ 20) ^ (-a) * scaleW μ ((k : ℝ) ^ 20) t ≤ (y' : ℝ) - y) →
      ∀ fA fB : ℤ → ℝ, ∀ φ : ℝ → ℝ, (∀ c, |φ c| ≤ 1) → LipschitzWith 1 φ →
      |responseFunctional P (k ^ 19) m (respShift μ k t) (respTilt μ k t x)
          (scaleR μ ((k : ℝ) ^ 20) t) IA IB fA fB φ -
        κ * ∫ ω, φ ((groupValue (k ^ 19) m (respTilt μ k t x) IA fA 0 ω -
            groupValue (k ^ 19) m (respTilt μ k t x) IB fB 0 ω) /
              scaleR μ ((k : ℝ) ^ 20) t) ∂P| ≤
        C * ((k : ℝ) ^ 20) ^ (-θ)

/-- The conclusion of `response_coeff_bounds_of_useful_of_inputs`. -/
private abbrev ResponseCoeffBoundsOfUsefulOfInputsConclusion (P : Measure (Config 1))
    (μ : PtNorm 1) : Prop :=
    ∃ ζ a θ C : ℝ, 0 < ζ ∧ ζ < 1 / 100 ∧ 0 < a ∧ 0 < θ ∧ 0 < C ∧ ∃ k₀ : ℕ,
      ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 1 → 1 ≤ respShift μ k t ∧ ∃ κ : ℝ,
      -(C * ((k : ℝ) ^ 20) ^ (-(min (min a θ) (1 / 200)))) ≤ κ ∧ κ ≤ C ∧
      ∀ m : ℕ, respLayers ζ k ≤ m → m < 2 * respLayers ζ k → ∀ x : ℝ, |x| ≤ 1 →
      ∀ IA IB : Finset ℤ, IA.Nonempty → IB.Nonempty →
      (∀ y ∈ IA ∪ IB, |(y : ℝ)| ≤ ((k : ℝ) ^ 20) ^ a * scaleW μ ((k : ℝ) ^ 20) t) →
      (∀ y ∈ IA, ∀ y' ∈ IB,
        ((k : ℝ) ^ 20) ^ (-a) * scaleW μ ((k : ℝ) ^ 20) t ≤ (y' : ℝ) - y) →
      ∀ fA fB : ℤ → ℝ, ∀ φ : ℝ → ℝ, (∀ c, |φ c| ≤ 1) → LipschitzWith 1 φ →
      |responseFunctional P (k ^ 19) m (respShift μ k t) (respTilt μ k t x)
          (scaleR μ ((k : ℝ) ^ 20) t) IA IB fA fB φ -
        κ * ∫ ω, φ ((groupValue (k ^ 19) m (respTilt μ k t x) IA fA 0 ω -
            groupValue (k ^ 19) m (respTilt μ k t x) IB fB 0 ω) /
              scaleR μ ((k : ℝ) ^ 20) t) ∂P| ≤
        C * ((k : ℝ) ^ 20) ^ (-θ)

private theorem response_coeff_bounds_of_useful_of_inputs_core_hG (F : Measure ℝ≥0)
    [IsProbabilityMeasure F] (_hU : UsefulLaw F) (P : Measure (Config (1 : ℕ)))
    [IsProbabilityMeasure P] (_hP : IsIIDWeights P F) (μ : PtNorm (1 : ℕ))
    (_hμ : IsTimeConstant P μ) (ζ : ℝ) (kR : ℕ) (c : ℝ) (_hc : (0 : ℝ) < c) (kU kO : ℕ) (CJ : ℝ)
    (hCJ : (0 : ℝ) < CJ) (kJ : ℕ)
    (hJ : ∀ (k : ℕ), kJ ≤ k → ∀ (t : ℝ), |t| ≤ (1 : ℝ) → ∀ (m : ℕ), respLayers ζ k ≤ m → m < (2 :
        ℕ) * respLayers ζ k → ∀ (x : ℝ), |x| ≤ (1 : ℝ) →
        have G := fun (ω : Config (1 : ℕ)) (y : ℤ) ↦ |(layeredProfile (k ^ (19 : ℕ)) m (respTilt μ
            k t x) ω y).toReal - (corLinearExit (0 : ℤ) (↑(m * k ^ (19 : ℕ)) : ℤ) (respTilt μ k t
            x) y ω).toReal|;
        have Y := ⌊((↑k : ℝ) ^ (20 : ℕ)) ^ (2 : ℝ)⌋;
        Integrable (fun (ω : Config (1 : ℕ)) ↦ (⨆ (y : ↥(Finset.Icc (-Y) Y)), G ω (↑y : ℤ)) ^ (2 :
        ℝ)) P ∧ ∫ (ω : Config (1 : ℕ)), (⨆ (y : ↥(Finset.Icc (-Y) Y)), G ω (↑y : ℤ)) ^ (2 : ℝ) ∂P
        ≤ CJ * (((↑k : ℝ) ^ (20 : ℕ)) ^ (1 / 12 : ℝ)) ^ (2 : ℝ)) (B : ℝ) (hB : (0 : ℝ) ≤ B)
    (hinc : ∀ (t : ℝ), |t| ≤ (5 / 4 : ℝ) → ∀ (N : ℕ), (1 : ℕ) ≤ N → ∀ (s : ℤ),
        have q := deriv (slopeCost μ) t;
        have X := fun (ω : Config (1 : ℕ)) ↦ (regFlat μ t q (0 : ℤ) (↑N : ℤ) (0 : ℤ) ω).toReal -
            (regFlat μ t q (0 : ℤ) (↑N : ℤ) s ω).toReal;
        Integrable (fun (ω : Config (1 : ℕ)) ↦ X ω ^ (2 : ℕ)) P ∧ ∫ (ω : Config (1 : ℕ)), X ω ^ (2
        : ℕ) ∂P ≤ B * |(↑s : ℝ)|) (D : ℝ)
    (hD : ∀ (t : ℝ), |t| ≤ (5 / 4 : ℝ) → ∀ (s : ℝ), (1 : ℝ) ≤ s → scaleW μ s t ≤ D * s) :
    let U : ℝ := B + (4 : ℝ) * CJ + (1 : ℝ)
    ∀ (K : ℕ) (k : ℕ) (_hk : max K (max kR (max kU (max kO kJ))) ≤ k) (t : ℝ) (_ht : |t| ≤ (1 : ℝ))
      (_hDn : D ≤ (↑k : ℝ) ^ (20 : ℕ)) (_hk₂ : (2 : ℕ) ≤ k)
      (_hmargin : |deriv (slopeCost μ) t| + (1 : ℝ) / scaleR μ ((↑k : ℝ) ^ (20 : ℕ)) t ≤ ((↑μ :
          Seminorm ℝ (Pt (1 : ℕ))) : Pt (1 : ℕ) → ℝ) (pt2 (0 : ℝ) (1 : ℝ)) - c),
    let n : ℝ := (↑k : ℝ) ^ (20 : ℕ)
    let W : ℝ := scaleW μ n t
    let p : ℝ := n ^ (1 / 6 : ℝ)
    let m : ℕ := respLayers ζ k
    let L : ℕ := k ^ (19 : ℕ)
    let q : ℝ := deriv (slopeCost μ) t
    ∀ (_hn : (1 : ℝ) ≤ n) (_hn₀ : (0 : ℝ) < n) (_hp : (1 : ℝ) ≤ p) (_hm : (1 : ℕ) ≤ m)
      (_hm' : m < (2 : ℕ) * m) (_hL : (2 : ℕ) ≤ L) (_hN : (2 : ℕ) ≤ m * L)
      (_hq : respTilt μ k t (0 : ℝ) = q) (_ht' : |t| ≤ (5 / 4 : ℝ))
      (_hqmargin : |q| ≤ ((↑μ : Seminorm ℝ (Pt (1 : ℕ))) : Pt (1 : ℕ) → ℝ) (pt2 (0 : ℝ) (1 : ℝ)) -
          c)
      (_hF : ∀ (i : ℤ), ∀ᵐ (ω : Config (1 : ℕ)) ∂P, ⊥ < regFlat μ t q (0 : ℤ) (↑(m * L) : ℤ) i ω ∧
          regFlat μ t q (0 : ℤ) (↑(m * L) : ℤ) i ω < ⊤),
    let G : ℤ → ℝ := fun (i : ℤ) ↦ (∫ (ω : Config (1 : ℕ)), ((layeredProfile L m q ω (0 :
        ℤ)).toReal - (layeredProfile L m q ω i).toReal) ^ (2 : ℕ) ∂P) / (2 : ℝ)
    ∀ (i : ℤ) (_hi₀ : (0 : ℝ) ≤ (↑i : ℝ)) (_hi : (↑i : ℝ) ≤ W),
    G i ≤ U * ((↑i : ℝ) + p) := by
  intro U K k hk t ht hDn hk₂ hmargin n W p m L q hn hn₀ hp hm hm' hL hN hq ht' hqmargin hF G i
    hi₀ hi
  let V := ⌊n ^ (2 : ℝ)⌋
  let gap (ω : Config 1) (j : ℤ) := |(layeredProfile L m q ω j).toReal -
    (corLinearExit 0 ((m * L : ℕ) : ℤ) q j ω).toReal|
  let H (ω : Config 1) := (⨆ j : Finset.Icc (-V) V, gap ω j) ^ 2
  have hWn : W ≤ n ^ (2 : ℝ) := by
    rw [Real.rpow_two]
    exact (hD t ht' n hn).trans (by nlinarith only [mul_le_mul_of_nonneg_right hDn hn₀.le])
  have hV : 0 ≤ V := Int.floor_nonneg.mpr (by positivity)
  have hdom (j : ℤ) (hj : j = 0 ∨ j = i) (ω : Config 1) :
      ((layeredProfile L m q ω j).toReal -
        (corLinearExit 0 ((m * L : ℕ) : ℤ) q j ω).toReal) ^ 2 ≤ H ω := by
    have hj₀ : 0 ≤ j := by
      rcases hj with rfl | rfl
      · exact le_rfl
      · exact_mod_cast hi₀
    have hjV : j ≤ V := Int.le_floor.mpr (by
      rcases hj with rfl | rfl
      · rw [Int.cast_zero]
        positivity
      · exact hi.trans hWn)
    have hmem : j ∈ Finset.Icc (-V) V := Finset.mem_Icc.mpr ⟨by omega, hjV⟩
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (le_ciSup (Finite.bddAbove_range
      (fun z : Finset.Icc (-V) V => gap ω z)) ⟨j, hmem⟩) 2
  have hjoin := hJ k (by omega) t ht m le_rfl hm' 0 (by norm_num)
  simp only [hq, Real.rpow_two] at hjoin
  have hH : Integrable H P := by simpa only [H, V, gap, L, n, Real.rpow_two] using hjoin.1
  have hHI : (∫ ω, H ω ∂P) ≤ CJ * p := by
    have heq : (n ^ (1 / 12 : ℝ)) ^ (2 : ℕ) = p := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hn₀.le]
      congr 1
      norm_num
    rw [← heq]
    simpa only [H, V, gap, L, n, Real.rpow_two] using hjoin.2
  obtain ⟨hiI, hI⟩ := hinc t ht' (m * L) (by omega) i
  rw [abs_of_nonneg hi₀] at hI
  have hh := kappa_join_increment P μ t L m (by omega) i hF H hH hdom hiI
  change G i ≤ _ at hh
  calc
    G i ≤ B * (i : ℝ) + 4 * (CJ * p) := hh.trans (by linarith only [hI, hHI])
    _ ≤ U * ((i : ℝ) + p) := by
      have h₁ := mul_le_mul_of_nonneg_right (show B ≤ U by dsimp [U]; linarith only [hCJ]) hi₀
      have h₂ := mul_le_mul_of_nonneg_right
        (show 4 * CJ ≤ U by dsimp [U]; linarith only [hB]) (zero_le_one.trans hp)
      linarith only [h₁, h₂, show U * ((i : ℝ) + p) = U * (i : ℝ) + U * p by ring]

/-- The proof of `response_coeff_bounds_of_useful_of_inputs`, stated with names for its long
hypotheses and its conclusion. -/
private theorem response_coeff_bounds_of_useful_of_inputs_core
    (h_response_formula_of_useful : ResponseFormulaOfUsefulInput) (F : Measure ℝ≥0)
    [IsProbabilityMeasure F] (hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    ResponseCoeffBoundsOfUsefulOfInputsConclusion P μ := by
  unfold ResponseCoeffBoundsOfUsefulOfInputsConclusion
  obtain ⟨ζ, a, θ, CR, hζ, hζ', ha, hθ, hCR, kR, hR⟩ :=
    h_response_formula_of_useful F hU P hP μ hμ
  obtain ⟨c, Cd, hc, hCd, kU, hU'⟩ := resp_units_of_useful F hU P hP μ hμ
  obtain ⟨kO, hO⟩ := responseFunctional_one_of_useful F hU P hP μ hμ
  obtain ⟨CJ, hCJ, kJ, hJ⟩ :=
    layeredProfile_sub_linearExit_of_useful F hU P hP μ hμ ζ hζ hζ' 2 2 (by norm_num) (by norm_num)
  obtain ⟨B, hB, hinc⟩ := kappa_regFlat_increment F hU P hP μ hμ
  obtain ⟨D, _, hD⟩ := posLem_scaleW_le_linear μ
  let a₀ := min (min a θ) (1 / 200)
  have ha₀ : 0 < a₀ := lt_min (lt_min ha hθ) (by norm_num)
  have ha₀a : a₀ ≤ a := (min_le_left _ _).trans (min_le_left _ _)
  have ha₀θ : a₀ ≤ θ := (min_le_left _ _).trans (min_le_right _ _)
  have ha₀max : a₀ ≤ 1 / 200 := min_le_right _ _
  let M := 1 + 2 / c
  have hM : 0 < M := by dsimp [M]; positivity
  let U := B + 4 * CJ + 1
  have hU₀ : 0 < U := by dsimp [U]; linarith only [hB, hCJ]
  let C := CR + 2 * U * (M + 1)
  have hC : CR ≤ C := le_add_of_nonneg_right (by positivity)
  have hnlim : Tendsto (fun k : ℕ => (k : ℝ) ^ 20) atTop atTop :=
    (tendsto_pow_atTop (by decide : (20 : ℕ) ≠ 0)).comp tendsto_natCast_atTop_atTop
  have hsmall₀ := kappa_eventual_small_power M ha₀ hnlim
  have hsmallD := kappa_eventual_small_power Cd (by norm_num : (0 : ℝ) < 1 / 100) hnlim
  obtain ⟨K, hK⟩ := eventually_atTop.mp
    (hsmall₀.and (hsmallD.and ((tendsto_atTop.1 hnlim D).and (eventually_ge_atTop (2 : ℕ)))))
  refine ⟨ζ, a, θ, C, hζ, hζ', ha, hθ, hCR.trans_le hC,
    max K (max kR (max kU (max kO kJ))), ?_⟩
  intro k hk t ht
  obtain ⟨heSmall, hdSmall, hDn, hk₂⟩ := hK k (by omega)
  obtain ⟨hd, κ, hresp⟩ := hR k (by omega) t ht
  obtain ⟨_, hdw, hw, _, hmargin⟩ := hU' k (by omega) t ht
  let n : ℝ := (k : ℝ) ^ 20
  let W := scaleW μ n t
  let d := respShift μ k t
  let e := n ^ (-a₀)
  let p := n ^ (1 / 6 : ℝ)
  let m := respLayers ζ k
  let L := k ^ 19
  let q := deriv (slopeCost μ) t
  have hn : 1 ≤ n := one_le_pow₀ (by exact_mod_cast (show 1 ≤ k by omega))
  have hn₀ : 0 < n := zero_lt_one.trans_le hn
  have hW : 0 < W := (mul_pos hc (Real.rpow_pos_of_pos hn₀ _)).trans_le hw
  have hp : 1 ≤ p := Real.one_le_rpow hn (by norm_num)
  have he : 0 < e := Real.rpow_pos_of_pos hn₀ _
  have he₁ : e ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hn (neg_nonpos.mpr ha₀.le)
  have hpW : p ≤ (1 / c) * (e * W) := kappa_power_window hn ha₀max hc hw
  have hpW' : p ≤ (1 / c) * W :=
    hpW.trans (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hW.le he₁) (by positivity))
  have herr : n ^ (-θ) ≤ e := Real.rpow_le_rpow_of_exponent_le hn (by linarith only [ha₀θ])
  have hdW : (d : ℝ) ≤ W / 4 := by
    change (d : ℝ) ≤ Cd * n ^ (-(1 / 100 : ℝ)) * W at hdw
    exact (hdw.trans (mul_le_mul_of_nonneg_right hdSmall hW.le)).trans_eq (by ring)
  let s₀ : ℤ := ⌈e * W⌉
  obtain ⟨hs₀lo, hs₀p, hs₀hi⟩ := kappa_first_grid_point hW hp hpW heSmall
  obtain ⟨J, hlen, htop⟩ := kappa_grid hd hdW hs₀hi
  let s (j : ℕ) : ℤ := s₀ + (j : ℤ) * d
  have hs (j : ℕ) (hj : j ≤ J) : e * W ≤ (s j : ℝ) ∧ (s j : ℝ) ≤ W := by
    have hj' : (j : ℝ) ≤ J := by exact_mod_cast hj
    constructor
    · apply hs₀lo.trans
      dsimp [s]
      push_cast
      exact le_add_of_nonneg_right (by positivity)
    · dsimp [s]
      push_cast
      exact (add_le_add_right (mul_le_mul_of_nonneg_right hj' (Nat.cast_nonneg d)) _).trans htop
  have hm : 1 ≤ m := Nat.one_le_ceil_iff.mpr (div_pos (Real.rpow_pos_of_pos hn₀ _) (by positivity))
  have hm' : m < 2 * m := by omega
  have hL : 2 ≤ L := hk₂.trans (by
    dsimp [L]
    exact Nat.le_self_pow (by decide : 19 ≠ 0) k)
  have hN : 2 ≤ m * L := hL.trans (by simpa only [one_mul] using Nat.mul_le_mul_right L hm)
  have hq : respTilt μ k t 0 = q := by rw [respTilt, zero_div, add_zero]
  have ht' : |t| ≤ 5 / 4 := ht.trans (by norm_num)
  have hqmargin : |q| ≤ μ.val (pt2 0 1) - c :=
    (le_add_of_nonneg_right (one_div_nonneg.mpr (FPPLattice.Provider.scaleR_spec μ hn₀
    t).1.le)).trans hmargin
  have hF (i : ℤ) : ∀ᵐ ω ∂P, ⊥ < regFlat μ t q 0 (m * L : ℕ) i ω ∧
      regFlat μ t q 0 (m * L : ℕ) i ω < ⊤ :=
    (rough_regFlat_ae_attained F hU P hP μ hμ t q c hc hqmargin _ hN i).mono
      fun _ h => ⟨h.1, h.2.1⟩
  let G (i : ℤ) : ℝ :=
    (∫ ω, ((layeredProfile L m q ω 0).toReal - (layeredProfile L m q ω i).toReal) ^ 2 ∂P) / 2
  have hG₀ (i : ℤ) : 0 ≤ G i := div_nonneg (integral_nonneg (fun _ => sq_nonneg _)) (by norm_num)
  have hG (i : ℤ) (hi₀ : 0 ≤ (i : ℝ)) (hi : (i : ℝ) ≤ W) : G i ≤ U * ((i : ℝ) + p) := by
    exact response_coeff_bounds_of_useful_of_inputs_core_hG F hU P hP μ hμ ζ kR c hc kU kO CJ hCJ
      kJ hJ B hB hinc D hD K k hk t ht hDn hk₂ hmargin hn hn₀ hp hm hm' hL hN hq ht' hqmargin hF i
      hi₀ hi
  -- Moving the lower start from 0 to −d changes the separation from i to i+d.
  have hstep (j : ℕ) (hj : j < J) :
      |(G (s₀ + ((j + 1 : ℕ) : ℤ) * d) - G (s₀ + (j : ℤ) * d)) -
        (d : ℝ) * κ| ≤ d * (CR * n ^ (-θ)) := by
    let i := s j
    have hi := hs j hj.le
    have hi₀ : 0 ≤ (i : ℝ) := (mul_nonneg he.le hW.le).trans hi.1
    have hwindow (y : ℤ) (hy : y ∈ ({0} : Finset ℤ) ∪ {i}) :
        |(y : ℝ)| ≤ n ^ a * W := by
      simp only [Finset.mem_union, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl
      · simp only [Int.cast_zero, abs_zero]; positivity
      · exact (abs_of_nonneg hi₀).symm ▸ hi.2.trans
          (le_mul_of_one_le_left hW.le (Real.one_le_rpow hn ha.le))
    have hsep (y : ℤ) (hy : y ∈ ({0} : Finset ℤ)) (y' : ℤ) (hy' : y' ∈ ({i} : Finset ℤ)) :
        n ^ (-a) * W ≤ (y' : ℝ) - y := by
      rw [Finset.mem_singleton.mp hy, Finset.mem_singleton.mp hy', Int.cast_zero, sub_zero]
      exact (mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_exponent_le hn (neg_le_neg ha₀a)) hW.le).trans hi.1
    have hr := hresp m le_rfl hm' 0 (by norm_num) {0} {i} (Finset.singleton_nonempty _)
      (Finset.singleton_nonempty _) hwindow hsep (fun _ => 0) (fun _ => 0) (fun _ => 1)
      (by simp) ((LipschitzWith.const (1 : ℝ)).weaken zero_le_one)
    obtain ⟨_, _, _, _, _, _, hconstant⟩ := hO k (by omega) t ht m hm 0 (by norm_num) {0} {i}
      (Finset.singleton_nonempty _) (Finset.singleton_nonempty _) (fun _ => 0) (fun _ => 0)
    have hone := hconstant hd
    simp only [hq, kappa_singleton, zero_sub, sub_zero] at hone
    rw [kappa_stationarity F P hP (one_le_two.trans hL) q d i] at hone
    have heq : s₀ + ((j + 1 : ℕ) : ℤ) * (d : ℤ) = i + d := by dsimp [i, s]; ring
    simp only [hq, integral_const, probReal_univ, smul_eq_mul, mul_one] at hr
    rw [hone] at hr
    have hdpos : 0 < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
    rw [heq]
    change |G (i + d) - G i - (d : ℝ) * κ| ≤ _
    have hrewrite :
        ((∫ ω, ((layeredProfile L m q ω 0).toReal -
          (layeredProfile L m q ω (i + (d : ℤ))).toReal) ^ 2 ∂P) -
          (∫ ω, ((layeredProfile L m q ω 0).toReal -
            (layeredProfile L m q ω i).toReal) ^ 2 ∂P)) / (2 * (d : ℝ)) =
          (G (i + d) - G i) / d := by dsimp [G]; ring
    rw [hrewrite, div_sub' hdpos.ne', abs_div, abs_of_pos hdpos, div_le_iff₀ hdpos] at hr
    exact hr.trans_eq (mul_comm _ _)
  have htel := kappa_telescope G s₀ d J κ (CR * n ^ (-θ)) hstep
  let ℓ := (J : ℝ) * d
  have hℓ : 0 < ℓ := (half_pos hW).trans_le hlen
  have hGstart := hG (s 0) ((mul_nonneg he.le hW.le).trans (hs 0 (Nat.zero_le _)).1)
    (hs 0 (Nat.zero_le _)).2
  have hGend := hG (s J) ((mul_nonneg he.le hW.le).trans (hs J le_rfl).1) (hs J le_rfl).2
  have hstart : G s₀ ≤ U * (M * (e * W)) := by
    simpa only [s, Nat.cast_zero, zero_mul, add_zero] using
      hGstart.trans (mul_le_mul_of_nonneg_left (by simpa only [s, Nat.cast_zero, zero_mul, add_zero]
        using hs₀p) hU₀.le)
  have hend := kappa_grid_terminal hU₀.le hW.le hc hGend (hs J le_rfl).2 hpW'
  obtain ⟨hstart', hend'⟩ := kappa_grid_endpoint_bounds hU₀ hM he hℓ hlen hstart hend
  have herror : ℓ * (CR * n ^ (-θ)) ≤ ℓ * (CR * e) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left herr hCR.le) hℓ.le
  change |G (s J) - G s₀ - ℓ * κ| ≤ _ at htel
  obtain ⟨hlo, hhi⟩ := abs_le.mp htel
  refine ⟨hd, κ, ?_, ?_, ?_⟩
  · apply le_of_mul_le_mul_left _ hℓ
    change ℓ * (-(C * e)) ≤ ℓ * κ
    dsimp only [C]
    nlinarith only [hhi, hstart', hG₀ (s J), herror]
  · apply le_of_mul_le_mul_left _ hℓ
    have h := herror.trans (mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_right hCR.le he₁) hℓ.le)
    dsimp only [C]
    nlinarith only [hlo, hend', hG₀ s₀, h]
  · intro m' hmlo hmhi x hx IA IB hIA hIB hwin hsep fA fB φ hφ hLip
    exact (hresp m' hmlo hmhi x hx IA IB hIA hIB hwin hsep fA fB φ hφ hLip).trans
      (mul_le_mul_of_nonneg_right hC (Real.rpow_nonneg hn₀.le _))

theorem response_coeff_bounds_of_useful_of_inputs
    (h_response_formula_of_useful : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (_hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (_hP : IsIIDWeights P F) (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
    ∃ ζ a θ C : ℝ, 0 < ζ ∧ ζ < 1 / 100 ∧ 0 < a ∧ 0 < θ ∧ 0 < C ∧ ∃ k₀ : ℕ,
      ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 1 → 1 ≤ respShift μ k t ∧ ∃ κ : ℝ,
      ∀ m : ℕ, respLayers ζ k ≤ m → m < 2 * respLayers ζ k → ∀ x : ℝ, |x| ≤ 1 →
      ∀ IA IB : Finset ℤ, IA.Nonempty → IB.Nonempty →
      (∀ y ∈ IA ∪ IB, |(y : ℝ)| ≤ ((k : ℝ) ^ 20) ^ a * scaleW μ ((k : ℝ) ^ 20) t) →
      (∀ y ∈ IA, ∀ y' ∈ IB,
        ((k : ℝ) ^ 20) ^ (-a) * scaleW μ ((k : ℝ) ^ 20) t ≤ (y' : ℝ) - y) →
      ∀ fA fB : ℤ → ℝ, ∀ φ : ℝ → ℝ, (∀ c, |φ c| ≤ 1) → LipschitzWith 1 φ →
      |responseFunctional P (k ^ 19) m (respShift μ k t) (respTilt μ k t x)
          (scaleR μ ((k : ℝ) ^ 20) t) IA IB fA fB φ -
        κ * ∫ ω, φ ((groupValue (k ^ 19) m (respTilt μ k t x) IA fA 0 ω -
            groupValue (k ^ 19) m (respTilt μ k t x) IB fB 0 ω) /
              scaleR μ ((k : ℝ) ^ 20) t) ∂P| ≤
        C * ((k : ℝ) ^ 20) ^ (-θ))
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    ∃ ζ a θ C : ℝ, 0 < ζ ∧ ζ < 1 / 100 ∧ 0 < a ∧ 0 < θ ∧ 0 < C ∧ ∃ k₀ : ℕ,
      ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 1 → 1 ≤ respShift μ k t ∧ ∃ κ : ℝ,
      -(C * ((k : ℝ) ^ 20) ^ (-(min (min a θ) (1 / 200)))) ≤ κ ∧ κ ≤ C ∧
      ∀ m : ℕ, respLayers ζ k ≤ m → m < 2 * respLayers ζ k → ∀ x : ℝ, |x| ≤ 1 →
      ∀ IA IB : Finset ℤ, IA.Nonempty → IB.Nonempty →
      (∀ y ∈ IA ∪ IB, |(y : ℝ)| ≤ ((k : ℝ) ^ 20) ^ a * scaleW μ ((k : ℝ) ^ 20) t) →
      (∀ y ∈ IA, ∀ y' ∈ IB,
        ((k : ℝ) ^ 20) ^ (-a) * scaleW μ ((k : ℝ) ^ 20) t ≤ (y' : ℝ) - y) →
      ∀ fA fB : ℤ → ℝ, ∀ φ : ℝ → ℝ, (∀ c, |φ c| ≤ 1) → LipschitzWith 1 φ →
      |responseFunctional P (k ^ 19) m (respShift μ k t) (respTilt μ k t x)
          (scaleR μ ((k : ℝ) ^ 20) t) IA IB fA fB φ -
        κ * ∫ ω, φ ((groupValue (k ^ 19) m (respTilt μ k t x) IA fA 0 ω -
            groupValue (k ^ 19) m (respTilt μ k t x) IB fB 0 ω) /
              scaleR μ ((k : ℝ) ^ 20) t) ∂P| ≤
        C * ((k : ℝ) ^ 20) ^ (-θ) :=
  response_coeff_bounds_of_useful_of_inputs_core h_response_formula_of_useful F hU P hP μ hμ

end FPPCurvature
