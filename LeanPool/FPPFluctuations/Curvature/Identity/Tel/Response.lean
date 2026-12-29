/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import LeanPool.FPPFluctuations.Curvature.Identity.Defs.Sites
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.TimeConstant.IsTimeConstant
import LeanPool.FPPFluctuations.Curvature.Identity.Tel.Bounds
import LeanPool.FPPFluctuations.Curvature.Identity.Tel.Comparison
import LeanPool.FPPFluctuations.Curvature.Brownian.Crude.Group
import LeanPool.FPPFluctuations.Curvature.Brownian.Crude.Lag
import LeanPool.FPPFluctuations.Curvature.Profile.Cost.Radius
import LeanPool.FPPFluctuations.Lattice.Scale
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Model
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! The response telescoping estimate (Proposition i:tel, pl:3422–3439). -/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace FPPCurvature

open CurvatureVariance FPPLattice CurvatureVariance.Infra.FPP

private theorem tel_layer_widths {ζ : ℝ} (hζ' : ζ < 1 / 100)
    {k m : ℕ} (hk : 1 ≤ k) (hm : respLayers ζ k ≤ m) (hm' : m < 2 * respLayers ζ k) :
    1 ≤ m ∧ (m : ℝ) * (k : ℝ) ^ 19 ≤ 4 * ((k : ℝ) ^ 20) ^ 2 := by
  let n := (k : ℝ) ^ 20
  let l := (k : ℝ) ^ 19
  have hk' : 1 ≤ (k : ℝ) := by exact_mod_cast hk
  have hn : 1 ≤ n := one_le_pow₀ hk'
  have hl : 0 < l := pow_pos (zero_lt_one.trans_le hk') _
  have hln : l ≤ n := pow_le_pow_right₀ hk' (by norm_num)
  let x := n ^ (1 + ζ) / l
  have hx : 0 < x := by dsimp only [x]; positivity
  change ⌈x⌉₊ ≤ m at hm
  change m < 2 * ⌈x⌉₊ at hm'
  have hxhi : (m : ℝ) < 2 * (x + 1) :=
    (show (m : ℝ) < 2 * (⌈x⌉₊ : ℝ) by exact_mod_cast hm').trans
      (mul_lt_mul_of_pos_left (Nat.ceil_lt_add_one hx.le) (by norm_num))
  have hhigh : (m : ℝ) * l < 2 * (n ^ (1 + ζ) + l) := by
    have he : x * l = n ^ (1 + ζ) := div_mul_cancel₀ _ hl.ne'
    linarith only [mul_lt_mul_of_pos_right hxhi hl, he]
  have hnhi : n ^ (1 + ζ) ≤ n ^ 2 := by
    rw [← Real.rpow_ofNat]
    exact Real.rpow_le_rpow_of_exponent_le hn (by linarith only [hζ'])
  have hn₂ : n ≤ n ^ 2 := by nlinarith only [hn, mul_nonneg (sub_nonneg.mpr hn) (show 0 ≤
    n by positivity)]
  exact ⟨(Nat.one_le_ceil_iff.mpr hx).trans hm, by linarith only [hhigh, hnhi, hln.trans hn₂]⟩

private theorem tel_response_tail_sq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {A A' B : Ω → ℝ}
    (hA : Integrable A P) (hA' : Integrable A' P) (hB : Integrable B P)
    (hΔ : Measurable (A - B)) (hΔ' : Measurable (A' - B))
    (hmean : ∫ ω, A' ω - B ω ∂P = ∫ ω, A ω - B ω ∂P)
    (hiA : Integrable (fun ω => A ω ^ 2) P) (hiA' : Integrable (fun ω => A' ω ^ 2) P)
    (hiB : Integrable (fun ω => B ω ^ 2) P) {M : ℝ}
    (hmA : ∫ ω, A ω ^ 2 ∂P ≤ M ^ 2) (hmA' : ∫ ω, A' ω ^ 2 ∂P ≤ M ^ 2)
    (hmB : ∫ ω, B ω ^ 2 ∂P ≤ M ^ 2) {b : ℝ} (hb : 0 < b) :
    (∫ c in {c | b < |c|}, |(∫ ω, min (A ω) (B ω + c) ∂P) -
      ∫ ω, min (A' ω) (B ω + c) ∂P|) ≤ 16 * M ^ 2 := by
  rw [integral_sub hA' hB, integral_sub hA hB, sub_left_inj] at hmean
  have hdiff {U : Ω → ℝ} (hiU : Integrable (fun ω => U ω ^ 2) P)
      (hmU : ∫ ω, U ω ^ 2 ∂P ≤ M ^ 2) (hU : Measurable (U - B)) :
      Integrable (fun ω => (U ω - B ω) ^ 2) P ∧ ∫ ω, (U ω - B ω) ^ 2 ∂P ≤ 4 * M ^ 2 := by
    have hdom := (hiU.add hiB).const_mul 2
    have hle (ω : Ω) : (U ω - B ω) ^ 2 ≤ 2 * (U ω ^ 2 + B ω ^ 2) := by
      nlinarith only [sq_nonneg (U ω + B ω)]
    have hi : Integrable (fun ω => (U ω - B ω) ^ 2) P :=
      hdom.mono' (hU.pow_const (2 : ℕ)).aestronglyMeasurable
        (ae_of_all _ fun ω => by rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hle ω)
    refine ⟨hi, (integral_mono hi hdom hle).trans ?_⟩
    rw [integral_const_mul, integral_add' hiU hiB]
    linarith only [hmU, hmB]
  obtain ⟨hΔ₂, hΔB⟩ := hdiff hiA hmA hΔ
  obtain ⟨hΔ'₂, hΔ'B⟩ := hdiff hiA' hmA' hΔ'
  have h := (crude_integral_abs_lag_tail hA hA' hB hmean hΔ hΔ' hΔ₂ hΔ'₂ (r := 2)
    le_rfl hb (by simpa only [Real.rpow_two, sq_abs] using hΔ₂)
    (by simpa only [Real.rpow_two, sq_abs] using hΔ'₂)).2
  simp only [sub_self, Real.rpow_zero, mul_one, Real.rpow_two, sq_abs] at h
  exact h.trans (by linarith only [hΔB, hΔ'B])

private theorem tel_lag_scale (μ : PtNorm 1) {K : ℝ}
    (hscale : ∀ t : ℝ, |t| ≤ 1 → scaleR μ 1 t ≤ K)
    {k : ℕ} (hk : 1 ≤ k) (hkK : 2 * K < (k : ℝ)) (t x : ℝ) (ht : |t| ≤ 1) (hx : |x| ≤ 1) :
    let n := (k : ℝ) ^ 20
    let d := respShift μ k t
    let C := (respTilt μ k t x - deriv (slopeCost μ) t) * (d : ℝ)
    |C| < n ^ 4 / 2 ∧ C ^ 2 ≤ (d : ℝ) ^ 2 / scaleW μ n t := by
  dsimp only
  let n := (k : ℝ) ^ 20
  let l := (k : ℝ) ^ 19
  let Q := scaleR μ n t
  let d := (respShift μ k t : ℝ)
  have hk' : 1 ≤ (k : ℝ) := by exact_mod_cast hk
  have hn : 1 ≤ n := one_le_pow₀ hk'
  have hl : 0 < l := pow_pos (zero_lt_one.trans_le hk') _
  have hln : l ≤ n := pow_le_pow_right₀ hk' (by norm_num)
  have hQ : 0 < Q := (FPPLattice.Provider.scaleR_spec μ (zero_lt_one.trans_le hn) t).1
  have hR : scaleR μ l t ≤ Q := scaleR_mono μ hl hln t
  have hdQ : d ≤ Q ^ 2 := (Nat.floor_le (sq_nonneg _)).trans
    (pow_le_pow_left₀ (FPPLattice.Provider.scaleR_spec μ hl t).1.le hR 2)
  have hd0 : 0 ≤ d := Nat.cast_nonneg _
  have he : respTilt μ k t x - deriv (slopeCost μ) t = x / Q := by
    simp only [respTilt, Q, n, add_sub_cancel_left]
  rw [he]
  change |x / Q * d| < n ^ 4 / 2 ∧ (x / Q * d) ^ 2 ≤ d ^ 2 / Q ^ 2
  have hC : |x / Q * d| ≤ Q := by
    rw [abs_mul, abs_div, abs_of_pos hQ, abs_of_nonneg hd0, div_mul_eq_mul_div]
    exact (div_le_iff₀ hQ).mpr
      ((mul_le_mul_of_nonneg_right hx hd0).trans (by simpa only [one_mul, pow_two] using hdQ))
  have hQn : Q ≤ K * n := by
    have h := scaleR_le_sqrt_mul μ zero_lt_one hn t
    rw [div_one] at h
    have hs : Real.sqrt n ≤ n := Real.sqrt_le_self_iff.mpr (Or.inr hn)
    exact h.trans ((mul_le_mul hs (hscale t ht)
      (FPPLattice.Provider.scaleR_spec μ zero_lt_one t).1.le (show 0 ≤ n by positivity)).trans_eq
        (mul_comm n K))
  have hkn : (k : ℝ) ≤ n := le_self_pow₀ hk' (by norm_num)
  have hn2 : n ^ 2 ≤ n ^ 4 := pow_le_pow_right₀ hn (by norm_num)
  have hlt : K * n < n ^ 2 / 2 := by
    have h := mul_lt_mul_of_pos_right (hkK.trans_le hkn) (zero_lt_one.trans_le hn)
    nlinarith only [h]
  refine ⟨hC.trans_lt (hQn.trans_lt (hlt.trans_le (div_le_div_of_nonneg_right hn2 (by norm_num)))),
    ?_⟩
  have hxx : x ^ 2 ≤ 1 := by
    simpa only [one_pow, sq_abs] using (pow_le_pow_left₀ (abs_nonneg x) hx 2)
  rw [mul_pow, div_pow]
  calc
    x ^ 2 / Q ^ 2 * d ^ 2 ≤ 1 / Q ^ 2 * d ^ 2 :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hxx (sq_nonneg _)) (sq_nonneg _)
    _ = _ := by ring

private theorem tel_positive_scales (μ : PtNorm 1) (t : ℝ) {k : ℕ} (hk : 2 ≤ k) :
    let n := (k : ℝ) ^ 20
    let L := k ^ 19
    1 ≤ k ∧ 0 < n ∧ 2 ≤ L ∧ 0 < scaleR μ n t ∧ 0 < n ^ 4 := by
  intro n L
  have hk₁ : 1 ≤ k := by omega
  have hn : 0 < n := pow_pos (by exact_mod_cast (by omega : 0 < k)) _
  exact ⟨hk₁, hn, hk.trans (Nat.le_self_pow (by decide) _),
    (FPPLattice.Provider.scaleR_spec μ hn t).1, pow_pos hn _⟩

private theorem tel_order_of_separation {n a Q : ℝ} (hn : 0 < n) (hQ : 0 < Q) {y w : ℤ}
    (hsep : n ^ (-a) * Q ^ 2 ≤ (w : ℝ) - y) : y < w := by
  have hpos := mul_pos (Real.rpow_pos_of_pos hn (-a)) (pow_pos hQ 2)
  exact_mod_cast (sub_pos.mp (hpos.trans_le hsep))

private theorem tel_integrable_of_sq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {A : Ω → ℝ} (hm : Measurable A)
    (hi : Integrable (fun ω => A ω ^ 2) P) : Integrable A P :=
  crude_integrable_of_rpow hm (by norm_num : (1 : ℝ) ≤ 2)
    (by simpa only [Real.rpow_two, sq_abs] using hi)

private theorem tel_tail_uniform_bound {k kt : ℕ} {D T M m tail : ℝ}
    (hk : 0 < k) (hD : 0 < D) (hT : 0 ≤ T) (hM : 0 ≤ M) (hm : 0 ≤ m)
    (hmwidth : m ≤ 4 * ((k : ℝ) ^ 20) ^ 2)
    (hlate : kt ≤ k → tail ≤ T * ((k : ℝ) ^ 20) ^ (-D))
    (hearly : k < kt → tail ≤ 16 * (M * m) ^ 2) :
    let n := (k : ℝ) ^ 20
    let N := ((max 1 kt : ℕ) : ℝ) ^ 20
    tail ≤ (T + 256 * M ^ 2 * N ^ (D + 4)) * n ^ (-D) := by
  intro n N
  have hn : 0 < n := pow_pos (by exact_mod_cast hk) _
  by_cases hkt : kt ≤ k
  · exact (hlate hkt).trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right (by dsimp [N]; positivity)) (Real.rpow_nonneg hn.le _))
  · have hmN : (M * m) ^ 2 ≤ (M * (4 * n ^ 2)) ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg hM hm) (mul_le_mul_of_nonneg_left hmwidth hM) 2
    have hnN : n ≤ N := pow_le_pow_left₀ (Nat.cast_nonneg k)
      (by exact_mod_cast (show k ≤ max 1 kt by omega)) 20
    have hpow : n ^ (D + 4) ≤ N ^ (D + 4) := Real.rpow_le_rpow hn.le hnN (by positivity)
    have hn4 : n ^ 4 = n ^ (D + 4) * n ^ (-D) := by
      rw [← Real.rpow_add hn, show D + 4 + -D = 4 by ring, Real.rpow_ofNat]
    calc
      tail ≤ 16 * (M * m) ^ 2 := hearly (by omega)
      _ ≤ 16 * (M * (4 * n ^ 2)) ^ 2 := mul_le_mul_of_nonneg_left hmN (by norm_num)
      _ = 256 * M ^ 2 * n ^ 4 := by ring
      _ ≤ _ := by
        rw [hn4, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right
          ((mul_le_mul_of_nonneg_left hpow (by positivity)).trans (le_add_of_nonneg_left hT))
          (Real.rpow_nonneg hn.le _)

private theorem tel_level_integrable {P : Measure (Config 1)} [IsProbabilityMeasure P]
    (μ : PtNorm 1) (t : ℝ) (L : ℕ) (pr : LayerProblem) (J : Cls)
    (hi : Integrable (fun ω => groupValue L pr.m pr.q (pr.grp J) (pr.price J) 0 ω ^ 2) P)
    (hLevel : ∀ᵐ ω ∂P, levelMin μ t L pr J ω =
      ((groupValue L pr.m pr.q (pr.grp J) (pr.price J) 0 ω -
        pr.m * L * dualSlopeCost μ (deriv (slopeCost μ) t) : ℝ) : EReal)) :
    Integrable (fun ω => (levelMin μ t L pr J ω).toReal) P := by
  have hg := tel_integrable_of_sq (measurable_groupValue L pr.m pr.q (pr.grp J) (pr.price J) 0) hi
  refine (hg.sub (integrable_const (pr.m * L * dualSlopeCost μ (deriv (slopeCost μ) t)))).congr ?_
  filter_upwards [hLevel] with ω hω
  change groupValue L pr.m pr.q (pr.grp J) (pr.price J) 0 ω -
    pr.m * L * dualSlopeCost μ (deriv (slopeCost μ) t) = (levelMin μ t L pr J ω).toReal
  rw [hω, EReal.toReal_coe]

private theorem tel_scaled_error {C d Q tail budget : ℝ} (hd : 1 ≤ d) (htail : 0 ≤ tail)
    (hC : C ^ 2 ≤ d ^ 2 / Q) (hbudget : tail ≤ budget) :
    (2 * C ^ 2 + tail) / d ≤ 2 * d / Q + budget := by
  have hd₀ := zero_lt_one.trans_le hd
  rw [add_div]
  apply add_le_add
  · exact (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hC (by norm_num)) hd₀.le).trans_eq (by
        rw [← mul_div_assoc, div_right_comm, pow_two, ← mul_assoc, mul_div_cancel_right₀ _ hd₀.ne'])
  · exact (div_le_self htail hd).trans hbudget

/-- Proposition i:tel. The response is the sum of expected layer increments up to
the terminal-cut and large-lag errors (pl:3422–3439). -/
theorem response_sub_sum_dStar_le_of_inputs
    (h_ae_levelMin_eq : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
    (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
    ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 1 → ∀ x : ℝ, |x| ≤ 1 → ∀ pr : LayerProblem,
      pr.q = respTilt μ k t x → 1 ≤ pr.m → (∀ J, (pr.grp J).Nonempty) →
      ∀ᵐ ω ∂P, (∀ (J : Cls) (i : ℕ), 1 ≤ i → i ≤ pr.m → ∀ y : ℤ,
          arrival μ t ((k ^ 19)) pr J ω i y ≠ ⊥ ∧ arrival μ t ((k ^ 19)) pr J ω i y ≠ ⊤) ∧
        (∀ i : ℕ, i ≤ pr.m → ∀ y : ℤ,
          continuation μ t ((k ^ 19)) pr ω i y ≠ ⊥ ∧ continuation μ t ((k ^ 19)) pr ω i y ≠ ⊤) ∧
        (∀ (J : Cls) (i : ℕ), i ≤ pr.m → levelMin μ t ((k ^ 19)) pr J ω =
          ⨅ y : ℤ, arrival μ t ((k ^ 19)) pr J ω i y + continuation μ t ((k ^ 19)) pr ω i y) ∧
        (∀ J : Cls, levelMin μ t ((k ^ 19)) pr J ω =
          ((groupValue (k ^ 19) pr.m pr.q (pr.grp J) (pr.price J) 0 ω -
            pr.m * (k ^ 19 : ℕ) * dualSlopeCost μ (deriv (slopeCost μ) t) : ℝ) : EReal)))
    (h_resp_units_of_useful : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (_hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (_hP : IsIIDWeights P F) (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 1 →
      1 ≤ respShift μ k t ∧
      (respShift μ k t : ℝ) ≤ C * ((k : ℝ) ^ 20) ^ (-(1 / 100 : ℝ)) * scaleW μ ((k : ℝ) ^ 20) t ∧
      c * ((k : ℝ) ^ 20) ^ (1 / 2 : ℝ) ≤ scaleW μ ((k : ℝ) ^ 20) t ∧
      scaleR μ ((k : ℝ) ^ 19) t ≤ C * ((k : ℝ) ^ 20) ^ (-(1 / 200 : ℝ)) * scaleR μ ((k : ℝ) ^ 20) t
      ∧
      |deriv (slopeCost μ) t| + 1 / scaleR μ ((k : ℝ) ^ 20) t ≤ μ.val (pt2 0 1) - c)
    (h_groupValue_crude_of_useful : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (_hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (_hP : IsIIDWeights P F) (μ : PtNorm 1) (_hμ : IsTimeConstant P μ)
    (ζ a : ℝ) (_hζ : 0 < ζ) (_hζ' : ζ < 1 / 100) (_ha : 0 < a),
    (∀ r : ℝ, 1 ≤ r → ∃ C : ℝ, 0 < C ∧ ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 1 →
      ∀ m : ℕ, respLayers ζ k ≤ m → m < 2 * respLayers ζ k → ∀ x : ℝ, |x| ≤ 1 →
      ∀ I : Finset ℤ, I.Nonempty →
      (∀ y ∈ I, |(y : ℝ)| ≤ ((k : ℝ) ^ 20) ^ a * scaleW μ ((k : ℝ) ^ 20) t) →
      ∀ f : ℤ → ℝ, (∀ y ∈ I, 0 ≤ f y) → (∃ y ∈ I, f y = 0) → ∀ s : ℤ, s = 0 ∨ s = respShift μ k t →
        Integrable (fun ω => |groupValue (k ^ 19) m (respTilt μ k t x) I f s ω| ^ r) P ∧
        ∫ ω, |groupValue (k ^ 19) m (respTilt μ k t x) I f s ω| ^ r ∂P ≤
          (C * ((m : ℝ) * (k : ℝ) ^ 19)) ^ r) ∧
    (∀ D : ℝ, 0 < D → ∃ C : ℝ, 0 < C ∧ ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 1 →
      ∀ m : ℕ, respLayers ζ k ≤ m → m < 2 * respLayers ζ k → ∀ x : ℝ, |x| ≤ 1 →
      ∀ IA IB : Finset ℤ, IA.Nonempty → IB.Nonempty →
      (∀ y ∈ IA ∪ IB, |(y : ℝ)| ≤ ((k : ℝ) ^ 20) ^ a * scaleW μ ((k : ℝ) ^ 20) t) →
      ∀ fA fB : ℤ → ℝ, (∀ y ∈ IA, 0 ≤ fA y) → (∃ y ∈ IA, fA y = 0) →
      (∀ y ∈ IB, 0 ≤ fB y) → (∃ y ∈ IB, fB y = 0) →
      let q := respTilt μ k t x
      let L := k ^ 19
      IntegrableOn (fun c => |(∫ ω, min (groupValue L m q IA fA 0 ω) (groupValue L m q IB fB 0 ω +
      c) ∂P) -
          (∫ ω, min (groupValue L m q IA fA (respShift μ k t) ω) (groupValue L m q IB fB 0 ω + c)
          ∂P)|) {c | ((k : ℝ) ^ 20) ^ (4 : ℝ) / 2 < |c|} ∧
      ∫ c in {c | ((k : ℝ) ^ 20) ^ (4 : ℝ) / 2 < |c|},
          |(∫ ω, min (groupValue L m q IA fA 0 ω) (groupValue L m q IB fB 0 ω + c) ∂P) -
            (∫ ω, min (groupValue L m q IA fA (respShift μ k t) ω) (groupValue L m q IB fB 0 ω + c)
            ∂P)| ≤
        C * ((k : ℝ) ^ 20) ^ (-D)))
    (h_responseFunctional_one_of_useful : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (_hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (_hP : IsIIDWeights P F) (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
    ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 1 → ∀ m : ℕ, 1 ≤ m → ∀ x : ℝ, |x| ≤ 1 →
      ∀ IA IB : Finset ℤ, IA.Nonempty → IB.Nonempty → ∀ fA fB : ℤ → ℝ,
      let q := respTilt μ k t x
      let L := k ^ 19
      let d := respShift μ k t
      let Δ := fun ω => groupValue L m q IA fA 0 ω - groupValue L m q IB fB 0 ω
      let Δd := fun ω => groupValue L m q IA fA d ω - groupValue L m q IB fB 0 ω
      Integrable (fun c => (∫ ω, min (groupValue L m q IA fA 0 ω) (groupValue L m q IB fB 0 ω + c)
      ∂P) -
          (∫ ω, min (groupValue L m q IA fA d ω) (groupValue L m q IB fB 0 ω + c) ∂P)) ∧
      Integrable (fun ω => Δ ω ^ 2) P ∧ Integrable (fun ω => Δd ω ^ 2) P ∧
      ∫ ω, Δd ω ∂P = ∫ ω, Δ ω ∂P ∧
      (∀ c : ℝ, 0 ≤ c →
        (∫ ω, min (groupValue L m q IA fA 0 ω) (groupValue L m q IB fB 0 ω + c) ∂P) -
          (∫ ω, min (groupValue L m q IA fA d ω) (groupValue L m q IB fB 0 ω + c) ∂P) =
        ∫ ω, (max (Δd ω - c) 0 - max (Δ ω - c) 0) ∂P) ∧
      (∀ c : ℝ, c < 0 →
        (∫ ω, min (groupValue L m q IA fA 0 ω) (groupValue L m q IB fB 0 ω + c) ∂P) -
          (∫ ω, min (groupValue L m q IA fA d ω) (groupValue L m q IB fB 0 ω + c) ∂P) =
        ∫ ω, (max (c - Δd ω) 0 - max (c - Δ ω) 0) ∂P) ∧
      (1 ≤ d → responseFunctional P L m d q (scaleR μ ((k : ℝ) ^ 20) t) IA IB fA fB (fun _ => 1) =
        ((∫ ω, Δd ω ^ 2 ∂P) - ∫ ω, Δ ω ^ 2 ∂P) / (2 * d)))
    (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) (h₀ : ℝ) (hh₀ : 0 < h₀) (hh₀' : h₀ < 1 / 10000) :
    ∃ C : ℝ, 0 < C ∧ ∃ k₀ : ℕ, ∀ D : ℝ, 0 < D → ∃ CD : ℝ, 0 < CD ∧
    ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 1 → ∀ x : ℝ, |x| ≤ 1 → ∀ pr : LayerProblem,
      pr.q = respTilt μ k t x →
      respLayers (h₀ / 100) k ≤ pr.m → pr.m < 2 * respLayers (h₀ / 100) k →
      (∀ J, (pr.grp J).Nonempty) →
      (∀ J, ∀ y ∈ pr.grp J, |(y : ℝ)| ≤ ((k : ℝ) ^ 20) ^ (h₀ / 20000) * scaleW μ ((k : ℝ) ^ 20) t) →
      (∀ y ∈ pr.grp .A, ∀ y' ∈ pr.grp .B,
        ((k : ℝ) ^ 20) ^ (-(h₀ / 20000)) * scaleW μ ((k : ℝ) ^ 20) t ≤ (y' : ℝ) - y) →
      (∀ J, ∀ y ∈ pr.grp J, 0 ≤ pr.price J y) → (∀ J, ∃ y ∈ pr.grp J, pr.price J y = 0) →
      ∀ φ : ℝ → ℝ, (∀ c, |φ c| ≤ 1) → LipschitzWith 1 φ →
      1 ≤ respShift μ k t ∧
      (∀ i ∈ Finset.range pr.m, Integrable (fun ω => ∫ b in (-(((k : ℝ) ^ 20) ^ 4))..(((k : ℝ) ^ 20)
      ^ 4),
          φ ((b - (pr.q - deriv (slopeCost μ) t) * respShift μ k t) / scaleR μ ((k : ℝ) ^ 20) t) *
            dStar μ t ((k ^ 19)) (respShift μ k t) (k ^ 20) pr ω i b) (sampleLaw F)) ∧
      |responseFunctional P (k ^ 19) pr.m (respShift μ k t) pr.q (scaleR μ ((k : ℝ) ^ 20) t) (pr.grp
      .A) (pr.grp .B)
          (pr.price .A) (pr.price .B) φ -
        (1 / (respShift μ k t : ℝ)) * ∑ i ∈ Finset.range pr.m,
          ∫ ω, (∫ b in (-(((k : ℝ) ^ 20) ^ 4))..(((k : ℝ) ^ 20) ^ 4),
            φ ((b - (pr.q - deriv (slopeCost μ) t) * respShift μ k t) / scaleR μ ((k : ℝ) ^ 20) t) *
              dStar μ t ((k ^ 19)) (respShift μ k t) (k ^ 20) pr ω i b) ∂sampleLaw F| ≤
        C * respShift μ k t / scaleW μ ((k : ℝ) ^ 20) t + CD * ((k : ℝ) ^ 20) ^ (-D) := by
  let ζ := h₀ / 100
  let a := h₀ / 20000
  have hζ : 0 < ζ := by dsimp only [ζ]; positivity
  have hζ' : ζ < 1 / 100 := by dsimp only [ζ]; linarith only [hh₀']
  have ha : 0 < a := by dsimp only [a]; positivity
  obtain ⟨rF, hrF, hF⟩ := hU.exp_moment
  have hiF := integrable_coe_of_exp hrF hF
  obtain ⟨ku, hu⟩ := h_ae_levelMin_eq F hU P hP μ hμ
  obtain ⟨_, _, _, _, kd, hd⟩ := h_resp_units_of_useful F hU P hP μ hμ
  obtain ⟨kr, hr⟩ := h_responseFunctional_one_of_useful F hU P hP μ hμ
  obtain ⟨K, _, hK'⟩ := profileCost_scaleR_one_upper μ
  obtain ⟨ks, hks⟩ := exists_nat_gt (2 * K)
  obtain ⟨hMom, hTail⟩ := h_groupValue_crude_of_useful F hU P hP μ hμ ζ a hζ hζ' ha
  obtain ⟨M, hM, km, hMoment⟩ := hMom 2 (by norm_num)
  refine ⟨2, by norm_num, 2 + ku + kd + kr + ks + km, fun D hD => ?_⟩
  obtain ⟨T, hT, kt, hTail⟩ := hTail D hD
  let N := ((max 1 kt : ℕ) : ℝ) ^ 20
  let CD := T + 256 * M ^ 2 * N ^ (D + 4)
  have hCD : 0 < CD := add_pos_of_pos_of_nonneg hT (by dsimp only [N]; positivity)
  refine ⟨CD, hCD, ?_⟩
  intro k hk t ht x hx pr hq hlo hhi hgrp hsize hsep hprice hzero φ hφ hLip
  let n := (k : ℝ) ^ 20
  let L := k ^ 19
  let d := respShift μ k t
  let Q := scaleR μ n t
  let C := (pr.q - deriv (slopeCost μ) t) * (d : ℝ)
  let R := n ^ 4
  let A := groupValue L pr.m pr.q (pr.grp .A) (pr.price .A) 0
  let A' := groupValue L pr.m pr.q (pr.grp .A) (pr.price .A) d
  let B := groupValue L pr.m pr.q (pr.grp .B) (pr.price .B) 0
  let V (c : ℝ) := (∫ ω, min (A ω) (B ω + c) ∂P) - ∫ ω, min (A' ω) (B ω + c) ∂P
  obtain ⟨hk₁, hn₀, hL, hQ, hR⟩ := tel_positive_scales μ t (show 2 ≤ k by omega)
  have hd₁ : 1 ≤ d := (hd k (by omega) t ht).1
  have hmwidth := tel_layer_widths hζ' hk₁ hlo hhi
  have hm := hmwidth.1
  have hsp (y : ℤ) (hy : y ∈ pr.grp .A) (w : ℤ) (hw : w ∈ pr.grp .B) : y < w :=
    tel_order_of_separation (Q := Q) hn₀ hQ (hsep y hy w hw)
  have hkS : 2 * K < (k : ℝ) := hks.trans_le (by exact_mod_cast (show ks ≤ k by omega))
  obtain ⟨hC, hCsq⟩ := tel_lag_scale μ (fun u hu => hK' u (hu.trans (by norm_num)))
    hk₁ hkS t x ht hx
  rw [← hq] at hC hCsq
  have hMS (J : Cls) (s : ℤ) (hs : s = 0 ∨ s = d) :
      Integrable (fun ω => groupValue L pr.m pr.q (pr.grp J) (pr.price J) s ω ^ 2) P ∧
        ∫ ω, groupValue L pr.m pr.q (pr.grp J) (pr.price J) s ω ^ 2 ∂P ≤
          (M * ((pr.m : ℝ) * (k : ℝ) ^ 19)) ^ 2 := by
    simpa only [← hq, Real.rpow_two, sq_abs] using
      hMoment k (by omega) t ht pr.m hlo hhi x hx (pr.grp J) (hgrp J) (hsize J)
        (pr.price J) (hprice J) (hzero J) s hs
  have hmA := hMS .A 0 (Or.inl rfl)
  have hmA' := hMS .A d (Or.inr rfl)
  have hmB := hMS .B 0 (Or.inl rfl)
  have hmAg : Measurable A := measurable_groupValue L pr.m pr.q (pr.grp .A) (pr.price .A) 0
  have hmA'g : Measurable A' := measurable_groupValue L pr.m pr.q (pr.grp .A) (pr.price .A) d
  have hmBg : Measurable B := measurable_groupValue L pr.m pr.q (pr.grp .B) (pr.price .B) 0
  have hA := tel_integrable_of_sq hmAg hmA.1
  have hA' := tel_integrable_of_sq hmA'g hmA'.1
  have hB := tel_integrable_of_sq hmBg hmB.1
  have hLag := hr k (by omega) t ht pr.m hm x hx (pr.grp .A) (pr.grp .B)
    (hgrp .A) (hgrp .B) (pr.price .A) (pr.price .B)
  dsimp only at hLag
  rw [← hq] at hLag
  have hV : Integrable V := hLag.1
  let tail := ∫ c in {c | R / 2 < |c|}, |V c|
  have htail : tail ≤ CD * n ^ (-D) := by
    refine tel_tail_uniform_bound (kt := kt) (by omega) hD hT.le hM.le
      (by positivity) hmwidth.2 ?_ (fun _ => tel_response_tail_sq hA hA' hB (hmAg.sub hmBg)
        (hmA'g.sub hmBg) hLag.2.2.2.1 hmA.1 hmA'.1 hmB.1 hmA.2 hmA'.2 hmB.2 (by positivity))
    intro hkt
    have hsize' (y : ℤ) (hy : y ∈ pr.grp .A ∪ pr.grp .B) :=
      (Finset.mem_union.mp hy).elim (hsize .A y) (hsize .B y)
    simpa only [← hq, Real.rpow_ofNat] using
      (hTail k hkt t ht pr.m hlo hhi x hx (pr.grp .A) (pr.grp .B) (hgrp .A) (hgrp .B) hsize'
        (pr.price .A) (pr.price .B) (hprice .A) (hzero .A) (hprice .B) (hzero .B)).2
  have h := hu k (by omega) t ht x hx pr hq hm hgrp
  have hArr := h.mono fun ω hω => fun J => hω.1 J pr.m hm le_rfl
  have hCont (i : ℕ) (hi : i ≤ pr.m) :
      ∀ᵐ ω ∂P, ∀ y, continuation μ t L pr ω i y ≠ ⊥ :=
    h.mono fun ω hω y => (hω.2.1 i hi y).1
  have hLevel := h.mono fun ω hω => hω.2.2.2
  have hFin : ∀ᵐ ω ∂P, ∀ J, ∃ r : ℝ, levelMin μ t L pr J ω = (r : EReal) :=
    hLevel.mono fun ω hω J => ⟨_, hω J⟩
  have hILevel (J : Cls) := tel_level_integrable μ t L pr J (hMS J 0 (Or.inl rfl)).1
    (hLevel.mono fun ω hω => hω J)
  have hDom (i : ℕ) (hi : i ≤ pr.m) :
      ∃ G : Config 1 → ℝ, Integrable G P ∧ ∀ᵐ ω ∂P, ∀ b, |b| ≤ R →
        |(dispMin μ t L d pr ω i b).toReal| ≤ G ω := by
    obtain ⟨G, hG, hGi⟩ := tel_dispMin_dominated F P hP hiF μ t hL d pr (hgrp .A) i R
      (h.mono fun ω hω J => hω.2.2.1 J i hi) hFin hILevel
    exact ⟨G, hG, hGi.mono fun ω hω b hb => (hω b hb).2.2⟩
  obtain ⟨hInt, hErr⟩ := tel_response_comparison F P hP μ t L d (k ^ 20) (by omega)
    hd₁ pr hm hgrp hsp Q R hR.le φ hLip.continuous.measurable hφ hArr hCont
      (h.mono fun ω hω J => hω.2.2.1 J pr.m le_rfl) hLevel hDom hC hA hA' hB hV
  exact ⟨hd₁, hInt, hErr.trans (tel_scaled_error (by exact_mod_cast hd₁)
    (integral_nonneg fun _ => abs_nonneg _) hCsq htail)⟩

end FPPCurvature
