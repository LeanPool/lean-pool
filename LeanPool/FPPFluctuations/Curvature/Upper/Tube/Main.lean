/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import LeanPool.FPPFluctuations.Curvature.Found.Useful.Defs
public import LeanPool.FPPFluctuations.Curvature.Upper.Record.Defs
public import LeanPool.FPPFluctuations.Curvature.Upper.Shape.Defs
public import LeanPool.FPPFluctuations.Lattice.CorChart.Defs
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Lattice.PassageTime
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.TimeConstant.IsTimeConstant
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
public import Mathlib.Algebra.Order.Round
public import Mathlib.Basic.Sign.Defs
import LeanPool.FPPFluctuations.Curvature.Upper.Local.ShortfallMoments
import LeanPool.FPPFluctuations.Curvature.Upper.Local.Visits
import LeanPool.FPPFluctuations.Curvature.Upper.Scales.Bounds
import LeanPool.FPPFluctuations.Curvature.Upper.Shape.Estimates
import LeanPool.FPPFluctuations.Lattice.Convex.Basic
import LeanPool.FPPFluctuations.Lattice.Symm
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! Geodesic confinement in the adapted chart at the unamplified scale (pl:1228–1243). -/

public section

namespace FPPCurvature

open MeasureTheory ProbabilityTheory Filter Set CurvatureVariance FPPLattice
open scoped NNReal ENNReal Topology

private theorem upper_tube_axis_pos (μ : PtNorm 1) : 0 < μ.val (pt2 0 1) := by
  refine lt_of_le_of_ne (apply_nonneg _ _) (Ne.symm ?_)
  intro h
  have hz := congrArg (fun z : Pt 1 => z.snd (0 : Fin 1)) (μ.property _ h)
  change (1 : ℝ) = 0 at hz
  exact one_ne_zero hz

private theorem upper_tube_orientation (μ : PtNorm 1)
    (hswap : ∀ a b : ℝ, μ.val (pt2 a b) = μ.val (pt2 b a))
    (hrefl : ∀ a b : ℝ, μ.val (pt2 a b) = μ.val (pt2 a (-b)))
    {t u : ℝ} (ht : |t| ≤ 1) (hu : 0 < u) (σ : ℤ)
    (hσ : (σ = 0 ∧ |symmSecant μ t u| ≤ 7 / 8 * μ.val (pt2 0 1)) ∨
      (7 / 8 * μ.val (pt2 0 1) < |symmSecant μ t u| ∧ (σ : ℝ) = SignType.sign t)) :
    (σ = 0 ∨ σ = 1 ∨ σ = -1) ∧ 0 ≤ (σ : ℝ) * t ∧
      |upperForm μ t (symmSecant μ t u) (point (corVtx σ 0 1))| ≤
        corVertical μ σ - μ.val (pt2 0 1) / 8 := by
  rcases hσ with ⟨rfl, hp⟩ | ⟨hp, hsign⟩
  · have hpoint : point (corVtx 0 0 1) = pt2 0 1 := by
      apply WithLp.ofLp_injective
      apply Prod.ext
      · change ((0 - 0 * 1 : ℤ) : ℝ) = 0
        norm_num
      · apply PiLp.ext
        intro i
        change ((1 : ℤ) : ℝ) = 1
        exact Int.cast_one
    refine ⟨Or.inl rfl, by simp only [Int.cast_zero, zero_mul, le_refl], ?_⟩
    rw [corVertical, hpoint, upperForm]
    change |(slopeCost μ t - t * symmSecant μ t u) * 0 + symmSecant μ t u * 1| ≤ _
    rw [mul_zero, mul_one, zero_add]
    linarith only [hp]
  · obtain ⟨ht₀, hprod, hgap⟩ := abs_upperForm_tilt_le μ hswap hrefl t u ht hu hp σ hsign
    refine ⟨?_, hprod, hgap.trans ?_⟩
    · rcases ht₀.lt_or_gt with hneg | hpos
      · right
        right
        have hcast : (σ : ℝ) = -1 := by
          simpa only [sign_neg hneg, SignType.coe_neg_one] using hsign
        exact_mod_cast hcast
      · right
        left
        have hcast : (σ : ℝ) = 1 := by
          simpa only [sign_pos hpos, SignType.coe_one] using hsign
        exact_mod_cast hcast
    · linarith only [upper_tube_axis_pos μ]

private theorem upper_tube_adapted_r (σ : ℤ) (n t : ℝ) (q : Vertex 1) :
    upperAdaptedR σ n t q = (corColumn σ q : ℝ) / ((1 + σ * t) * n) := by
  rw [upperAdaptedR, corColumn, Int.cast_add, Int.cast_mul]

private theorem upper_tube_adapted_y (σ : ℤ) {n t w : ℝ} (hn : 0 < n)
    (q : Vertex 1) :
    upperAdaptedY σ n t w q =
      ((q.2 0 : ℝ) - t * corColumn σ q / (1 + σ * t)) / (w / (1 + σ * t)) := by
  rw [upperAdaptedY, upper_tube_adapted_r]
  congr 2
  field_simp [hn.ne']

private theorem upper_tube_endpoint_y (σ : ℤ) {n : ℕ} {t w : ℝ} (hn : 0 < (n : ℝ))
    (hΛ : 0 < 1 + (σ : ℝ) * t) (y : ℤ) :
    upperAdaptedY σ n t w (vtx n y) = ((y : ℝ) - n * t) / w := by
  rw [upper_tube_adapted_y σ hn, corColumn]
  change ((y : ℝ) - t * (((n : ℤ) + σ * y : ℤ) : ℝ) / (1 + σ * t)) /
    (w / (1 + σ * t)) = _
  rw [Int.cast_add, Int.cast_mul, Int.cast_natCast]
  rw [← div_div_div_cancel_right₀ hΛ.ne' ((y : ℝ) - n * t) w]
  congr 1
  apply (eq_div_iff hΛ.ne').2
  rw [sub_mul, div_mul_cancel₀ _ hΛ.ne']
  ring

private theorem upper_tube_endpoint_r_le (σ : ℤ) {n : ℕ} {t : ℝ}
    (hn : 1 ≤ (n : ℝ)) (hσ : |(σ : ℝ)| ≤ 1) (hΛ : 1 ≤ 1 + (σ : ℝ) * t)
    {y : ℤ} (hy : |(y : ℝ) - n * t| ≤ 1 / 2) :
    upperAdaptedR σ n t (vtx n y) ≤ 2 := by
  have hn₀ := zero_lt_one.trans_le hn
  have hΛ₀ := zero_lt_one.trans_le hΛ
  have hden : 1 ≤ (1 + (σ : ℝ) * t) * n := one_le_mul_of_one_le_of_one_le hΛ hn
  have herr : (σ : ℝ) * ((y : ℝ) - n * t) ≤ 1 / 2 := calc
    _ ≤ |(σ : ℝ) * ((y : ℝ) - n * t)| := le_abs_self _
    _ ≤ 1 / 2 := by
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) hσ).trans hy
  rw [upper_tube_adapted_r, div_le_iff₀ (mul_pos hΛ₀ hn₀), corColumn]
  change (((n : ℤ) + σ * y : ℤ) : ℝ) ≤ _
  rw [Int.cast_add, Int.cast_mul, Int.cast_natCast]
  nlinarith only [herr, hden]

private theorem upper_tube_reduced_cost_le (μ : PtNorm 1) (n : ℕ) {t p Q b cost K : ℝ}
    (hb : 0 < b) (hbQ : b ≤ Q) (hp : |p| ≤ μ.val (pt2 0 1)) {y : ℤ}
    (hy : |(y : ℝ) - n * t| ≤ 1 / 2) (hcost : cost - n * slopeCost μ t ≤ K * Q) :
    (cost - upperForm μ t p (point (vtx n y))) / Q ≤ K + μ.val (pt2 0 1) / (2 * b) := by
  have hcorr : -(p * ((y : ℝ) - n * t)) ≤ μ.val (pt2 0 1) * (1 / 2) :=
    (neg_le_abs _).trans (by
      rw [abs_mul]
      exact mul_le_mul hp hy (abs_nonneg _) (apply_nonneg _ _))
  have hden : 0 < 2 * b := by positivity
  have hscale := mul_le_mul_of_nonneg_left hbQ
    (div_nonneg (upper_tube_axis_pos μ).le hden.le)
  have heq : μ.val (pt2 0 1) / (2 * b) * b = μ.val (pt2 0 1) * (1 / 2) := by
    field_simp [hb.ne']
  rw [heq] at hscale
  apply (div_le_iff₀ (hb.trans_le hbQ)).2
  change cost - ((slopeCost μ t - t * p) * ((n : ℤ) : ℝ) + p * (y : ℝ)) ≤ _
  rw [Int.cast_natCast]
  linarith only [hcost, hcorr, hscale]

private theorem upper_tube_measure_cover {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {G E₁ E₂ : Set Ω}
    (h₁ : P E₁ ≤ ENNReal.ofReal (1 / 8)) (h₂ : P E₂ ≤ ENNReal.ofReal (1 / 8))
    (hcover : G ∪ (E₁ ∪ E₂) = univ) : (3 / 4 : ℝ≥0∞) ≤ P G := by
  have hsum : P (E₁ ∪ E₂) ≤ ENNReal.ofReal (1 / 4) := calc
    _ ≤ P E₁ + P E₂ := measure_union_le _ _
    _ ≤ ENNReal.ofReal (1 / 8) + ENNReal.ofReal (1 / 8) := add_le_add h₁ h₂
    _ = _ := by rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
  have htotal := (measure_union_le (μ := P) G (E₁ ∪ E₂)).trans (add_le_add_right hsum (P G))
  rw [hcover, measure_univ] at htotal
  rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_ofNat (n := 4),
    ← ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 4)]
  apply (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).mp
  calc
    ENNReal.ofReal (3 / 4) + ENNReal.ofReal (1 / 4) = 1 := by
      rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
      norm_num
    _ ≤ _ := htotal

/-- (u:tube), conditional on the rounded passage-time tail and the unamplified tail profile
from CB-UPPER. With probability at least three quarters, every geodesic visit between the
endpoint faces lies within a fixed multiple of the unamplified width. -/
theorem upper_tube_of_inputs
    (h_exists_upperTailProfile_of_useful :
      ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
        (_hF : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P
        F)
        (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (ρ : ℝ) (_hρ : 0 < ρ) (_hρ' : ρ < 1 / 2),
        ∃ D : ℝ, 0 < D ∧ ∀ n : ℕ, 1 ≤ n →
          UpperTailProfile P μ ρ D 1 (fun s => 1 * max 1 (((s : ℝ) / n) ^ ((1 - ρ) / 4))))
    (h_measure_abs_passageTime_round_sub_gt_le_envelopeB :
      ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hF : UsefulLaw F)
        (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
        (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (ρ : ℝ) (_hρ : 0 < ρ) (_hρ' : ρ < 1 / 2) (K : ℝ),
        ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, |t| ≤ K → ∀ n : ℕ, 1 ≤ n → ∀ x : ℝ, 1 ≤ x →
          P {ω | C * x ^ 2 * envelopeB μ ρ 1 n t <
              |(passageTime ω 0 (vtx n (round ((n : ℝ) * t))) : ℝ) - n * slopeCost μ t|} ≤
            ENNReal.ofReal (Real.exp (-x)))
    (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hF : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F) (μ : PtNorm 1)
    (hμ : IsTimeConstant P μ) (ρ : ℝ) (hρ : 0 < ρ) (hρ' : ρ < 1 / 3) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ t : ℝ, |t| ≤ 1 →
      ∀ σ : ℤ, ((σ = 0 ∧ |upperSecant μ ρ 1 n t| ≤ 7 / 8 * μ.val (pt2 0 1)) ∨
          (7 / 8 * μ.val (pt2 0 1) < |upperSecant μ ρ 1 n t| ∧ (σ : ℝ) = SignType.sign t)) →
      (3 / 4 : ℝ≥0∞) ≤ P {ω | ∀ (γ : (latticeGraph 1).Walk 0 (vtx n (round ((n : ℝ) * t)))),
        γ.IsPath → (walkCost ω γ : ℝ≥0∞) = (passageTime ω 0 (vtx n (round ((n : ℝ) * t))) : ℝ≥0∞) →
        ∀ q ∈ γ.support, 0 ≤ corColumn σ q →
          corColumn σ q ≤ n + σ * round ((n : ℝ) * t) →
          |(q.2 0 : ℝ) - t * corColumn σ q / (1 + σ * t)| ≤ C₀ * upperWidth μ ρ 1 n t} := by
  have hρhalf : ρ < 1 / 2 := hρ'.trans (by norm_num)
  obtain ⟨D, hD, hprofile⟩ :=
    h_exists_upperTailProfile_of_useful F hF P hP μ hμ ρ hρ hρhalf
  obtain ⟨C, hC, htail⟩ :=
    h_measure_abs_passageTime_round_sub_gt_le_envelopeB F hF P hP μ hμ ρ hρ hρhalf 1
  obtain ⟨b, M, hb, hM, hscales⟩ := scWidth_envelopeB_bounds μ hρ hρhalf 1
  let m := μ.val (pt2 0 1)
  have hm : 0 < m := upper_tube_axis_pos μ
  obtain ⟨c, hc, hmoment⟩ := upper_local_moments_uniform F hF P hP μ hμ ρ hρ hρhalf
    D 1 (M ^ 2) b (m / 8) hD le_rfl (sq_pos_of_pos hM) hb (by positivity)
  -- The coercivity constant is uniform in the endpoint penalty.
  let ε := c / 4
  have hε : 0 < ε := by positivity
  have hgap : ε < c := by dsimp only [ε]; linarith only [hc]
  obtain ⟨Cshort, n₁, hshort⟩ := hmoment 2 ε (by norm_num) hε 1
  let A := (1 / 2 : ℝ) / (b * b)
  let K := C * 8 ^ 2 + m / (2 * b)
  let J := 8 * (max Cshort 0 + 1)
  let L := (K + 2 * (c + ε) * A + 2 * J) / (2 * (c - ε))
  have hA : 0 < A := by dsimp only [A]; positivity
  have hJ : 0 < J := by dsimp only [J]; positivity
  have hK : 0 < K := by dsimp only [K]; positivity
  have hL : 0 < L := by
    dsimp only [L]
    exact div_pos (by positivity) (mul_pos (by norm_num) (sub_pos.mpr hgap))
  refine ⟨L, hL, max n₁ 1, ?_⟩
  intro n hn t ht σ hσ
  have hn₁ := (le_max_left n₁ 1).trans hn
  have hn1 := (le_max_right n₁ 1).trans hn
  have hnR : 1 ≤ (n : ℝ) := by exact_mod_cast hn1
  have hn₀ := zero_lt_one.trans_le hnR
  let Q := envelopeB μ ρ 1 n t
  let w := upperWidth μ ρ 1 n t
  let p := upperSecant μ ρ 1 n t
  obtain ⟨_, hbQw, hwR, hRQ, hbQn, hQn⟩ := hscales t ht n hn1
  have hbw : b * Q ≤ w := hbQw
  have hwQ : w ≤ Q ^ 2 := hwR.trans hRQ
  have hbQ : b ≤ Q :=
    (le_mul_of_one_le_right hb.le (Real.one_le_rpow hnR hρ.le)).trans hbQn
  have hQ := hb.trans_le hbQ
  have hbb : b * b ≤ w := (mul_le_mul_of_nonneg_left hbQ hb.le).trans hbw
  have hw := (mul_pos hb hb).trans_le hbb
  have hwn : w ≤ M ^ 2 * n := calc
    _ ≤ Q ^ 2 := hwQ
    _ ≤ (M * Real.sqrt n) ^ 2 := pow_le_pow_left₀ hQ.le hQn 2
    _ = _ := by rw [mul_pow, Real.sq_sqrt hn₀.le]
  have hp : |p| ≤ m :=
    (le_add_of_nonneg_right (div_nonneg (secondDiff_nonneg μ t (w / n))
      (div_pos hw hn₀).le)).trans (abs_symmSecant_add_secondDiff_div_le μ t _ (div_pos hw hn₀))
  obtain ⟨hσcases, hσt, hstrict⟩ := upper_tube_orientation μ (timeConstant_swap F P hP μ hμ)
    (timeConstant_refl F P hP μ hμ) ht (div_pos hw hn₀) σ hσ
  have hΛ : 1 ≤ 1 + (σ : ℝ) * t := le_add_of_nonneg_right hσt
  have hΛ₀ := zero_lt_one.trans_le hΛ
  have hσabs : |(σ : ℝ)| ≤ 1 := by
    rcases hσcases with rfl | rfl | rfl <;> norm_num
  -- The rounded endpoint has transverse error at most half a lattice spacing.
  let y := round ((n : ℝ) * t)
  let v := vtx n y
  have hy : |(y : ℝ) - n * t| ≤ 1 / 2 := by
    rw [abs_sub_comm]
    exact abs_sub_round _
  have hvY : |upperAdaptedY σ n t w v| ≤ A := by
    rw [upper_tube_endpoint_y σ hn₀ hΛ₀, abs_div, abs_of_pos hw]
    exact (div_le_div_of_nonneg_right hy hw.le).trans
      (div_le_div_of_nonneg_left (by norm_num) (mul_pos hb hb) hbb)
  have hvR := upper_tube_endpoint_r_le σ hnR hσabs hΛ hy
  have hshort₁ : ∫⁻ ω, upperLocalShortfall μ σ n t Q w p c ε 2 0 ω ∂P ≤ ENNReal.ofReal Cshort := by
    simpa only [pow_one] using
      hshort n 1 1 t σ hn₁ le_rfl le_rfl le_rfl ht hσcases hσt (hprofile n hn1)
        (by simpa only [one_pow, one_mul] using hwQ) hbw hwn hstrict 0
  let Ecost : Set (Config 1) := {ω | C * 8 ^ 2 * Q <
    |(passageTime ω 0 v : ℝ) - n * slopeCost μ t|}
  have hexp : Real.exp (-8) ≤ 1 / 8 := by
    rw [Real.exp_neg, one_div, inv_le_inv₀ (Real.exp_pos _) (by norm_num : 0 < (8 : ℝ))]
    linarith only [Real.add_one_le_exp (8 : ℝ)]
  have hEcost : P Ecost ≤ ENNReal.ofReal (1 / 8) :=
    (htail t ht n hn1 8 (by norm_num)).trans (ENNReal.ofReal_le_ofReal hexp)
  let Eleave : Set (Config 1) := {ω | ∃ u v' : Vertex 1,
    |upperAdaptedY σ n t w (u - 0)| ≤ A ∧ |upperAdaptedY σ n t w (v' - 0)| ≤ A ∧
    ∃ (γ : (latticeGraph 1).Walk u v') (q : Vertex 1),
      q ∈ γ.support ∧ -2 ≤ upperAdaptedR σ n t (u - 0) ∧
      upperAdaptedR σ n t (u - 0) ≤ upperAdaptedR σ n t (q - 0) ∧
      upperAdaptedR σ n t (q - 0) ≤ upperAdaptedR σ n t (v' - 0) ∧
      upperAdaptedR σ n t (v' - 0) ≤ 2 ∧
      ((walkCost ω γ : ℝ) - upperForm μ t p (point (v' - u))) / Q ≤ K ∧
      L < |upperAdaptedY σ n t w (q - 0)|}
  have hEleave : P Eleave ≤ ENNReal.ofReal (1 / 8) := by
    refine (measure_upper_local_visit_gt_le μ σ n t Q w p c ε 2 0 P
      (A := A) (D := K) (J := J) hQ hc.le hε.le hgap hJ hshort₁).trans ?_
    have hJbound : Cshort ≤ (1 / 8 : ℝ) * J := by
      dsimp only [J]
      linarith only [le_max_left Cshort 0]
    rw [← ENNReal.ofReal_div_of_pos hJ]
    exact ENNReal.ofReal_le_ofReal ((div_le_iff₀ hJ).2 hJbound)
  -- A visit outside the tube requires a large endpoint cost or a large local shortfall.
  apply upper_tube_measure_cover P hEcost hEleave
  apply Set.eq_univ_of_forall
  intro ω
  by_cases hcost : ω ∈ Ecost
  · exact Or.inr (Or.inl hcost)
  by_cases hleave : ω ∈ Eleave
  · exact Or.inr (Or.inr hleave)
  refine Or.inl ?_
  intro γ _ hγ q hq hlo hhi
  by_contra! hfar
  have hcost' : (walkCost ω γ : ℝ) - n * slopeCost μ t ≤ C * 8 ^ 2 * Q := by
    have hγ' := ENNReal.coe_inj.mp hγ
    rw [hγ']
    exact (le_abs_self _).trans (le_of_not_gt hcost)
  have hred := upper_tube_reduced_cost_le μ n hb hbQ hp hy hcost'
  have hqR₀ : 0 ≤ upperAdaptedR σ n t q := by
    rw [upper_tube_adapted_r]
    exact div_nonneg (by exact_mod_cast hlo) (mul_pos hΛ₀ hn₀).le
  have hqRv : upperAdaptedR σ n t q ≤ upperAdaptedR σ n t v := by
    rw [upper_tube_adapted_r, upper_tube_adapted_r]
    apply div_le_div_of_nonneg_right _ (mul_pos hΛ₀ hn₀).le
    exact_mod_cast hhi
  have hfar' : L < |upperAdaptedY σ n t w q| := by
    rw [upper_tube_adapted_y σ hn₀, abs_div, abs_of_pos (div_pos hw hΛ₀)]
    apply (lt_div_iff₀ (div_pos hw hΛ₀)).2
    exact (mul_le_mul_of_nonneg_left ((div_le_iff₀ hΛ₀).2
      (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hΛ hw.le)) hL.le).trans_lt hfar
  have hzeroR : upperAdaptedR σ n t 0 = 0 := by
    simp [upperAdaptedR]
  have hzeroY : upperAdaptedY σ n t w 0 = 0 := by
    simp [upperAdaptedY, hzeroR]
  apply hleave
  refine ⟨0, v, ?_⟩
  simp only [sub_zero, hzeroR, hzeroY, abs_zero]
  exact ⟨hA.le, hvY, γ, q, hq, by norm_num, hqR₀, hqRv, hvR, hred, hfar'⟩

end FPPCurvature
