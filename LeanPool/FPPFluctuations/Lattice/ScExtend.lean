/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Probability.Distributions.SetBernoulli
public import LeanPool.FPPFluctuations.Lattice.ScCell.Defs
public import LeanPool.FPPFluctuations.Lattice.ScPair.Defs
public import LeanPool.FPPFluctuations.Lattice.ScTail.Defs
public import LeanPool.FPPFluctuations.Lattice.ScWidth.Defs
public import LeanPool.FPPFluctuations.Lattice.Convex.Defs
import LeanPool.FPPFluctuations.Lattice.ScCell.Connect
import LeanPool.FPPFluctuations.Lattice.ScCell.Rounded
import LeanPool.FPPFluctuations.Lattice.ScCell.Geometry
import LeanPool.FPPFluctuations.Lattice.ScCell.Estimate
import LeanPool.FPPFluctuations.Lattice.Convex.Basic
import LeanPool.FPPFluctuations.Lattice.ScWidth.Bounds
import LeanPool.FPPFluctuations.Lattice.ScWidth.Spec
import LeanPool.FPPFluctuations.Lattice.Convex.Secant
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Walks
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Uniform lower extension between lattice cells

Round the two exterior anchors in physical coordinates. The two upper
connector bounds and the lower bound between the anchors then control
all pairs in the product of the cells.
-/

public section

namespace FPPLattice

open CurvatureVariance MeasureTheory ProbabilityTheory Filter Set
open CurvatureVariance.Infra.FPP
open scoped NNReal ENNReal Topology

private theorem round_errors (n t w r y : ℝ) :
    |((scCellRound n t w (r, y)).1 : ℝ) - n * r| ≤ 1 / 2 ∧
    |((scCellRound n t w (r, y)).2 0 : ℝ) - (t * (n * r) + w * y)| ≤ 1 / 2 :=
  ⟨(abs_sub_comm _ _).trans_le (abs_sub_round _),
    (abs_sub_comm _ _).trans_le (abs_sub_round _)⟩

private theorem chartR_sub (n : ℝ) (p q : Vertex 1) :
    scCoordR n (p - q) = scCoordR n p - scCoordR n q := by
  simp only [scCoordR, Prod.fst_sub, Int.cast_sub, sub_div]

private theorem chartY_sub (t w : ℝ) (p q : Vertex 1) :
    scCoordY t w (p - q) = scCoordY t w p - scCoordY t w q := by
  simp only [scCoordY, Prod.fst_sub, Prod.snd_sub, Pi.sub_apply, Int.cast_sub]
  ring

private theorem chart_round {n t w r y : ℝ} (hn : 0 < n) (hw : 0 < w) (ht : |t| ≤ 2) :
    |scCoordR n (scCellRound n t w (r, y)) - r| ≤ (1 / 2) / n ∧
    |scCoordY t w (scCellRound n t w (r, y)) - y| ≤ (3 / 2) / w := by
  obtain ⟨hR, hY⟩ := round_errors n t w r y
  let p := scCellRound n t w (r, y)
  constructor
  · rw [scCoordR, div_sub' hn.ne', abs_div, abs_of_pos hn]
    exact div_le_div_of_nonneg_right hR hn.le
  · rw [scCoordY, div_sub' hw.ne', abs_div, abs_of_pos hw, div_le_div_iff_of_pos_right hw]
    change |(p.2 0 : ℝ) - t * p.1 - w * y| ≤ _
    rw [show (p.2 0 : ℝ) - t * p.1 - w * y =
        ((p.2 0 : ℝ) - (t * (n * r) + w * y)) - t * ((p.1 : ℝ) - n * r) by ring]
    exact (abs_sub _ _).trans (by
      rw [abs_mul]
      linarith only [hY, mul_le_mul ht hR (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 2)])

private theorem rounded_chord {n t w r₁ y₁ r₂ y₂ : ℝ} (ht : |t| ≤ 2) :
    let d := scCellRound n t w (r₂, y₂) - scCellRound n t w (r₁, y₁)
    |(d.1 : ℝ) - n * (r₂ - r₁)| ≤ 1 ∧ |(d.2 0 : ℝ) - t * d.1 - w * (y₂ - y₁)| ≤ 3 := by
  obtain ⟨h₁, h₂⟩ := round_errors n t w r₁ y₁
  obtain ⟨h₃, h₄⟩ := round_errors n t w r₂ y₂
  let p := scCellRound n t w (r₁, y₁)
  let q := scCellRound n t w (r₂, y₂)
  have hR : |((q.1 : ℝ) - n * r₂) - ((p.1 : ℝ) - n * r₁)| ≤ 1 :=
    (abs_sub _ _).trans (by linarith only [h₁, h₃])
  have hY : |((q.2 0 : ℝ) - (t * (n * r₂) + w * y₂)) -
      ((p.2 0 : ℝ) - (t * (n * r₁) + w * y₁))| ≤ 1 :=
    (abs_sub _ _).trans (by linarith only [h₂, h₄])
  simp only [Prod.fst_sub, Prod.snd_sub, Pi.sub_apply, Int.cast_sub]
  change |(q.1 : ℝ) - p.1 - n * (r₂ - r₁)| ≤ 1 ∧
    |(q.2 0 : ℝ) - p.2 0 - t * ((q.1 : ℝ) - p.1) - w * (y₂ - y₁)| ≤ 3
  constructor
  · convert hR using 2; ring
  · rw [show (q.2 0 : ℝ) - p.2 0 - t * ((q.1 : ℝ) - p.1) - w * (y₂ - y₁) =
      (((q.2 0 : ℝ) - (t * (n * r₂) + w * y₂)) -
        ((p.2 0 : ℝ) - (t * (n * r₁) + w * y₁))) -
        t * (((q.1 : ℝ) - n * r₂) - ((p.1 : ℝ) - n * r₁)) by ring]
    exact (abs_sub _ _).trans (by
      rw [abs_mul]
      linarith only [hY, mul_le_mul ht hR (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 2)])

private theorem thresholds {ρ c T : ℝ} (hρ : 0 < ρ) (hc : 0 < c) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → T ≤ (n : ℝ) ∧ T ≤ c * (c * (n : ℝ) ^ ρ) := by
  have hh : Tendsto (fun u : ℝ => c * (c * u ^ ρ)) atTop atTop :=
    (tendsto_rpow_atTop hρ).const_mul_atTop hc |>.const_mul_atTop hc
  obtain ⟨M, hM⟩ := eventually_atTop.1 (hh.eventually_ge_atTop T)
  obtain ⟨N, hN⟩ := exists_nat_ge (max M T)
  refine ⟨N, fun n hn => ?_⟩
  have hn' : (N : ℝ) ≤ n := by exact_mod_cast hn
  exact ⟨(le_max_right _ _).trans (hN.trans hn'), hM n ((le_max_left _ _).trans (hN.trans hn'))⟩

private theorem rpow_double {r e s : ℝ} (hr : 0 < r) (hs : 0 ≤ s)
    (hs' : s ≤ 2 * r) (he : 0 ≤ e) (he' : e ≤ 1) : s ^ e ≤ 2 * r ^ e := calc
  _ ≤ (2 * r) ^ e := Real.rpow_le_rpow hs hs' he
  _ = 2 ^ e * r ^ e := Real.mul_rpow (by norm_num) hr.le
  _ ≤ _ := mul_le_mul_of_nonneg_right
    (by simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) he')
    (Real.rpow_nonneg hr.le _)

private theorem pair_compare {ρ r s y : ℝ} (hρ : 0 < ρ) (hρ' : ρ < 1 / 2)
    (hr : 0 < r) (hs : 0 < s) (hs' : s ≤ 2 * r) :
    scPairWeight ρ s y ≤ 2 * scPairWeight ρ r y := by
  have htime : scTimeFactor ρ s ≤ 2 * scTimeFactor ρ r := by
    unfold scTimeFactor
    split_ifs with hs₁ hr₁ hr₁
    · exact rpow_double hr hs.le hs' hρ.le (by linarith only [hρ'])
    · exact (rpow_double hr hs.le hs' hρ.le (by linarith only [hρ'])).trans
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (le_of_not_ge hr₁)
          (by linarith only [hρ'])) (by norm_num))
    · exact (rpow_double hr hs.le hs' (by linarith only [hρ']) (by linarith only [hρ])).trans
        (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_ge hr hr₁ (by linarith only [hρ'])) (by norm_num))
    · exact rpow_double hr hs.le hs' (by linarith only [hρ']) (by linarith only [hρ])
  have hm : max 1 (s ^ ((1 - ρ) / 4)) ≤ 2 * max 1 (r ^ ((1 - ρ) / 4)) := by
    apply max_le
    · linarith only [le_max_left (1 : ℝ) (r ^ ((1 - ρ) / 4))]
    · exact (rpow_double hr hs.le hs' (by linarith only [hρ']) (by linarith only [hρ])).trans
        (mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num))
  unfold scPairWeight
  linarith only [htime, mul_le_mul_of_nonneg_right hm (Real.sqrt_nonneg |y|)]

private theorem rounding_factor {ρ n s z c Q : ℝ} (hρ : 0 < ρ) (hρ' : ρ < 1 / 2)
    (hn : 0 < n) (hs : 1 ≤ s) (hz : 1 ≤ z) (hc : 0 < c) (hQ : c * z ^ 2 * n ^ ρ ≤ Q) :
    z * max 1 ((s / n) ^ ((1 - ρ) / 4)) ≤ c⁻¹ * scTimeFactor ρ (s / n) * Q := by
  let r := s / n
  let α := (1 - ρ) / 4
  have hr : 0 < r := div_pos (zero_lt_one.trans_le hs) hn
  have hpow : r ^ ρ * max 1 (r ^ α) ≤ scTimeFactor ρ r := by
    unfold scTimeFactor
    split_ifs with h
    · rw [max_eq_left (Real.rpow_le_one hr.le h (by dsimp [α]; linarith only [hρ'])), mul_one]
    · have h' : 1 ≤ r := le_of_not_ge h
      rw [max_eq_right (Real.one_le_rpow h' (by dsimp [α]; linarith only [hρ'])),
        ← Real.rpow_add hr]
      exact Real.rpow_le_rpow_of_exponent_le h' (by dsimp [α]; linarith only [hρ'])
  have hmul : 1 ≤ n ^ ρ * r ^ ρ := by
    rw [← Real.mul_rpow hn.le hr.le, show n * r = s by dsimp [r]; field_simp]
    exact Real.one_le_rpow hs hρ.le
  have hQ' : z ≤ r ^ ρ * (c⁻¹ * Q) := calc
    z ≤ z ^ 2 := by nlinarith only [hz, mul_nonneg (sub_nonneg.mpr hz) (show 0 ≤ z by linarith)]
    _ ≤ z ^ 2 * (n ^ ρ * r ^ ρ) := le_mul_of_one_le_right (sq_nonneg _) hmul
    _ = r ^ ρ * (c⁻¹ * (c * z ^ 2 * n ^ ρ)) := by field_simp
    _ ≤ _ := by gcongr
  have hQpos : 0 < Q := (by positivity : 0 < c * z ^ 2 * n ^ ρ).trans_le hQ
  calc
    z * max 1 (r ^ α) ≤ (r ^ ρ * (c⁻¹ * Q)) * max 1 (r ^ α) :=
      mul_le_mul_of_nonneg_right hQ' (le_trans zero_le_one (le_max_left _ _))
    _ = c⁻¹ * Q * (r ^ ρ * max 1 (r ^ α)) := by ring
    _ ≤ c⁻¹ * Q * scTimeFactor ρ r := mul_le_mul_of_nonneg_left hpow (by positivity)
    _ = _ := by ring


private theorem chord_residual {s S k t τ : ℝ} (hS : |s - S| ≤ 1) (ht : |t| ≤ 2)
    (hτ : |τ| ≤ 5 / 2) (he : |k - t * s - (τ - t) * S| ≤ 3) : |k - s * τ| ≤ 15 / 2 := by
  have hdist : |τ - t| ≤ 9 / 2 := (abs_sub _ _).trans (by linarith only [ht, hτ])
  rw [show k - s * τ = (k - t * s - (τ - t) * S) - (s - S) * (τ - t) by ring]
  exact (abs_sub _ _).trans (by
    rw [abs_mul]
    linarith only [he, mul_le_mul hS hdist (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)])

private theorem shape_rounding (μ : PtNorm 1) {s S k t τ b : ℝ}
    (hs : 0 < s) (hS : |s - S| ≤ 1) (ht : |t| ≤ 2) (hτ : |τ| ≤ 5 / 2)
    (he : |k - t * s - (τ - t) * S| ≤ 3) (hb : |b| ≤ μ.val (pt2 0 1)) :
    S * (slopeCost μ τ - slopeCost μ t - b * (τ - t)) -
      15 * μ.val (pt2 0 1) ≤ s * slopeCost μ (k / s) -
        (s * slopeCost μ t + b * (k - t * s)) := by
  let L := μ.val (pt2 0 1)
  have hL : 0 ≤ L := apply_nonneg _ _
  have hdist : |τ - t| ≤ 9 / 2 := (abs_sub _ _).trans (by linarith only [ht, hτ])
  have he' := chord_residual hS ht hτ he
  -- Compare the perspectives at the two abscissae, using the same ideal slope.
  have hid : k / s - τ = (k - s * τ) / s := by field_simp
  have h1 := abs_slopeCost_sub_le μ (k / s) τ
  rw [hid, abs_div, abs_of_pos hs] at h1
  have h1' : -(s * (slopeCost μ (k / s) - slopeCost μ τ)) ≤ (15 / 2) * L := calc
    _ ≤ s * |slopeCost μ (k / s) - slopeCost μ τ| := by
      rw [← mul_neg]
      exact mul_le_mul_of_nonneg_left (neg_le_abs _) hs.le
    _ ≤ s * (L * (|k - s * τ| / s)) := mul_le_mul_of_nonneg_left h1 hs.le
    _ = |k - s * τ| * L := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right he' hL
  have h2 : -((s - S) * (slopeCost μ τ - slopeCost μ t)) ≤ (9 / 2) * L := by
    calc
      _ ≤ |(s - S) * (slopeCost μ τ - slopeCost μ t)| := neg_le_abs _
      _ ≤ _ := by
        rw [abs_mul, mul_comm (9 / 2) L]
        simpa only [one_mul] using mul_le_mul hS
          ((abs_slopeCost_sub_le μ τ t).trans (mul_le_mul_of_nonneg_left hdist hL))
          (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)
  have h3 : b * (k - t * s - (τ - t) * S) ≤ 3 * L := calc
    _ ≤ |b * (k - t * s - (τ - t) * S)| := le_abs_self _
    _ ≤ _ := by rw [abs_mul, mul_comm 3 L]; exact mul_le_mul hb he (abs_nonneg _) hL
  dsimp only [L] at h1' h2 h3
  linarith only [h1', h2, h3]

private theorem linear_triangle (μ : PtNorm 1) (t b : ℝ) (ω : Config 1)
    (p q r s : Vertex 1) :
    (passageTime ω p s : ℝ) - scLinear μ t b (s - p) ≤
      ((passageTime ω p q : ℝ) - scLinear μ t b (q - p)) +
      ((passageTime ω q r : ℝ) - scLinear μ t b (r - q)) +
      ((passageTime ω s r : ℝ) + scLinear μ t b (r - s)) := by
  have h₁ : (passageTime ω p s : ℝ) ≤ (passageTime ω p r : ℝ) + (passageTime ω r s : ℝ) := by
    exact_mod_cast passageTime_triangle ω p r s
  have h₂ : (passageTime ω p r : ℝ) ≤ (passageTime ω p q : ℝ) + (passageTime ω q r : ℝ) := by
    exact_mod_cast passageTime_triangle ω p q r
  rw [passageTime_symm ω s r]
  simp only [scCell_linear_sub]
  linarith only [h₁, h₂]

private theorem measure_three {P : Measure (Config 1)} {E E₁ E₂ E₃ : Set (Config 1)}
    (h : E ⊆ E₁ ∪ E₂ ∪ E₃) :
    P E ≤ P E₁ + P E₂ + P E₃ :=
  (measure_mono h).trans ((measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl))

private theorem extension_rounding {n w θ a₀ a c₁ r : ℝ}
    (hnR : 0 < n) (hw : 0 < w) (hθ : 0 < θ) (ha₀ : 0 < a₀) (ha₀a : a₀ ≤ a)
    (hc₁ : 0 < c₁) (hr : c₁ * a ≤ r)
    (hnT : max (20 / (c₁ * a₀)) (2 / (θ * a₀)) ≤ n)
    (hwT : max (20 / (c₁ * a₀)) (2 / (θ * a₀)) ≤ w) :
    (1 / 2) / n ≤ θ * a ∧ (3 / 2) / w ≤ θ * a ∧ 20 ≤ n * r := by
  have hnθ : 2 / (θ * a₀) ≤ n := (le_max_right _ _).trans hnT
  have hwθ : 2 / (θ * a₀) ≤ w := (le_max_right _ _).trans hwT
  have hroundR : (1 / 2) / n ≤ θ * a := by
    apply (div_le_iff₀ hnR).2
    have hh := (div_le_iff₀ (mul_pos hθ ha₀)).1 hnθ
    linarith only [hh, mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left ha₀a hθ.le) hnR.le,
      show n * (θ * a₀) = θ * a₀ * n by ring,
      show n * (θ * a) = θ * a * n by ring]
  have hroundY : (3 / 2) / w ≤ θ * a := by
    apply (div_le_iff₀ hw).2
    have hh := (div_le_iff₀ (mul_pos hθ ha₀)).1 hwθ
    linarith only [hh, mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha₀a hθ.le) hw.le,
      show w * (θ * a₀) = θ * a₀ * w by ring]
  let S : ℝ := n * r
  have hS : 20 ≤ S := calc
    20 ≤ n * (c₁ * a₀) :=
      (div_le_iff₀ (mul_pos hc₁ ha₀)).1 ((le_max_left _ _).trans hnT)
    _ ≤ S := mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left ha₀a hc₁.le).trans hr) hnR.le
  exact ⟨hroundR, hroundY, hS⟩

private theorem extension_pair_error {ρ r n s y z c Q D B : ℝ}
    (hρ : 0 < ρ) (hρ' : ρ < 1 / 2) (hr₀ : 0 < r) (hn : 0 < n)
    (hratio : s / n ≤ 2 * r) (hsR₁ : 1 ≤ s) (hz : 1 ≤ z) (hc : 0 < c)
    (hQlow : c * z ^ 2 * n ^ ρ ≤ Q) (hQ : 0 < Q) (hD : 0 < D) (hB : 0 ≤ B) :
    D * B * (scPairWeight ρ (s / n) y * Q + z * max 1 ((s / n) ^ ((1 - ρ) / 4))) ≤
      (2 * D * (1 + c⁻¹)) * B * scPairWeight ρ r y * Q := by
  let M := 2 * D * (1 + c⁻¹)
  let W := scPairWeight ρ r y
  have hpairError :
      D * B * (scPairWeight ρ (s / n) y * Q + z * max 1 ((s / n) ^ ((1 - ρ) / 4))) ≤
        M * B * W * Q := by
    have hspos := zero_lt_one.trans_le hsR₁
    have hcomp := pair_compare (y := y) hρ hρ' hr₀ (div_pos hspos hn) hratio
    have hf := rounding_factor hρ hρ' hn hsR₁ hz hc hQlow
    have htime : scTimeFactor ρ (s / n) ≤ scPairWeight ρ (s / n) y := by
      unfold scPairWeight
      apply le_add_of_nonneg_right
      positivity
    have hf' : z * max 1 ((s / n) ^ ((1 - ρ) / 4)) ≤ c⁻¹ * (2 * W) * Q := calc
      _ ≤ _ := hf
      _ ≤ _ := by gcongr; exact htime.trans hcomp
    calc
      _ ≤ D * B * (2 * W * Q + c⁻¹ * (2 * W) * Q) :=
        mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_right hcomp hQ.le) hf')
          (mul_nonneg hD.le hB)
      _ = _ := by dsimp [M]; ring
  exact hpairError

/-- The conclusion of `extend_core`. -/
private abbrev ExtendCoreConclusion (P : Measure (Config 1)) (μ : PtNorm 1) (ρ : ℝ)
    (c₁ : ℝ) : Prop :=
    ∃ C θ₀ : ℝ, 0 < C ∧ 0 < θ₀ ∧ ∀ θ a₀ : ℝ, 0 < θ → θ ≤ θ₀ → 0 < a₀ → a₀ ≤ 1 →
      ∃ (n₁ : ℕ) (ε₁ : ℝ), 2 ≤ n₁ ∧ 0 < ε₁ ∧
        ∀ (n : ℕ) (A x t a : ℝ), n₁ ≤ n → a₀ ≤ a → a ≤ 1 → 1 ≤ A → 1 ≤ x → |t| ≤ 2 →
        ScRecordTail P μ ρ n A →
        let Q := envelopeB μ ρ (A * x) n t
        let w := scWidth μ n t Q
        w ≤ ε₁ * n →
        ∀ b : ℝ, (b = symmSecant μ t (w / n) ∨ ∀ j : ℝ, slopeCost μ t + b * (j - t) ≤
          slopeCost μ j) →
        ∀ (o : Vertex 1) (r₁ y₁ r₂ y₂ : ℝ),
          let r := r₂ - r₁ + 2 * a
          let y := y₂ - y₁
          let τ := t + w / n * (y / r)
          c₁ * a ≤ r → |τ| ≤ 5 / 2 →
          ∀ v : ℝ, 1 ≤ v →
          P {ω | ∃ q₁ q₂ : Vertex 1,
            |scCoordR n (q₁ - o) - r₁| ≤ θ * a ∧ |scCoordY t w (q₁ - o) - y₁| ≤ θ * a ∧
            |scCoordR n (q₂ - o) - r₂| ≤ θ * a ∧ |scCoordY t w (q₂ - o) - y₂| ≤ θ * a ∧
            ((passageTime ω q₁ q₂ : ℝ) - scLinear μ t b (q₂ - q₁)) / Q <
              r * ((slopeCost μ τ - slopeCost μ t - b * (τ - t)) / secondDiff μ t (w / n)) -
              C * θ * a - C * max (v / x) ((v / x) ^ 2) * (a ^ ρ + scPairWeight ρ r y) - C / Q} ≤
            ENNReal.ofReal (C * Real.exp (-v))

private theorem extend_core_core_part1 (P : Measure (Config (1 : ℕ))) (μ : PtNorm (1 : ℕ)) (ρ : ℝ)
    (hρ : (0 : ℝ) < ρ) (hρ' : ρ < (1 / 2 : ℝ)) (c₁ : ℝ) (_hc₁ : (0 : ℝ) < c₁) (K : ℝ)
    (hK : (0 : ℝ) < K) (D : ℝ) (hD : (0 : ℝ) < D)
    (hpair : ∀ (n : ℕ) (A x t : ℝ), (1 : ℕ) ≤ n → (1 : ℝ) ≤ A → (1 : ℝ) ≤ x → |t| ≤ (2 : ℝ) →
        ScRecordTail P μ ρ n A →
        have Q := envelopeB μ ρ (A * x) (↑n : ℝ) t;
        have w := scWidth μ (↑n : ℝ) t Q;
        ∀ (o : Vertex (1 : ℕ)) (s : ℕ) (k : ℤ) (y : ℝ), (1 : ℕ) ≤ s → |(↑k : ℝ)| ≤ (3 : ℝ) * (↑s :
        ℝ) → |(↑k : ℝ) - t * (↑s : ℝ) - w * y| ≤ (10 : ℝ) → ∀ (v : ℝ), (1 : ℝ) ≤ v → (P : Set
        (Config (1 : ℕ)) → ℝ≥0∞) {ω : Config (1 : ℕ) | D * max (v / x) ((v / x) ^ (2 : ℕ)) *
        (scPairWeight ρ ((↑s : ℝ) / (↑n : ℝ)) y * Q + A * x * max (1 : ℝ) (((↑s : ℝ) / (↑n : ℝ)) ^
        (((1 : ℝ) - ρ) / (4 : ℝ)))) < |(↑(passageTime ω o (o + vtx (↑s : ℤ) k)) : ℝ) - (↑s : ℝ) *
        slopeCost μ ((↑k : ℝ) / (↑s : ℝ))|} ≤ ENNReal.ofReal (Real.exp (-v))) (c : ℝ)
    (hc : (0 : ℝ) < c) :
    let L : ℝ := ((↑μ : Seminorm ℝ (Pt (1 : ℕ))) : Pt (1 : ℕ) → ℝ) (pt2 (0 : ℝ) (1 : ℝ))
    ∀ (_hL : (0 : ℝ) ≤ L),
    let M : ℝ := (2 : ℝ) * D * ((1 : ℝ) + c⁻¹)
    ∀ (_hM : (0 : ℝ) < M),
    let C : ℝ := (4 : ℝ) * K + M + (15 : ℝ) * L + (1 : ℝ)
    ∀ (_hCK : (4 : ℝ) * K ≤ C) (_hCM : M ≤ C) (_hCL : (15 : ℝ) * L ≤ C) (θ : ℝ) (a₀ : ℝ)
      (_hθ : (0 : ℝ) < θ) (_ha₀ : (0 : ℝ) < a₀) (N₀ : ℕ) (ε : ℝ) (_hN₀ : (2 : ℕ) ≤ N₀)
      (_hconn : ∀ (n : ℕ) (A x t a : ℝ), N₀ ≤ n → a₀ ≤ a → a ≤ (1 : ℝ) → (1 : ℝ) ≤ A → (1 : ℝ) ≤ x
          → |t| ≤ (2 : ℝ) → ScRecordTail P μ ρ n A → scWidth μ (↑n : ℝ) t (envelopeB μ ρ (A * x)
          (↑n : ℝ) t) ≤ ε * (↑n : ℝ) → ∀ (b : ℝ), (b = symmSecant μ t (scWidth μ (↑n : ℝ) t
          (envelopeB μ ρ (A * x) (↑n : ℝ) t) / (↑n : ℝ)) ∨ ∀ (s : ℝ), slopeCost μ t + b * (s - t)
          ≤ slopeCost μ s) → ∀ (o : Vertex (1 : ℕ)) (σ : ℝ), σ = (1 : ℝ) ∨ σ = (-1 : ℝ) → ∀ (v :
          ℝ), (1 : ℝ) ≤ v → (P : Set (Config (1 : ℕ)) → ℝ≥0∞) {ω : Config (1 : ℕ) | ∃ (q : Vertex
          (1 : ℕ)), |σ * scCoordR (↑n : ℝ) (q - o) - a| ≤ (2 : ℝ) * θ * a ∧ |σ * scCoordY t
          (scWidth μ (↑n : ℝ) t (envelopeB μ ρ (A * x) (↑n : ℝ) t)) (q - o)| ≤ (2 : ℝ) * θ * a ∧
          (K * ((2 : ℝ) * θ) * a + K * a ^ ρ * max (v / x) ((v / x) ^ (2 : ℕ))) * envelopeB μ ρ (A
          * x) (↑n : ℝ) t < (↑(passageTime ω o q) : ℝ) - σ * scLinear μ t b (q - o)} ≤
          ENNReal.ofReal (K * Real.exp (-v))) (N : ℕ) (n : ℕ) (A : ℝ) (x : ℝ) (t : ℝ) (a : ℝ)
      (_hn : max N₀ N ≤ n) (_ha₀a : a₀ ≤ a) (_ha₁ : a ≤ (1 : ℝ)) (_hA : (1 : ℝ) ≤ A)
      (_hx : (1 : ℝ) ≤ x) (_ht : |t| ≤ (2 : ℝ)) (_hreg : ScRecordTail P μ ρ n A),
    let Q : ℝ := envelopeB μ ρ (A * x) (↑n : ℝ) t
    let w : ℝ := scWidth μ (↑n : ℝ) t Q
    ∀ (_hwε : w ≤ ε * (↑n : ℝ)) (b : ℝ)
      (_hb : b = symmSecant μ t (w / (↑n : ℝ)) ∨ ∀ (j : ℝ), slopeCost μ t + b * (j - t) ≤ slopeCost
          μ j) (o : Vertex (1 : ℕ)) (r₁ : ℝ) (y₁ : ℝ) (r₂ : ℝ) (y₂ : ℝ),
    let r : ℝ := r₂ - r₁ + (2 : ℝ) * a
    let y : ℝ := y₂ - y₁
    let τ : ℝ := t + w / (↑n : ℝ) * (y / r)
    ∀ (_hr : c₁ * a ≤ r) (_hτ : |τ| ≤ (5 / 2 : ℝ)) (v : ℝ) (_hv : (1 : ℝ) ≤ v) (_hn₀ : N₀ ≤ n)
      (_hn₁ : (1 : ℕ) ≤ n) (_hnR : (0 : ℝ) < (↑n : ℝ)) (_ha : (0 : ℝ) < a) (_hr₀ : (0 : ℝ) < r),
    let z : ℝ := A * x
    ∀ (_hz : (1 : ℝ) ≤ z) (_hQlow : c * z ^ (2 : ℕ) * (↑n : ℝ) ^ ρ ≤ envelopeB μ ρ z (↑n : ℝ) t)
      (_hp : |symmSecant μ t (scWidth μ (↑n : ℝ) t (envelopeB μ ρ z (↑n : ℝ) t) / (↑n : ℝ))| +
          envelopeB μ ρ z (↑n : ℝ) t / scWidth μ (↑n : ℝ) t (envelopeB μ ρ z (↑n : ℝ) t) ≤ ((↑μ :
          Seminorm ℝ (Pt (1 : ℕ))) : Pt (1 : ℕ) → ℝ) (pt2 (0 : ℝ) (1 : ℝ))) (_hQ : (0 : ℝ) < Q)
      (_hw : (0 : ℝ) < scWidth μ (↑n : ℝ) t Q)
      (_heq : (↑n : ℝ) * secondDiff μ t (scWidth μ (↑n : ℝ) t Q / (↑n : ℝ)) = Q)
      (_hboundB : |b| ≤ L),
    let _S : ℝ := (↑n : ℝ) * r
    ∀ (_hroundR : (1 / 2 : ℝ) / (↑n : ℝ) ≤ θ * a)
      (_hroundY : (3 / 2 : ℝ) / scWidth μ (↑n : ℝ) t Q ≤ θ * a) (_hS : (20 : ℝ) ≤ (↑n : ℝ) * r),
    let p₁ : Vertex (1 : ℕ) := scCellRound (↑n : ℝ) t w (r₁ - a, y₁)
    let p₂ : Vertex (1 : ℕ) := scCellRound (↑n : ℝ) t w (r₂ + a, y₂)
    let d : Vertex (1 : ℕ) := p₂ - p₁
    let k : ℤ := d.2 (0 : Fin (1 : ℕ))
    let s : ℕ := d.1.toNat
    ∀ (_hR : |(↑s : ℝ) - (↑n : ℝ) * r| ≤ (1 : ℝ))
      (_hY : |(↑k : ℝ) - t * (↑s : ℝ) - w * y| ≤ (3 : ℝ)) (_hdR : (19 : ℝ) ≤ (↑s : ℝ))
      (_hsR : (↑s : ℝ) = (↑d.1 : ℝ)) (_hs₁ : (1 : ℕ) ≤ s) (_hsR₁ : (1 : ℝ) ≤ (↑s : ℝ))
      (_hspos : (0 : ℝ) < (↑s : ℝ)) (_hp₂ : o + p₁ + vtx (↑s : ℤ) k = o + p₂),
    (P : Set (Config (1 : ℕ)) → ℝ≥0∞) {ω : Config (1 : ℕ) | ∃ (q₁ : Vertex (1 : ℕ)) (q₂ : Vertex
        (1 : ℕ)), |scCoordR (↑n : ℝ) (q₁ - o) - r₁| ≤ θ * a ∧ |scCoordY t w (q₁ - o) - y₁| ≤ θ * a
        ∧ |scCoordR (↑n : ℝ) (q₂ - o) - r₂| ≤ θ * a ∧ |scCoordY t w (q₂ - o) - y₂| ≤ θ * a ∧
        ((↑(passageTime ω q₁ q₂) : ℝ) - scLinear μ t b (q₂ - q₁)) / Q < r * ((slopeCost μ τ -
        slopeCost μ t - b * (τ - t)) / secondDiff μ t (w / (↑n : ℝ))) - C * θ * a - C * max (v /
        x) ((v / x) ^ (2 : ℕ)) * (a ^ ρ + scPairWeight ρ r y) - C / Q} ≤ ENNReal.ofReal (C *
        Real.exp (-v)) := by
  intro L hL M hM C hCK hCM hCL θ a₀ hθ ha₀ N₀ ε hN₀ hconn N n A x t a hn ha₀a ha₁ hA hx ht hreg Q
    w hwε b hb o r₁ y₁ r₂ y₂ r y τ hr hτ v hv hn₀ hn₁ hnR ha hr₀ z hz hQlow hp hQ hw heq hboundB S
      hroundR hroundY hS p₁ p₂ d k s hR hY hdR hsR hs₁ hsR₁ hspos hp₂
  have hτS : (τ - t) * S = w * y := by dsimp [τ, S]; field_simp; ring
  have hsteep : |(k : ℝ)| ≤ 3 * s := calc
    _ ≤ |(k : ℝ) - (s : ℝ) * τ| + |(s : ℝ) * τ| := by
      simpa only [sub_add_cancel] using abs_add_le ((k : ℝ) - (s : ℝ) * τ) ((s : ℝ) * τ)
    _ ≤ _ := by
      have hdiff := chord_residual hR ht hτ (hτS.symm ▸ hY)
      rw [abs_mul, abs_of_pos hspos]
      linarith only [hdiff, mul_le_mul_of_nonneg_left hτ hspos.le, hdR]
  have hratio : (s : ℝ) / n ≤ 2 * r := by
    apply (div_le_iff₀ hnR).2
    have hh := (abs_le.mp hR).2
    linarith only [hh, hS, show 2 * r * n = 2 * (n * r) by ring]
  let B := max (v / x) ((v / x) ^ 2)
  have hB : 0 ≤ B := (sq_nonneg _).trans (le_max_right _ _)
  let W := scPairWeight ρ r y
  have hW : 0 ≤ W := by
    unfold W scPairWeight scTimeFactor
    split <;> positivity
  have hpairError := extension_pair_error (y := y) hρ hρ' hr₀ hnR hratio hsR₁ hz hc hQlow hQ hD hB
  let H := (K * (2 * θ) * a + K * a ^ ρ * B) * Q
  let connBad (p : Vertex 1) (σ : ℝ) : Set (Config 1) :=
    {ω | ∃ q : Vertex 1, |σ * scCoordR n (q - (o + p)) - a| ≤ 2 * θ * a ∧
      |σ * scCoordY t w (q - (o + p))| ≤ 2 * θ * a ∧
      H < (passageTime ω (o + p) q : ℝ) - σ * scLinear μ t b (q - (o + p))}
  let pairBad : Set (Config 1) :=
    {ω | D * B * (scPairWeight ρ ((s : ℝ) / n) y * Q + z * max 1 (((s : ℝ) / n) ^ ((1 - ρ) / 4))) <
      |(passageTime ω (o + p₁) (o + p₂) : ℝ) - s * slopeCost μ ((k : ℝ) / s)|}
  have hconn₁ : P (connBad p₁ 1) ≤ ENNReal.ofReal (K * Real.exp (-v)) :=
    hconn n A x t a hn₀ ha₀a ha₁ hA hx ht hreg hwε b hb (o + p₁) 1 (Or.inl rfl) v hv
  have hconn₂ : P (connBad p₂ (-1)) ≤ ENNReal.ofReal (K * Real.exp (-v)) :=
    hconn n A x t a hn₀ ha₀a ha₁ hA hx ht hreg hwε b hb (o + p₂) (-1) (Or.inr rfl) v hv
  have hpair₁ : P pairBad ≤ ENNReal.ofReal (Real.exp (-v)) := by
    have hh := hpair n A x t hn₁ hA hx ht hreg (o + p₁) s k y hs₁ hsteep
      (hY.trans (by norm_num)) v hv
    rw [hp₂] at hh
    exact hh
  have hcombine : P (connBad p₁ 1) + P (connBad p₂ (-1)) + P pairBad ≤
      ENNReal.ofReal (C * Real.exp (-v)) := calc
    _ ≤ ENNReal.ofReal (K * Real.exp (-v)) + ENNReal.ofReal (K * Real.exp (-v)) +
        ENNReal.ofReal (Real.exp (-v)) := add_le_add (add_le_add hconn₁ hconn₂) hpair₁
    _ ≤ _ := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      nlinarith only [mul_le_mul_of_nonneg_right
        (show 2 * K + 1 ≤ C by dsimp [C]; linarith only [hK, hM, hL]) (Real.exp_nonneg (-v))]
  refine (measure_three ?_).trans hcombine
  rintro ω ⟨q₁, q₂, hq₁R, hq₁Y, hq₂R, hq₂Y, hbad⟩
  apply by_contradiction
  intro hgood
  simp only [Set.mem_union, not_or] at hgood
  obtain ⟨hp₁R, hp₁Y⟩ := chart_round (r := r₁ - a) (y := y₁) hnR hw ht
  obtain ⟨hp₂R, hp₂Y⟩ := chart_round (r := r₂ + a) (y := y₂) hnR hw ht
  change |scCoordR n p₁ - (r₁ - a)| ≤ _ at hp₁R
  change |scCoordY t w p₁ - y₁| ≤ _ at hp₁Y
  change |scCoordR n p₂ - (r₂ + a)| ≤ _ at hp₂R
  change |scCoordY t w p₂ - y₂| ≤ _ at hp₂Y
  have aux (q p : Vertex 1) : q - (o + p) = (q - o) - p := by abel
  have hcost₁ : (passageTime ω (o + p₁) q₁ : ℝ) - scLinear μ t b (q₁ - (o + p₁)) ≤ H := by
    apply le_of_not_gt
    intro hlt
    apply hgood.1.1
    refine ⟨q₁, ?_, ?_, by simpa only [one_mul] using hlt⟩
    · rw [one_mul, aux, chartR_sub,
        show scCoordR n (q₁ - o) - scCoordR n p₁ - a =
          (scCoordR n (q₁ - o) - r₁) - (scCoordR n p₁ - (r₁ - a)) by ring]
      exact (abs_sub _ _).trans (by linarith only [hq₁R, hp₁R.trans hroundR])
    · rw [one_mul, aux, chartY_sub, ← sub_sub_sub_cancel_right _ _ y₁]
      exact (abs_sub _ _).trans (by linarith only [hq₁Y, hp₁Y.trans hroundY])
  have hcost₂ : (passageTime ω (o + p₂) q₂ : ℝ) + scLinear μ t b (q₂ - (o + p₂)) ≤ H := by
    apply le_of_not_gt
    intro hlt
    apply hgood.1.2
    refine ⟨q₂, ?_, ?_, by simpa only [neg_one_mul, sub_neg_eq_add] using hlt⟩
    · rw [neg_one_mul, aux, chartR_sub,
        show -(scCoordR n (q₂ - o) - scCoordR n p₂) - a =
          (scCoordR n p₂ - (r₂ + a)) - (scCoordR n (q₂ - o) - r₂) by ring]
      exact (abs_sub _ _).trans (by linarith only [hq₂R, hp₂R.trans hroundR])
    · rw [neg_one_mul, abs_neg, aux, chartY_sub, ← sub_sub_sub_cancel_right _ _ y₂]
      exact (abs_sub _ _).trans (by linarith only [hq₂Y, hp₂Y.trans hroundY])
  have hcostPair : (s : ℝ) * slopeCost μ ((k : ℝ) / s) -
      (passageTime ω (o + p₁) (o + p₂) : ℝ) ≤ M * B * W * Q := by
    have habs : |(passageTime ω (o + p₁) (o + p₂) : ℝ) - s * slopeCost μ ((k : ℝ) / s)| ≤
        D * B * (scPairWeight ρ ((s : ℝ) / n) y * Q +
          z * max 1 (((s : ℝ) / n) ^ ((1 - ρ) / 4))) := le_of_not_gt hgood.2
    have hneg := neg_le_abs ((passageTime ω (o + p₁) (o + p₂) : ℝ) -
      s * slopeCost μ ((k : ℝ) / s))
    rw [neg_sub] at hneg
    exact hneg.trans (habs.trans hpairError)
  have hlin : scLinear μ t b ((o + p₂) - (o + p₁)) =
      (s : ℝ) * slopeCost μ t + b * ((k : ℝ) - t * s) := by
    rw [show (o + p₂) - (o + p₁) = d by dsimp [d]; abel]
    unfold scLinear
    rw [hsR]
  have hshape := shape_rounding μ hspos hR ht hτ (hτS.symm ▸ hY) hboundB
  have htri := linear_triangle μ t b ω (o + p₁) q₁ q₂ (o + p₂)
  rw [hlin] at htri
  let E := slopeCost μ τ - slopeCost μ t - b * (τ - t)
  have hE : r * (E / secondDiff μ t (w / n)) = S * E / Q := by
    rw [show secondDiff μ t (w / n) = Q / n from
      (eq_div_iff hnR.ne').2 (by simpa only [mul_comm] using heq)]
    dsimp only [S]
    field_simp
  change ((passageTime ω q₁ q₂ : ℝ) - scLinear μ t b (q₂ - q₁)) / Q <
    r * (E / secondDiff μ t (w / n)) - C * θ * a - C * B * (a ^ ρ + W) - C / Q at hbad
  rw [hE] at hbad
  have hbad' := (div_lt_iff₀ hQ).1 hbad
  have heqBad : (S * E / Q - C * θ * a - C * B * (a ^ ρ + W) - C / Q) * Q =
      S * E - (C * θ * a * Q + C * B * a ^ ρ * Q + C * B * W * Q + C) := by field_simp; ring
  rw [heqBad] at hbad'
  have hsum : 2 * H + M * B * W * Q + 15 * L ≤
      C * θ * a * Q + C * B * a ^ ρ * Q + C * B * W * Q + C := by
    have hK' : 2 * K ≤ C := by linarith only [hCK, hK]
    have h₁ := mul_le_mul_of_nonneg_right hCK (show 0 ≤ θ * a * Q by positivity)
    have h₂ := mul_le_mul_of_nonneg_right hK' (show 0 ≤ B * a ^ ρ * Q by positivity)
    have h₃ := mul_le_mul_of_nonneg_right hCM (show 0 ≤ B * W * Q by positivity)
    dsimp only [H]
    linarith only [h₁, h₂, h₃, hCL]
  change S * E - 15 * L ≤ _ at hshape
  linarith only [hshape, htri, hcostPair, hcost₁, hcost₂, hbad', hsum]

/-- The proof of `extend_core`, stated with names for its long hypotheses and its conclusion. -/
private theorem extend_core_core (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hatom : F {minWeight F} < 1 / 2) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ) (ρ : ℝ) (hρ : 0 < ρ)
    (hρ' : ρ < 1 / 2) (c₁ : ℝ) (hc₁ : 0 < c₁) :
    ExtendCoreConclusion P μ ρ c₁ := by
  unfold ExtendCoreConclusion
  obtain ⟨K, θK, hK, hθK, hconnect⟩ := sc_connect_of_atom_lt_half F hexp hatom P hP μ hμ ρ hρ hρ'
  obtain ⟨D, hD, hpair⟩ := sc_rounded_pair_of_atom_lt_half F hexp hatom P hP μ hμ ρ hρ hρ'
  obtain ⟨c, hc, hwidth⟩ := scWidth_bounds μ hρ hρ'.le
  let L := μ.val (pt2 0 1)
  have hL : 0 ≤ L := apply_nonneg _ _
  let M := 2 * D * (1 + c⁻¹)
  have hM : 0 < M := by positivity
  let C := 4 * K + M + 15 * L + 1
  have hC : 0 < C := by dsimp [C]; positivity
  have hCK : 4 * K ≤ C := by dsimp [C]; linarith only [hM, hL]
  have hCM : M ≤ C := by dsimp [C]; linarith only [hK, hL]
  have hCL : 15 * L ≤ C := by dsimp [C]; linarith only [hK, hM]
  refine ⟨C, θK / 2, hC, by positivity, ?_⟩
  intro θ a₀ hθ hθ' ha₀ ha₀'
  obtain ⟨N₀, ε, hN₀, hε, hconn⟩ :=
    hconnect (2 * θ) a₀ (by positivity) (by linarith only [hθ']) ha₀ ha₀'
  let T := max (20 / (c₁ * a₀)) (2 / (θ * a₀))
  obtain ⟨N, hN⟩ := thresholds (T := T) hρ hc
  refine ⟨max N₀ N, ε, hN₀.trans (le_max_left _ _), hε, ?_⟩
  intro n A x t a hn ha₀a ha₁ hA hx ht hreg Q w hwε b hb o r₁ y₁ r₂ y₂ r y τ hr hτ v hv
  have hn₀ := (le_max_left N₀ N).trans hn
  have hn₁ : 1 ≤ n := by omega
  have hnR : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have ha := ha₀.trans_le ha₀a
  have hr₀ := (mul_pos hc₁ ha).trans_le hr
  let z := A * x
  have hz : 1 ≤ z := one_le_mul_of_one_le_of_one_le hA hx
  obtain ⟨hQlow, hwlow, _, hp⟩ := hwidth n z t hn₁ hz (ht.trans (by norm_num))
  have hz₀ := zero_lt_one.trans_le hz
  have hQ : 0 < Q := (by positivity : 0 < c * z ^ 2 * (n : ℝ) ^ ρ).trans_le hQlow
  obtain ⟨hw, heq⟩ := scWidth_spec μ hnR hQ t
  have hboundB : |b| ≤ L := by
    rcases hb with rfl | hsupp
    · linarith only [hp, div_pos hQ hw]
    · have hgap := abs_symmSecant_sub_le μ (div_pos hw hnR) hsupp
      rw [div_div_eq_mul_div, mul_comm _ (n : ℝ), heq] at hgap
      have htri := abs_sub (symmSecant μ t (w / n)) (symmSecant μ t (w / n) - b)
      rw [sub_sub_cancel] at htri
      linarith only [htri, hgap, hp]
  obtain ⟨hnT, hwT'⟩ := hN n ((le_max_right N₀ N).trans hn)
  have hwT : T ≤ w := calc
    T ≤ _ := hwT'
    _ ≤ c * Q := by
      apply mul_le_mul_of_nonneg_left _ hc.le
      refine le_trans ?_ hQlow
      have hz₂ : 1 ≤ z ^ 2 := one_le_pow₀ hz
      nlinarith only [mul_le_mul_of_nonneg_right hz₂
        (mul_nonneg hc.le (Real.rpow_nonneg hnR.le ρ))]
    _ ≤ w := hwlow
  let S : ℝ := n * r
  obtain ⟨hroundR, hroundY, hS⟩ := extension_rounding hnR hw hθ ha₀ ha₀a hc₁ hr hnT hwT
  let p₁ := scCellRound n t w (r₁ - a, y₁)
  let p₂ := scCellRound n t w (r₂ + a, y₂)
  let d := p₂ - p₁
  let k := d.2 0
  let s := d.1.toNat
  have hΔ : (r₂ + a) - (r₁ - a) = r := by dsimp [r]; ring
  obtain ⟨hR, hY⟩ := rounded_chord (n := n) (w := w) (r₁ := r₁ - a) (y₁ := y₁)
    (r₂ := r₂ + a) (y₂ := y₂) ht
  change |(d.1 : ℝ) - n * ((r₂ + a) - (r₁ - a))| ≤ 1 at hR
  change |(k : ℝ) - t * d.1 - w * y| ≤ 3 at hY
  rw [hΔ] at hR
  have hdR : 19 ≤ (d.1 : ℝ) := by linarith only [(abs_le.mp hR).1, hS]
  have hdZ : 1 ≤ d.1 := by exact_mod_cast (show 1 ≤ (d.1 : ℝ) by linarith only [hdR])
  have hsZ : (s : ℤ) = d.1 := Int.toNat_of_nonneg (by omega)
  have hsR : (s : ℝ) = d.1 := by exact_mod_cast hsZ
  have hs₁ : 1 ≤ s := by omega
  have hsR₁ : 1 ≤ (s : ℝ) := by exact_mod_cast hs₁
  have hspos := zero_lt_one.trans_le hsR₁
  have hp₂ : (o + p₁) + vtx s k = o + p₂ := by
    rw [hsZ, show vtx d.1 k = d from scCell_vtx_self d]
    dsimp only [d]
    abel
  rw [← hsR] at hR hY hdR
  exact extend_core_core_part1 P μ ρ hρ hρ' c₁ hc₁ K hK D hD hpair c hc hL hM hCK hCM hCL θ a₀ hθ
    ha₀ N₀ ε hN₀ hconn N n A x t a hn ha₀a ha₁ hA hx ht hreg hwε b hb o r₁ y₁ r₂ y₂ hr hτ v hv hn₀
    hn₁ hnR ha hr₀ hz hQlow hp hQ hw heq hboundB hroundR hroundY hS hR hY hdR hsR hs₁ hsR₁ hspos
    hp₂

private theorem extend_core (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hatom : F {minWeight F} < 1 / 2) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ) (ρ : ℝ) (hρ : 0 < ρ)
    (hρ' : ρ < 1 / 2) (c₁ : ℝ) (hc₁ : 0 < c₁) :
    ∃ C θ₀ : ℝ, 0 < C ∧ 0 < θ₀ ∧ ∀ θ a₀ : ℝ, 0 < θ → θ ≤ θ₀ → 0 < a₀ → a₀ ≤ 1 →
      ∃ (n₁ : ℕ) (ε₁ : ℝ), 2 ≤ n₁ ∧ 0 < ε₁ ∧
        ∀ (n : ℕ) (A x t a : ℝ), n₁ ≤ n → a₀ ≤ a → a ≤ 1 → 1 ≤ A → 1 ≤ x → |t| ≤ 2 →
        ScRecordTail P μ ρ n A →
        let Q := envelopeB μ ρ (A * x) n t
        let w := scWidth μ n t Q
        w ≤ ε₁ * n →
        ∀ b : ℝ, (b = symmSecant μ t (w / n) ∨ ∀ j : ℝ, slopeCost μ t + b * (j - t) ≤
          slopeCost μ j) →
        ∀ (o : Vertex 1) (r₁ y₁ r₂ y₂ : ℝ),
          let r := r₂ - r₁ + 2 * a
          let y := y₂ - y₁
          let τ := t + w / n * (y / r)
          c₁ * a ≤ r → |τ| ≤ 5 / 2 →
          ∀ v : ℝ, 1 ≤ v →
          P {ω | ∃ q₁ q₂ : Vertex 1,
            |scCoordR n (q₁ - o) - r₁| ≤ θ * a ∧ |scCoordY t w (q₁ - o) - y₁| ≤ θ * a ∧
            |scCoordR n (q₂ - o) - r₂| ≤ θ * a ∧ |scCoordY t w (q₂ - o) - y₂| ≤ θ * a ∧
            ((passageTime ω q₁ q₂ : ℝ) - scLinear μ t b (q₂ - q₁)) / Q <
              r * ((slopeCost μ τ - slopeCost μ t - b * (τ - t)) / secondDiff μ t (w / n)) -
              C * θ * a - C * max (v / x) ((v / x) ^ 2) * (a ^ ρ + scPairWeight ρ r y) - C / Q} ≤
            ENNReal.ofReal (C * Real.exp (-v)) :=
  extend_core_core F hexp hatom P hP μ hμ ρ hρ hρ' c₁ hc₁

/-- The uniform lower cell estimate after subtracting the symmetric secant. -/
theorem sc_extend_of_atom_lt_half (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hatom : F {minWeight F} < 1 / 2) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ) (ρ : ℝ) (hρ : 0 < ρ)
    (hρ' : ρ < 1 / 2) (c₁ : ℝ) (hc₁ : 0 < c₁) :
    ∃ C θ₀ : ℝ, 0 < C ∧ 0 < θ₀ ∧ ∀ θ a₀ : ℝ, 0 < θ → θ ≤ θ₀ → 0 < a₀ → a₀ ≤ 1 →
      ∃ (n₁ : ℕ) (ε₁ : ℝ), 2 ≤ n₁ ∧ 0 < ε₁ ∧ ∀ (n : ℕ) (A x t a : ℝ), n₁ ≤ n → a₀ ≤ a → a ≤ 1 → 1 ≤
        A → 1 ≤ x → |t| ≤ 2 →
        ScRecordTail P μ ρ n A →
        scWidth μ n t (envelopeB μ ρ (A * x) n t) ≤ ε₁ * n →
        ∀ (o : Vertex 1) (r₁ y₁ r₂ y₂ : ℝ), c₁ * a ≤ r₂ - r₁ + 2 * a →
          |t + scWidth μ n t (envelopeB μ ρ (A * x) n t) / n * ((y₂ - y₁) / (r₂ - r₁ + 2 * a))|
            ≤ 5 / 2 →
          ∀ v : ℝ, 1 ≤ v →
          P {ω | ∃ q₁ q₂ : Vertex 1,
              |scCoordR n (q₁ - o) - r₁| ≤ θ * a ∧
              |scCoordY t (scWidth μ n t (envelopeB μ ρ (A * x) n t)) (q₁ - o) - y₁| ≤ θ * a ∧
              |scCoordR n (q₂ - o) - r₂| ≤ θ * a ∧
              |scCoordY t (scWidth μ n t (envelopeB μ ρ (A * x) n t)) (q₂ - o) - y₂| ≤ θ * a ∧
              ((passageTime ω q₁ q₂ : ℝ) - scLinear μ t
                  (symmSecant μ t (scWidth μ n t (envelopeB μ ρ (A * x) n t) / n)) (q₂ - q₁)) /
                  envelopeB μ ρ (A * x) n t <
                (r₂ - r₁ + 2 * a) * reducedSlopeCost μ t
                    (scWidth μ n t (envelopeB μ ρ (A * x) n t) / n)
                    ((y₂ - y₁) / (r₂ - r₁ + 2 * a)) - C * θ * a -
                  C * max (v / x) ((v / x) ^ 2) *
                    (a ^ ρ + scPairWeight ρ (r₂ - r₁ + 2 * a) (y₂ - y₁)) -
                  C / envelopeB μ ρ (A * x) n t} ≤
            ENNReal.ofReal (C * Real.exp (-v)) := by
  obtain ⟨C, θ₀, hC, hθ₀, h⟩ := extend_core F hexp hatom P hP μ hμ ρ hρ hρ' c₁ hc₁
  refine ⟨C, θ₀, hC, hθ₀, ?_⟩
  intro θ a₀ hθ hθ' ha₀ ha₀'
  obtain ⟨n₁, ε₁, hn₁, hε₁, htail⟩ := h θ a₀ hθ hθ' ha₀ ha₀'
  refine ⟨n₁, ε₁, hn₁, hε₁, ?_⟩
  intro n A x t a hn ha ha' hA hx ht hreg hw o r₁ y₁ r₂ y₂ hr hτ v hv
  let Q := envelopeB μ ρ (A * x) n t
  let w := scWidth μ n t Q
  let p := symmSecant μ t (w / n)
  have he := htail n A x t a hn ha ha' hA hx ht hreg hw p (Or.inl rfl) o r₁ y₁ r₂ y₂ hr hτ v hv
  simpa only [reducedSlopeCost, add_sub_cancel_left] using he

/-- The uniform lower cell estimate after subtracting a supporting line. -/
theorem sc_extend_subgradient_of_atom_lt_half (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hatom : F {minWeight F} < 1 / 2) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ) (ρ : ℝ) (hρ : 0 < ρ)
    (hρ' : ρ < 1 / 2) (c₁ : ℝ) (hc₁ : 0 < c₁) :
    ∃ C θ₀ : ℝ, 0 < C ∧ 0 < θ₀ ∧ ∀ θ a₀ : ℝ, 0 < θ → θ ≤ θ₀ → 0 < a₀ → a₀ ≤ 1 →
      ∃ (n₁ : ℕ) (ε₁ : ℝ), 2 ≤ n₁ ∧ 0 < ε₁ ∧ ∀ (n : ℕ) (A x t a : ℝ), n₁ ≤ n → a₀ ≤ a → a ≤ 1 → 1 ≤
        A → 1 ≤ x → |t| ≤ 2 →
        ScRecordTail P μ ρ n A →
        scWidth μ n t (envelopeB μ ρ (A * x) n t) ≤ ε₁ * n →
        ∀ b : ℝ, (∀ s : ℝ, slopeCost μ t + b * (s - t) ≤ slopeCost μ s) →
        ∀ (o : Vertex 1) (r₁ y₁ r₂ y₂ : ℝ), c₁ * a ≤ r₂ - r₁ + 2 * a →
          |t + scWidth μ n t (envelopeB μ ρ (A * x) n t) / n * ((y₂ - y₁) / (r₂ - r₁ + 2 * a))|
            ≤ 5 / 2 →
          ∀ v : ℝ, 1 ≤ v →
          P {ω | ∃ q₁ q₂ : Vertex 1,
              |scCoordR n (q₁ - o) - r₁| ≤ θ * a ∧
              |scCoordY t (scWidth μ n t (envelopeB μ ρ (A * x) n t)) (q₁ - o) - y₁| ≤ θ * a ∧
              |scCoordR n (q₂ - o) - r₂| ≤ θ * a ∧
              |scCoordY t (scWidth μ n t (envelopeB μ ρ (A * x) n t)) (q₂ - o) - y₂| ≤ θ * a ∧
              ((passageTime ω q₁ q₂ : ℝ) - scLinear μ t b (q₂ - q₁)) / envelopeB μ ρ (A * x) n t <
                - C * θ * a - C * max (v / x) ((v / x) ^ 2) *
                    (a ^ ρ + scPairWeight ρ (r₂ - r₁ + 2 * a) (y₂ - y₁)) -
                  C / envelopeB μ ρ (A * x) n t} ≤
            ENNReal.ofReal (C * Real.exp (-v)) := by
  obtain ⟨C, θ₀, hC, hθ₀, h⟩ := extend_core F hexp hatom P hP μ hμ ρ hρ hρ' c₁ hc₁
  refine ⟨C, θ₀, hC, hθ₀, ?_⟩
  intro θ a₀ hθ hθ' ha₀ ha₀'
  obtain ⟨n₁, ε₁, hn₁, hε₁, htail⟩ := h θ a₀ hθ hθ' ha₀ ha₀'
  refine ⟨n₁, ε₁, hn₁, hε₁, ?_⟩
  intro n A x t a hn ha ha' hA hx ht hreg hw b hb o r₁ y₁ r₂ y₂ hr hτ v hv
  let Q := envelopeB μ ρ (A * x) n t
  let w := scWidth μ n t Q
  let r := r₂ - r₁ + 2 * a
  let τ := t + w / n * ((y₂ - y₁) / r)
  have hr₀ : 0 ≤ r := (mul_nonneg hc₁.le (ha₀.le.trans ha)).trans hr
  have hs : 0 ≤ slopeCost μ τ - slopeCost μ t - b * (τ - t) := by
    linarith only [hb τ]
  have hshape : 0 ≤ r * ((slopeCost μ τ - slopeCost μ t - b * (τ - t)) /
      secondDiff μ t (w / n)) := mul_nonneg hr₀ (div_nonneg hs (secondDiff_nonneg μ t (w / n)))
  refine (measure_mono ?_).trans
    (htail n A x t a hn ha ha' hA hx ht hreg hw b (Or.inr hb) o r₁ y₁ r₂ y₂ hr hτ v hv)
  rintro ω ⟨q₁, q₂, h₁, h₂, h₃, h₄, h₅⟩
  refine ⟨q₁, q₂, h₁, h₂, h₃, h₄, h₅.trans_le ?_⟩
  linarith only [hshape]

end FPPLattice
