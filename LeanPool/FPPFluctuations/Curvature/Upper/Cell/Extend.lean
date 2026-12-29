/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

import Mathlib.Analysis.InnerProductSpace.ProdL2
public import LeanPool.FPPFluctuations.Curvature.Found.Useful.Defs
public import LeanPool.FPPFluctuations.Curvature.Upper.Record.Defs
public import LeanPool.FPPFluctuations.Lattice.ScCell.Defs
public import LeanPool.FPPFluctuations.Lattice.ScPair.Defs
public import LeanPool.FPPFluctuations.Lattice.ScWidth.Defs
public import LeanPool.FPPFluctuations.Lattice.Convex.Defs
import LeanPool.FPPFluctuations.Curvature.Upper.Cell.Connect
import LeanPool.FPPFluctuations.Curvature.Upper.Cell.Rounding
import LeanPool.FPPFluctuations.Curvature.Upper.Cell.Shape
import LeanPool.FPPFluctuations.Lattice.ScCell.Geometry
import LeanPool.FPPFluctuations.Lattice.ScCell.Estimate
import LeanPool.FPPFluctuations.Lattice.ScWidth.Bounds
import LeanPool.FPPFluctuations.Lattice.ScWidth.Spec
import LeanPool.FPPFluctuations.Lattice.Convex.Basic
import LeanPool.FPPFluctuations.Lattice.Convex.Secant
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Walks
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Lower cell-to-cell tails from the rounded anchor chord and two connectors (pl:942–948). -/

public section

namespace FPPCurvature

open CurvatureVariance MeasureTheory ProbabilityTheory Filter Set FPPLattice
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

private theorem chord_residual {s S k t τ K : ℝ} (hS : |s - S| ≤ 1) (ht : |t| ≤ 2)
    (hτ : |τ| ≤ K) (he : |k - t * s - (τ - t) * S| ≤ 3) : |k - s * τ| ≤ K + 5 := by
  have hdist : |τ - t| ≤ K + 2 := (abs_sub _ _).trans (by linarith only [ht, hτ])
  rw [show k - s * τ = (k - t * s - (τ - t) * S) - (s - S) * (τ - t) by ring]
  exact (abs_sub _ _).trans (by
    rw [abs_mul]
    linarith only [he, mul_le_mul hS hdist (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)])

private theorem shape_rounding (μ : PtNorm 1) {s S k t τ b K : ℝ}
    (hs : 0 < s) (hS : |s - S| ≤ 1) (ht : |t| ≤ 2) (hτ : |τ| ≤ K)
    (he : |k - t * s - (τ - t) * S| ≤ 3) (hb : |b| ≤ μ.val (pt2 0 1)) :
    S * (slopeCost μ τ - slopeCost μ t - b * (τ - t)) -
      (2 * K + 10) * μ.val (pt2 0 1) ≤ s * slopeCost μ (k / s) -
        (s * slopeCost μ t + b * (k - t * s)) := by
  let L := μ.val (pt2 0 1)
  have hL : 0 ≤ L := apply_nonneg _ _
  have hdist : |τ - t| ≤ K + 2 := (abs_sub _ _).trans (by linarith only [ht, hτ])
  have he' := chord_residual hS ht hτ he
  -- Compare the perspectives at the two abscissae, using the same ideal slope.
  have hid : k / s - τ = (k - s * τ) / s := by field_simp
  have h1 := abs_slopeCost_sub_le μ (k / s) τ
  rw [hid, abs_div, abs_of_pos hs] at h1
  have h1' : -(s * (slopeCost μ (k / s) - slopeCost μ τ)) ≤ (K + 5) * L := calc
    _ ≤ s * |slopeCost μ (k / s) - slopeCost μ τ| := by
      rw [← mul_neg]
      exact mul_le_mul_of_nonneg_left (neg_le_abs _) hs.le
    _ ≤ s * (L * (|k - s * τ| / s)) := mul_le_mul_of_nonneg_left h1 hs.le
    _ = |k - s * τ| * L := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right he' hL
  have h2 : -((s - S) * (slopeCost μ τ - slopeCost μ t)) ≤ (K + 2) * L := by
    calc
      _ ≤ |(s - S) * (slopeCost μ τ - slopeCost μ t)| := neg_le_abs _
      _ ≤ _ := by
        rw [abs_mul, mul_comm (K + 2) L]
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

private theorem extend_rounding_error {X θ a₀ a b : ℝ} (hX : 0 < X) (hθ : 0 < θ)
    (ha₀ : 0 < a₀) (ha : a₀ ≤ a) (hb : b ≤ 2) (hlarge : 2 / (θ * a₀) ≤ X) :
    b / X ≤ θ * a := by
  rw [div_le_iff₀ hX]
  have hh := (div_le_iff₀ (mul_pos hθ ha₀)).1 hlarge
  have ha' := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha hθ.le) hX.le
  linarith only [hh, ha', hb, show X * (θ * a₀) = θ * a₀ * X by ring]

private theorem extend_rounded_slope {s S k t τ K : ℝ} (hs : 1 ≤ s)
    (hS : |s - S| ≤ 1) (ht : |t| ≤ 2) (hτ : |τ| ≤ |K|)
    (he : |k - t * s - (τ - t) * S| ≤ 3) : |k| ≤ (2 * |K| + 5) * s := by
  calc
    _ ≤ |k - s * τ| + |s * τ| := by
      simpa only [sub_add_cancel] using abs_add_le (k - s * τ) (s * τ)
    _ ≤ _ := by
      have hdiff := chord_residual hS ht hτ he
      have hspos := zero_lt_one.trans_le hs
      rw [abs_mul, abs_of_pos hspos]
      have hh := mul_le_mul_of_nonneg_left hs (show 0 ≤ |K| + 5 by positivity)
      nlinarith only [hdiff, mul_le_mul_of_nonneg_left hτ hspos.le, hh]

private theorem extend_pair_error {ρ n s r y z Q c B Bpair : ℝ}
    (hρ : 0 < ρ) (hρ' : ρ < 1 / 2) (hn : 0 < n) (hs : 1 ≤ s)
    (hr : 0 < r) (hratio : s / n ≤ 2 * r) (hz : 1 ≤ z) (hc : 0 < c)
    (hQlow : c * z ^ 2 * n ^ ρ ≤ Q) (hQ : 0 ≤ Q) (hB : 0 ≤ B) (hBpair : 0 ≤ Bpair) :
    Bpair * B * (scPairWeight ρ (s / n) y * Q + z * max 1 ((s / n) ^ ((1 - ρ) / 4))) ≤
      (2 * Bpair * (1 + c⁻¹)) * B * scPairWeight ρ r y * Q := by
  let W := scPairWeight ρ r y
  have hcomp := upperCell_pair_compare (y := y) hρ hρ' hr
    (div_pos (zero_lt_one.trans_le hs) hn) hratio
  have hf := upperCell_rounding_factor hρ hρ' hn hs hz hc hQlow
  have htime : scTimeFactor ρ (s / n) ≤ scPairWeight ρ (s / n) y := by
    unfold scPairWeight
    exact le_add_of_nonneg_right (by positivity)
  have hf' : z * max 1 ((s / n) ^ ((1 - ρ) / 4)) ≤ c⁻¹ * (2 * W) * Q := calc
    _ ≤ _ := hf
    _ ≤ _ := by gcongr; exact htime.trans hcomp
  calc
    _ ≤ Bpair * B * (2 * W * Q + c⁻¹ * (2 * W) * Q) :=
      mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_right hcomp hQ) hf')
        (mul_nonneg hBpair hB)
    _ = _ := by dsimp [W]; ring

private theorem extend_combine_tails {p₁ p₂ p₃ : ℝ≥0∞} {C G v : ℝ} (hG : 0 ≤ G)
    (hC : 2 * G + 1 ≤ C) (h₁ : p₁ ≤ ENNReal.ofReal (G * Real.exp (-v)))
    (h₂ : p₂ ≤ ENNReal.ofReal (G * Real.exp (-v))) (h₃ : p₃ ≤ ENNReal.ofReal (Real.exp (-v))) :
    p₁ + p₂ + p₃ ≤ ENNReal.ofReal (C * Real.exp (-v)) := by
  refine (add_le_add (add_le_add h₁ h₂) h₃).trans ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  nlinarith only [mul_le_mul_of_nonneg_right hC (Real.exp_nonneg (-v))]

private theorem extend_core_hboundB (μ : PtNorm (1 : ℕ)) (ρ c : ℝ) (_hc : (0 : ℝ) < c) :
    let L : ℝ := ((↑μ : Seminorm ℝ (Pt (1 : ℕ))) : Pt (1 : ℕ) → ℝ) (pt2 (0 : ℝ) (1 : ℝ))
    ∀ (N₀ : ℕ),
    ∀ (_hN₀ : (1 : ℕ) ≤ N₀),
    ∀ (N : ℕ),
    ∀ (n : ℕ),
    ∀ (Z : ℝ),
    ∀ (t : ℝ),
    ∀ (_hn : max N₀ N ≤ n),
    ∀ (_hZ : (1 : ℝ) ≤ Z),
    let Q : ℝ := envelopeB μ ρ Z (↑n : ℝ) t
    let w : ℝ := scWidth μ (↑n : ℝ) t Q
    ∀ (b : ℝ),
    ∀ (_hb : b = symmSecant μ t (w / (↑n : ℝ)) ∨
          ∀ (j : ℝ), slopeCost μ t + b * (j - t) ≤ slopeCost μ j),
    ∀ (_hn₀ : N₀ ≤ n),
    ∀ (_hn₁ : (1 : ℕ) ≤ n),
    ∀ (_hnR : (0 : ℝ) < (↑n : ℝ)),
    let z : ℝ := Z
    ∀ (_hQlow : c * z ^ (2 : ℕ) * (↑n : ℝ) ^ ρ ≤ envelopeB μ ρ z (↑n : ℝ) t),
    ∀ (_hp : |symmSecant μ t
                (scWidth μ (↑n : ℝ) t (envelopeB μ ρ z (↑n : ℝ) t) / (↑n : ℝ))| +
            envelopeB μ ρ z (↑n : ℝ) t /
              scWidth μ (↑n : ℝ) t (envelopeB μ ρ z (↑n : ℝ) t) ≤
          ((↑μ : Seminorm ℝ (Pt (1 : ℕ))) : Pt (1 : ℕ) → ℝ) (pt2 (0 : ℝ) (1 : ℝ))),
    ∀ (_hQ : (0 : ℝ) < Q),
    ∀ (_hw : (0 : ℝ) < scWidth μ (↑n : ℝ) t Q),
    ∀ (_heq : (↑n : ℝ) * secondDiff μ t (scWidth μ (↑n : ℝ) t Q / (↑n : ℝ)) = Q),
    |b| ≤ L := by
  intro L N₀ hN₀ N n Z t hn hZ Q w b hb hn₀ hn₁ hnR z hQlow hp hQ hw heq
  rcases hb with rfl | hsupp
  · linarith only [hp, div_pos hQ hw]
  · have hgap := abs_symmSecant_sub_le μ (div_pos hw hnR) hsupp
    rw [div_div_eq_mul_div, mul_comm _ (n : ℝ), heq] at hgap
    have htri := abs_sub (symmSecant μ t (w / n)) (symmSecant μ t (w / n) - b)
    rw [sub_sub_cancel] at htri
    linarith only [htri, hgap, hp]

private theorem extend_core_hcostPair (μ : PtNorm (1 : ℕ)) (ρ : ℝ) (_hρ : (0 : ℝ) < ρ)
    (_hρ' : ρ < (1 / 2 : ℝ)) (c₁ : ℝ) (_hc₁ : (0 : ℝ) < c₁)
    (G Bpair : ℝ) (_hBpair : (0 : ℝ) < Bpair)
    (c : ℝ) (_hc : (0 : ℝ) < c) :
    let M : ℝ := (2 : ℝ) * Bpair * ((1 : ℝ) + c⁻¹)
    ∀ (θ : ℝ),
    ∀ (a₀ : ℝ),
    ∀ (_ha₀ : (0 : ℝ) < a₀),
    ∀ (N₀ : ℕ),
    ∀ (_hN₀ : (1 : ℕ) ≤ N₀),
    let T : ℝ := max ((20 : ℝ) / (c₁ * a₀)) ((2 : ℝ) / (θ * a₀))
    ∀ (N : ℕ),
    ∀ (n : ℕ),
    ∀ (Z : ℝ),
    ∀ (x : ℝ),
    ∀ (t : ℝ),
    ∀ (a : ℝ),
    ∀ (_hn : max N₀ N ≤ n),
    ∀ (_ha₀a : a₀ ≤ a),
    ∀ (_hZ : (1 : ℝ) ≤ Z),
    let Q : ℝ := envelopeB μ ρ Z (↑n) t
    let w : ℝ := scWidth μ (↑n) t Q
    ∀ (b : ℝ),
    ∀ (o : Vertex (1 : ℕ)),
    ∀ (r₁ : ℝ),
    ∀ (y₁ : ℝ),
    ∀ (r₂ : ℝ),
    ∀ (y₂ : ℝ),
    let r : ℝ := r₂ - r₁ + (2 : ℝ) * a
    let y : ℝ := y₂ - y₁
    ∀ (_hr : c₁ * a ≤ r),
    ∀ (v : ℝ),
    ∀ (_hn₀ : N₀ ≤ n),
    ∀ (_hn₁ : (1 : ℕ) ≤ n),
    ∀ (_hnR : (0 : ℝ) < ↑n),
    ∀ (_ha : (0 : ℝ) < a),
    ∀ (_hr₀ : (0 : ℝ) < r),
    let z : ℝ := Z
    ∀ (_hz : (1 : ℝ) ≤ z),
    ∀ (_hQlow : c * z ^ (2 : ℕ) * ↑n ^ ρ ≤ envelopeB μ ρ z (↑n) t),
    ∀ (_hQ : (0 : ℝ) < Q),
    ∀ (_hnT : T ≤ ↑n),
    let S : ℝ := ↑n * r
    ∀ (_hS : (20 : ℝ) ≤ S),
    let p₁ : Vertex (1 : ℕ) := scCellRound (↑n) t w (r₁ - a, y₁)
    let p₂ : Vertex (1 : ℕ) := scCellRound (↑n) t w (r₂ + a, y₂)
    let d : Vertex (1 : ℕ) := p₂ - p₁
    let k : ℤ := d.2 (0 : Fin (1 : ℕ))
    let s : ℕ := d.1.toNat
    ∀ (_hR : |↑s - ↑n * r| ≤ (1 : ℝ)),
    ∀ (_hsR₁ : (1 : ℝ) ≤ ↑s),
    ∀ (_hratio : ↑s / ↑n ≤ (2 : ℝ) * r),
    let B : ℝ := max (v / x) ((v / x) ^ (2 : ℕ))
    ∀ (_hB : (0 : ℝ) ≤ B),
    let W : ℝ := scPairWeight ρ r y
    ∀ (_hpairError : Bpair * B *
            (scPairWeight ρ (↑s / ↑n) y * envelopeB μ ρ z (↑n) t +
              z * max (1 : ℝ) ((↑s / ↑n) ^ (((1 : ℝ) - ρ) / (4 : ℝ)))) ≤
          (2 : ℝ) * Bpair * ((1 : ℝ) + c⁻¹) * B * scPairWeight ρ r y *
            envelopeB μ ρ z (↑n) t),
    let H : ℝ := (G * ((2 : ℝ) * θ) * a + G * a ^ ρ * B) * Q
    let connBad : Vertex (1 : ℕ) → ℝ → Set (Config (1 : ℕ)) := fun (p : Vertex (1 : ℕ)) (σ : ℝ) ↦
        {ω : Config (1 : ℕ) |
          ∃ (q : Vertex (1 : ℕ)),
            |σ * scCoordR (↑n) (q - (o + p)) - a| ≤ (2 : ℝ) * θ * a ∧
              |σ * scCoordY t w (q - (o + p))| ≤ (2 : ℝ) * θ * a ∧
                H < ↑(passageTime ω (o + p) q) - σ * scLinear μ t b (q - (o + p))}
    let pairBad : Set (Config (1 : ℕ)) := {ω : Config (1 : ℕ) |
        Bpair * B *
            (scPairWeight ρ (↑s / ↑n) y * Q +
              z * max (1 : ℝ) ((↑s / ↑n) ^ (((1 : ℝ) - ρ) / (4 : ℝ)))) <
          |↑(passageTime ω (o + p₁) (o + p₂)) - ↑s * slopeCost μ (↑k / ↑s)|}
    ∀ (ω : Config (1 : ℕ)),
    ∀ (_hgood : (ω ∉ connBad p₁ (1 : ℝ) ∧ ω ∉ connBad p₂ (-1 : ℝ)) ∧ ω ∉ pairBad),
    ↑s * slopeCost μ (↑k / ↑s) - ↑(passageTime ω (o + p₁) (o + p₂)) ≤ M * B * W * Q := by
  intro M θ a₀ ha₀ N₀ hN₀ T N n Z x t a hn ha₀a hZ Q w b o r₁ y₁ r₂ y₂ r y hr v hn₀ hn₁ hnR ha hr₀
    z hz hQlow hQ hnT S hS p₁ p₂ d k s hR hsR₁ hratio B hB W hpairError H connBad pairBad ω hgood
  have habs : |(passageTime ω (o + p₁) (o + p₂) : ℝ) - s * slopeCost μ ((k : ℝ) / s)| ≤
      Bpair * B * (scPairWeight ρ ((s : ℝ) / n) y * Q +
        z * max 1 (((s : ℝ) / n) ^ ((1 - ρ) / 4))) := le_of_not_gt hgood.2
  have hneg := neg_le_abs ((passageTime ω (o + p₁) (o + p₂) : ℝ) -
    s * slopeCost μ ((k : ℝ) / s))
  rw [neg_sub] at hneg
  exact hneg.trans (habs.trans hpairError)

private theorem extend_core_part3 (μ : PtNorm (1 : ℕ)) (ρ : ℝ) (_hρ : (0 : ℝ) < ρ)
    (_hρ' : ρ < (1 / 2 : ℝ)) (K c₁ : ℝ) (_hc₁ : (0 : ℝ) < c₁) (G : ℝ) (hG : (0 : ℝ) < G) (Bpair : ℝ)
    (_hBpair : (0 : ℝ) < Bpair) (c : ℝ) (_hc : (0 : ℝ) < c) :
    let L : ℝ := ((↑μ : Seminorm ℝ (Pt (1 : ℕ))) : Pt (1 : ℕ) → ℝ) (pt2 (0 : ℝ) (1 : ℝ))
    let M : ℝ := (2 : ℝ) * Bpair * ((1 : ℝ) + c⁻¹)
    ∀ (_hM : (0 : ℝ) < M),
    let C : ℝ := (4 : ℝ) * G + M + ((2 : ℝ) * |K| + (10 : ℝ)) * L + (1 : ℝ)
    ∀ (_hRounding : (0 : ℝ) ≤ ((2 : ℝ) * |K| + (10 : ℝ)) * L),
    ∀ (_hCK : (4 : ℝ) * G ≤ C),
    ∀ (_hCM : M ≤ C),
    ∀ (_hCL : ((2 : ℝ) * |K| + (10 : ℝ)) * L ≤ C),
    ∀ (θ : ℝ),
    ∀ (a₀ : ℝ),
    ∀ (_hθ : (0 : ℝ) < θ),
    ∀ (_ha₀ : (0 : ℝ) < a₀),
    ∀ (N₀ : ℕ),
    ∀ (_hN₀ : (1 : ℕ) ≤ N₀),
    let T : ℝ := max ((20 : ℝ) / (c₁ * a₀)) ((2 : ℝ) / (θ * a₀))
    ∀ (N : ℕ),
    ∀ (n : ℕ),
    ∀ (Z : ℝ),
    ∀ (x : ℝ),
    ∀ (t : ℝ),
    ∀ (a : ℝ),
    ∀ (_hn : max N₀ N ≤ n),
    ∀ (_ha₀a : a₀ ≤ a),
    ∀ (_hZ : (1 : ℝ) ≤ Z),
    ∀ (_hx : (1 : ℝ) ≤ x),
    ∀ (_ht : |t| ≤ (1 : ℝ)),
    let Q : ℝ := envelopeB μ ρ Z (↑n : ℝ) t
    let w : ℝ := scWidth μ (↑n : ℝ) t Q
    ∀ (b : ℝ),
    ∀ (_hb : b = symmSecant μ t (w / (↑n : ℝ)) ∨
          ∀ (j : ℝ), slopeCost μ t + b * (j - t) ≤ slopeCost μ j),
    ∀ (o : Vertex (1 : ℕ)),
    ∀ (r₁ : ℝ),
    ∀ (y₁ : ℝ),
    ∀ (r₂ : ℝ),
    ∀ (y₂ : ℝ),
    let r : ℝ := r₂ - r₁ + (2 : ℝ) * a
    let y : ℝ := y₂ - y₁
    let τ : ℝ := t + w / (↑n : ℝ) * (y / r)
    ∀ (_hr : c₁ * a ≤ r),
    ∀ (_hτ : |τ| ≤ K),
    ∀ (v : ℝ),
    ∀ (_hv : (1 : ℝ) ≤ v),
    ∀ (_ht₂ : |t| ≤ (2 : ℝ)),
    ∀ (_hτ' : |τ| ≤ |K|),
    ∀ (_hn₀ : N₀ ≤ n),
    ∀ (_hn₁ : (1 : ℕ) ≤ n),
    ∀ (_hnR : (0 : ℝ) < (↑n : ℝ)),
    ∀ (_ha : (0 : ℝ) < a),
    ∀ (_hr₀ : (0 : ℝ) < r),
    let z : ℝ := Z
    ∀ (_hz : (1 : ℝ) ≤ z),
    ∀ (_hQlow : c * z ^ (2 : ℕ) * (↑n : ℝ) ^ ρ ≤ envelopeB μ ρ z (↑n : ℝ) t),
    ∀ (_hwlow : c * envelopeB μ ρ z (↑n : ℝ) t ≤
          scWidth μ (↑n : ℝ) t (envelopeB μ ρ z (↑n : ℝ) t)),
    ∀ (_hp : |symmSecant μ t
                (scWidth μ (↑n : ℝ) t (envelopeB μ ρ z (↑n : ℝ) t) / (↑n : ℝ))| +
            envelopeB μ ρ z (↑n : ℝ) t /
              scWidth μ (↑n : ℝ) t (envelopeB μ ρ z (↑n : ℝ) t) ≤
          ((↑μ : Seminorm ℝ (Pt (1 : ℕ))) : Pt (1 : ℕ) → ℝ) (pt2 (0 : ℝ) (1 : ℝ))),
    ∀ (_hQ : (0 : ℝ) < Q),
    ∀ (_hw : (0 : ℝ) < scWidth μ (↑n : ℝ) t Q),
    ∀ (_heq : (↑n : ℝ) * secondDiff μ t (scWidth μ (↑n : ℝ) t Q / (↑n : ℝ)) = Q),
    ∀ (_hboundB : |b| ≤ L),
    ∀ (_hnT : T ≤ (↑n : ℝ)),
    ∀ (_hwT' : T ≤ c * (c * (↑n : ℝ) ^ ρ)),
    ∀ (_hwT : T ≤ w),
    ∀ (_hnθ : (2 : ℝ) / (θ * a₀) ≤ (↑n : ℝ)),
    ∀ (_hwθ : (2 : ℝ) / (θ * a₀) ≤ w),
    ∀ (_hroundR : (1 / 2 : ℝ) / (↑n : ℝ) ≤ θ * a),
    ∀ (_hroundY : (3 / 2 : ℝ) / scWidth μ (↑n : ℝ) t Q ≤ θ * a),
    let S : ℝ := (↑n : ℝ) * r
    ∀ (_hS : (20 : ℝ) ≤ S),
    let p₁ : Vertex (1 : ℕ) := scCellRound (↑n : ℝ) t w (r₁ - a, y₁)
    let p₂ : Vertex (1 : ℕ) := scCellRound (↑n : ℝ) t w (r₂ + a, y₂)
    let d : Vertex (1 : ℕ) := p₂ - p₁
    let k : ℤ := d.2 (0 : Fin (1 : ℕ))
    let s : ℕ := d.1.toNat
    ∀ (_hR : |(↑s : ℝ) - (↑n : ℝ) * r| ≤ (1 : ℝ)),
    ∀ (_hY : |(↑k : ℝ) - t * (↑s : ℝ) - w * y| ≤ (3 : ℝ)),
    ∀ (_hsR₁ : (1 : ℝ) ≤ (↑s : ℝ)),
    ∀ (_hspos : (0 : ℝ) < (↑s : ℝ)),
    ∀ (_hτS : (τ - t) * S = w * y),
    ∀ (_hratio : (↑s : ℝ) / (↑n : ℝ) ≤ (2 : ℝ) * r),
    let B : ℝ := max (v / x) ((v / x) ^ (2 : ℕ))
    ∀ (_hB : (0 : ℝ) ≤ B),
    let W : ℝ := scPairWeight ρ r y
    ∀ (_hW : (0 : ℝ) ≤ W),
    ∀ (_hpairError : Bpair * B *
            (scPairWeight ρ ((↑s : ℝ) / (↑n : ℝ)) y * envelopeB μ ρ z (↑n : ℝ) t +
              z * max (1 : ℝ) (((↑s : ℝ) / (↑n : ℝ)) ^ (((1 : ℝ) - ρ) / (4 : ℝ)))) ≤
          (2 : ℝ) * Bpair * ((1 : ℝ) + c⁻¹) * B * scPairWeight ρ r y *
            envelopeB μ ρ z (↑n : ℝ) t),
    let H : ℝ := (G * ((2 : ℝ) * θ) * a + G * a ^ ρ * B) * Q
    let connBad : Vertex (1 : ℕ) → ℝ → Set (Config (1 : ℕ)) := fun (p : Vertex (1 : ℕ)) (σ : ℝ) ↦
        {ω : Config (1 : ℕ) |
          ∃ (q : Vertex (1 : ℕ)),
            |σ * scCoordR (↑n : ℝ) (q - (o + p)) - a| ≤ (2 : ℝ) * θ * a ∧
              |σ * scCoordY t w (q - (o + p))| ≤ (2 : ℝ) * θ * a ∧
                H < (↑(passageTime ω (o + p) q) : ℝ) - σ * scLinear μ t b (q - (o + p))}
    let pairBad : Set (Config (1 : ℕ)) := {ω : Config (1 : ℕ) |
        Bpair * B *
            (scPairWeight ρ ((↑s : ℝ) / (↑n : ℝ)) y * Q +
              z * max (1 : ℝ) (((↑s : ℝ) / (↑n : ℝ)) ^ (((1 : ℝ) - ρ) / (4 : ℝ)))) <
          |(↑(passageTime ω (o + p₁) (o + p₂)) : ℝ) -
              (↑s : ℝ) * slopeCost μ ((↑k : ℝ) / (↑s : ℝ))|}
    ∀ (ω : Config (1 : ℕ)),
    ∀ (q₁ : Vertex (1 : ℕ)),
    ∀ (q₂ : Vertex (1 : ℕ)),
    ∀ (_hq₁R : |scCoordR (↑n : ℝ) (q₁ - o) - r₁| ≤ θ * a),
    ∀ (_hq₁Y : |scCoordY t w (q₁ - o) - y₁| ≤ θ * a),
    ∀ (_hq₂R : |scCoordR (↑n : ℝ) (q₂ - o) - r₂| ≤ θ * a),
    ∀ (_hq₂Y : |scCoordY t w (q₂ - o) - y₂| ≤ θ * a),
    ∀ (_hbad : ((↑(passageTime ω q₁ q₂) : ℝ) - scLinear μ t b (q₂ - q₁)) / Q <
          r *
                  ((slopeCost μ τ - slopeCost μ t - b * (τ - t)) /
                    secondDiff μ t (w / (↑n : ℝ))) -
                C * θ * a -
              C * max (v / x) ((v / x) ^ (2 : ℕ)) * (a ^ ρ + scPairWeight ρ r y) -
            C / Q),
    ∀ (_hgood : (ω ∉ connBad p₁ (1 : ℝ) ∧ ω ∉ connBad p₂ (-1 : ℝ)) ∧ ω ∉ pairBad),
    ∀ (_hp₁R : |scCoordR (↑n : ℝ) p₁ - (r₁ - a)| ≤ (1 / 2 : ℝ) / (↑n : ℝ)),
    ∀ (_hp₁Y : |scCoordY t w p₁ - y₁| ≤ (3 / 2 : ℝ) / scWidth μ (↑n : ℝ) t Q),
    ∀ (_hp₂R : |scCoordR (↑n : ℝ) p₂ - (r₂ + a)| ≤ (1 / 2 : ℝ) / (↑n : ℝ)),
    ∀ (_hp₂Y : |scCoordY t w p₂ - y₂| ≤ (3 / 2 : ℝ) / scWidth μ (↑n : ℝ) t Q),
    ∀ (_aux : ∀ (q p : Vertex (1 : ℕ)), q - (o + p) = q - o - p),
    ∀ (_hcost₁ : (↑(passageTime ω (o + p₁) q₁) : ℝ) - scLinear μ t b (q₁ - (o + p₁)) ≤ H),
    ∀ (_hcost₂ : (↑(passageTime ω (o + p₂) q₂) : ℝ) + scLinear μ t b (q₂ - (o + p₂)) ≤ H),
    ∀ (_hcostPair : (↑s : ℝ) * slopeCost μ ((↑k : ℝ) / (↑s : ℝ)) -
            (↑(passageTime ω (o + p₁) (o + p₂)) : ℝ) ≤
          M * B * W * Q),
    ∀ (_hshape : (↑n : ℝ) * r * (slopeCost μ τ - slopeCost μ t - b * (τ - t)) -
            ((2 : ℝ) * |K| + (10 : ℝ)) *
              ((↑μ : Seminorm ℝ (Pt (1 : ℕ))) : Pt (1 : ℕ) → ℝ) (pt2 (0 : ℝ) (1 : ℝ)) ≤
          (↑s : ℝ) * slopeCost μ ((↑k : ℝ) / (↑s : ℝ)) -
            ((↑s : ℝ) * slopeCost μ t + b * ((↑k : ℝ) - t * (↑s : ℝ)))),
    ∀ (_htri : (↑(passageTime ω (o + p₁) (o + p₂)) : ℝ) -
            ((↑s : ℝ) * slopeCost μ t + b * ((↑k : ℝ) - t * (↑s : ℝ))) ≤
          (↑(passageTime ω (o + p₁) q₁) : ℝ) - scLinear μ t b (q₁ - (o + p₁)) +
              ((↑(passageTime ω q₁ q₂) : ℝ) - scLinear μ t b (q₂ - q₁)) +
            ((↑(passageTime ω (o + p₂) q₂) : ℝ) + scLinear μ t b (q₂ - (o + p₂)))),
    let _E : ℝ := slopeCost μ τ - slopeCost μ t - b * (τ - t)
    False := by
  intro L M hM C hRounding hCK hCM hCL θ a₀ hθ ha₀ N₀ hN₀ T N n Z x t a hn ha₀a hZ hx ht Q w b hb
    o r₁ y₁ r₂ y₂ r y τ hr hτ v hv ht₂ hτ' hn₀ hn₁ hnR ha hr₀ z hz hQlow hwlow hp hQ hw heq
      hboundB hnT hwT' hwT hnθ hwθ hroundR hroundY S hS p₁ p₂ d k s hR hY hsR₁ hspos hτS hratio B
        hB W hW hpairError H connBad pairBad ω q₁ q₂ hq₁R hq₁Y hq₂R hq₂Y hbad hgood hp₁R hp₁Y hp₂R
          hp₂Y aux hcost₁ hcost₂ hcostPair hshape htri E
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
  have hsum : 2 * H + M * B * W * Q + (2 * |K| + 10) * L ≤
      C * θ * a * Q + C * B * a ^ ρ * Q + C * B * W * Q + C := by
    have hK' : 2 * G ≤ C := by linarith only [hCK, hG]
    have h₁ := mul_le_mul_of_nonneg_right hCK (show 0 ≤ θ * a * Q by positivity)
    have h₂ := mul_le_mul_of_nonneg_right hK' (show 0 ≤ B * a ^ ρ * Q by positivity)
    have h₃ := mul_le_mul_of_nonneg_right hCM (show 0 ≤ B * W * Q by positivity)
    dsimp only [H]
    linarith only [h₁, h₂, h₃, hCL]
  change S * E - (2 * |K| + 10) * L ≤ _ at hshape
  linarith only [hshape, htri, hcostPair, hcost₁, hcost₂, hbad', hsum]

private theorem extend_core_part4 (μ : PtNorm (1 : ℕ)) (ρ c₁ G c : ℝ) (_hc : (0 : ℝ) < c)
    (θ a₀ : ℝ) (_hθ : (0 : ℝ) < θ) (_ha₀ : (0 : ℝ) < a₀) (N₀ : ℕ) (_hN₀ : (1 : ℕ) ≤ N₀) :
    let T : ℝ := max ((20 : ℝ) / (c₁ * a₀)) ((2 : ℝ) / (θ * a₀))
    ∀ (N : ℕ),
    ∀ (n : ℕ),
    ∀ (Z : ℝ),
    ∀ (x : ℝ),
    ∀ (t : ℝ),
    ∀ (a : ℝ),
    ∀ (_hn : max N₀ N ≤ n),
    ∀ (_ha₀a : a₀ ≤ a),
    ∀ (_hZ : (1 : ℝ) ≤ Z),
    let Q : ℝ := envelopeB μ ρ Z (↑n) t
    let w : ℝ := scWidth μ (↑n) t Q
    ∀ (b : ℝ),
    ∀ (o : Vertex (1 : ℕ)),
    ∀ (r₁ : ℝ),
    ∀ (y₁ : ℝ),
    ∀ (v : ℝ),
    ∀ (_hn₀ : N₀ ≤ n),
    ∀ (_hn₁ : (1 : ℕ) ≤ n),
    ∀ (_hnR : (0 : ℝ) < ↑n),
    let z : ℝ := Z
    ∀ (_hz : (1 : ℝ) ≤ z),
    ∀ (_hQlow : c * z ^ (2 : ℕ) * ↑n ^ ρ ≤ envelopeB μ ρ z (↑n) t),
    ∀ (_hwlow : c * envelopeB μ ρ z (↑n) t ≤ scWidth μ (↑n) t (envelopeB μ ρ z (↑n) t)),
    ∀ (_hw : (0 : ℝ) < scWidth μ (↑n) t Q),
    ∀ (_hnT : T ≤ ↑n),
    ∀ (_hwT' : T ≤ c * (c * ↑n ^ ρ)),
    ∀ (_hwT : T ≤ w),
    ∀ (_hnθ : (2 : ℝ) / (θ * a₀) ≤ ↑n),
    ∀ (_hwθ : (2 : ℝ) / (θ * a₀) ≤ w),
    ∀ (_hroundR : (1 / 2 : ℝ) / ↑n ≤ θ * a),
    ∀ (_hroundY : (3 / 2 : ℝ) / scWidth μ (↑n) t Q ≤ θ * a),
    let p₁ : Vertex (1 : ℕ) := scCellRound (↑n) t w (r₁ - a, y₁)
    let B : ℝ := max (v / x) ((v / x) ^ (2 : ℕ))
    let H : ℝ := (G * ((2 : ℝ) * θ) * a + G * a ^ ρ * B) * Q
    let connBad : Vertex (1 : ℕ) → ℝ → Set (Config (1 : ℕ)) := fun (p : Vertex (1 : ℕ)) (σ : ℝ) ↦
        {ω : Config (1 : ℕ) |
          ∃ (q : Vertex (1 : ℕ)),
            |σ * scCoordR (↑n) (q - (o + p)) - a| ≤ (2 : ℝ) * θ * a ∧
              |σ * scCoordY t w (q - (o + p))| ≤ (2 : ℝ) * θ * a ∧
                H < ↑(passageTime ω (o + p) q) - σ * scLinear μ t b (q - (o + p))}
    ∀ (ω : Config (1 : ℕ)),
    ∀ (q₁ : Vertex (1 : ℕ)),
    ∀ (_hq₁R : |scCoordR (↑n) (q₁ - o) - r₁| ≤ θ * a),
    ∀ (_hq₁Y : |scCoordY t w (q₁ - o) - y₁| ≤ θ * a),
    ∀ (_hp₁R : |scCoordR (↑n) p₁ - (r₁ - a)| ≤ (1 / 2 : ℝ) / ↑n),
    ∀ (_hp₁Y : |scCoordY t w p₁ - y₁| ≤ (3 / 2 : ℝ) / scWidth μ (↑n) t Q),
    ∀ (_aux : ∀ (q p : Vertex (1 : ℕ)), q - (o + p) = q - o - p),
    ∀ (_hlt : H < ↑(passageTime ω (o + p₁) q₁) - scLinear μ t b (q₁ - (o + p₁))),
    ω ∈ connBad p₁ (1 : ℝ) := by
  intro T N n Z x t a hn ha₀a hZ Q w b o r₁ y₁ v hn₀ hn₁ hnR z hz hQlow hwlow hw hnT hwT' hwT hnθ
    hwθ hroundR hroundY p₁ B H connBad ω q₁ hq₁R hq₁Y hp₁R hp₁Y aux hlt
  refine ⟨q₁, ?_, ?_, by simpa only [one_mul] using hlt⟩
  · rw [one_mul, aux, chartR_sub,
      show scCoordR n (q₁ - o) - scCoordR n p₁ - a =
        (scCoordR n (q₁ - o) - r₁) - (scCoordR n p₁ - (r₁ - a)) by ring]
    exact (abs_sub _ _).trans (by linarith only [hq₁R, hp₁R.trans hroundR])
  · rw [one_mul, aux, chartY_sub, ← sub_sub_sub_cancel_right _ _ y₁]
    exact (abs_sub _ _).trans (by linarith only [hq₁Y, hp₁Y.trans hroundY])

private theorem extend_core (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hF : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ) (ρ : ℝ) (hρ : 0 < ρ)
    (hρ' : ρ < 1 / 2) (D Cw a₁ K c₁ : ℝ) (hD : 0 < D) (hCw : 0 < Cw) (ha₁ : 1 ≤ a₁) (hc₁ : 0 < c₁) :
    ∃ C θ₀ : ℝ, 0 < C ∧ 0 < θ₀ ∧ ∀ θ a₀ : ℝ, 0 < θ → θ ≤ θ₀ → 0 < a₀ → a₀ ≤ a₁ →
      ∃ n₁ : ℕ, 1 ≤ n₁ ∧
        ∀ (n : ℕ) (Z x t a : ℝ), n₁ ≤ n → a₀ ≤ a → a ≤ a₁ → 1 ≤ Z → 1 ≤ x → |t| ≤ 1 →
        UpperTailProfile P μ ρ D x (fun s => Z * max 1 (((s : ℝ) / n) ^ ((1 - ρ) / 4))) →
        Z ^ 2 * scWidth μ n t (envelopeB μ ρ Z n t) ≤ envelopeB μ ρ Z n t ^ 2 →
        let Q := envelopeB μ ρ Z n t
        let w := scWidth μ n t Q
        w ≤ Cw * n →
        ∀ b : ℝ, (b = symmSecant μ t (w / n) ∨ ∀ j : ℝ, slopeCost μ t + b * (j - t) ≤
          slopeCost μ j) →
        ∀ (o : Vertex 1) (r₁ y₁ r₂ y₂ : ℝ),
          let r := r₂ - r₁ + 2 * a
          let y := y₂ - y₁
          let τ := t + w / n * (y / r)
          c₁ * a ≤ r → |τ| ≤ K →
          ∀ v : ℝ, 1 ≤ v →
          P {ω | ∃ q₁ q₂ : Vertex 1,
            |scCoordR n (q₁ - o) - r₁| ≤ θ * a ∧ |scCoordY t w (q₁ - o) - y₁| ≤ θ * a ∧
            |scCoordR n (q₂ - o) - r₂| ≤ θ * a ∧ |scCoordY t w (q₂ - o) - y₂| ≤ θ * a ∧
            ((passageTime ω q₁ q₂ : ℝ) - scLinear μ t b (q₂ - q₁)) / Q <
              r * ((slopeCost μ τ - slopeCost μ t - b * (τ - t)) / secondDiff μ t (w / n)) -
              C * θ * a - C * max (v / x) ((v / x) ^ 2) * (a ^ ρ + scPairWeight ρ r y) - C / Q} ≤
            ENNReal.ofReal (C * Real.exp (-v)) := by
  obtain ⟨G, θG, hG, hθG, hconnect⟩ :=
    measure_exists_upperConnect_gt_le F hF P hP μ hμ ρ hρ hρ' D Cw a₁ hD hCw ha₁
  obtain ⟨Bpair, hBpair, hpair⟩ :=
    measure_upperCell_rounded_pair_gt_le F P hP μ hμ (K := 2 * |K| + 5) hρ hρ' hD
  obtain ⟨c, hc, hwidth⟩ := scWidth_bounds μ hρ hρ'.le
  let L := μ.val (pt2 0 1)
  have hL : 0 ≤ L := apply_nonneg _ _
  let M := 2 * Bpair * (1 + c⁻¹)
  have hM : 0 < M := by positivity
  let C := 4 * G + M + (2 * |K| + 10) * L + 1
  have hC : 0 < C := by dsimp [C]; positivity
  have hRounding : 0 ≤ (2 * |K| + 10) * L := by positivity
  have hCK : 4 * G ≤ C := by dsimp [C]; linarith only [hM, hRounding]
  have hCM : M ≤ C := by dsimp [C]; linarith only [hG, hRounding]
  have hCL : (2 * |K| + 10) * L ≤ C := by dsimp [C]; linarith only [hG, hM]
  refine ⟨C, θG / 2, hC, by positivity, ?_⟩
  intro θ a₀ hθ hθ' ha₀ ha₀'
  obtain ⟨N₀, hN₀, hconn⟩ :=
    hconnect (2 * θ) a₀ (by positivity) (by linarith only [hθ']) ha₀ ha₀'
  let T := max (20 / (c₁ * a₀)) (2 / (θ * a₀))
  obtain ⟨N, hN⟩ := thresholds (T := T) hρ hc
  refine ⟨max N₀ N, hN₀.trans (le_max_left _ _), ?_⟩
  intro n Z x t a hn ha₀a ha₁' hZ hx ht hreg hw₂ Q w hwN b hb o r₁ y₁ r₂ y₂ r y τ hr hτ v hv
  have ht₂ : |t| ≤ 2 := ht.trans (by norm_num)
  have hτ' : |τ| ≤ |K| := hτ.trans (le_abs_self _)
  have hn₀ := (le_max_left N₀ N).trans hn
  have hn₁ : 1 ≤ n := by omega
  have hnR : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have ha := ha₀.trans_le ha₀a
  have hr₀ := (mul_pos hc₁ ha).trans_le hr
  let z := Z
  have hz : 1 ≤ z := hZ
  obtain ⟨hQlow, hwlow, _, hp⟩ := hwidth n z t hn₁ hz (ht.trans (by norm_num))
  have hz₀ := zero_lt_one.trans_le hz
  have hQ : 0 < Q := (by positivity : 0 < c * z ^ 2 * (n : ℝ) ^ ρ).trans_le hQlow
  obtain ⟨hw, heq⟩ := scWidth_spec μ hnR hQ t
  have hboundB : |b| ≤ L := by
    exact extend_core_hboundB μ ρ c hc N₀ hN₀ N n Z t hn hZ b hb hn₀ hn₁ hnR hQlow hp hQ hw heq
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
  have hnθ : 2 / (θ * a₀) ≤ (n : ℝ) := (le_max_right _ _).trans hnT
  have hwθ : 2 / (θ * a₀) ≤ w := (le_max_right _ _).trans hwT
  have hroundR := extend_rounding_error hnR hθ ha₀ ha₀a (by norm_num : (1 / 2 : ℝ) ≤ 2) hnθ
  have hroundY := extend_rounding_error hw hθ ha₀ ha₀a (by norm_num : (3 / 2 : ℝ) ≤ 2) hwθ
  let S : ℝ := n * r
  have hS : 20 ≤ S := calc
    20 ≤ (n : ℝ) * (c₁ * a₀) :=
      (div_le_iff₀ (mul_pos hc₁ ha₀)).1 ((le_max_left _ _).trans hnT)
    _ ≤ S := mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left ha₀a hc₁.le).trans hr) hnR.le
  let p₁ := scCellRound n t w (r₁ - a, y₁)
  let p₂ := scCellRound n t w (r₂ + a, y₂)
  let d := p₂ - p₁
  let k := d.2 0
  let s := d.1.toNat
  have hΔ : (r₂ + a) - (r₁ - a) = r := by dsimp [r]; ring
  obtain ⟨hR, hY⟩ := rounded_chord (n := n) (w := w) (r₁ := r₁ - a) (y₁ := y₁)
    (r₂ := r₂ + a) (y₂ := y₂) ht₂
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
  have hτS : (τ - t) * S = w * y := by dsimp [τ, S]; field_simp; ring
  have hsteep := extend_rounded_slope hsR₁ hR ht₂ hτ' (hτS.symm ▸ hY)
  have hratio : (s : ℝ) / n ≤ 2 * r := by
    apply (div_le_iff₀ hnR).2
    have hh := (abs_le.mp hR).2
    dsimp only [S] at hS hh
    linarith only [hh, hS, show 2 * r * n = 2 * (n * r) by ring]
  let B := max (v / x) ((v / x) ^ 2)
  have hB : 0 ≤ B := (sq_nonneg _).trans (le_max_right _ _)
  let W := scPairWeight ρ r y
  have hW : 0 ≤ W := by
    unfold W scPairWeight scTimeFactor
    split <;> positivity
  have hpairError :=
    extend_pair_error (y := y) hρ hρ' hnR hsR₁ hr₀ hratio hz hc hQlow hQ.le hB hBpair.le
  let H := (G * (2 * θ) * a + G * a ^ ρ * B) * Q
  let connBad (p : Vertex 1) (σ : ℝ) : Set (Config 1) :=
    {ω | ∃ q : Vertex 1, |σ * scCoordR n (q - (o + p)) - a| ≤ 2 * θ * a ∧
      |σ * scCoordY t w (q - (o + p))| ≤ 2 * θ * a ∧
      H < (passageTime ω (o + p) q : ℝ) - σ * scLinear μ t b (q - (o + p))}
  let pairBad : Set (Config 1) :=
    {ω | Bpair * B * (scPairWeight ρ ((s : ℝ) / n) y * Q + z * max 1 (((s : ℝ) / n) ^ ((1 - ρ) /
      4))) <
      |(passageTime ω (o + p₁) (o + p₂) : ℝ) - s * slopeCost μ ((k : ℝ) / s)|}
  have hconn₁ : P (connBad p₁ 1) ≤ ENNReal.ofReal (G * Real.exp (-v)) :=
    hconn n Z x t a hn₀ ha₀a ha₁' hZ hx ht hreg hw₂ hwN b hb (o + p₁) 1 (Or.inl rfl) v hv
  have hconn₂ : P (connBad p₂ (-1)) ≤ ENNReal.ofReal (G * Real.exp (-v)) :=
    hconn n Z x t a hn₀ ha₀a ha₁' hZ hx ht hreg hw₂ hwN b hb (o + p₂) (-1) (Or.inr rfl) v hv
  have hpair₁ : P pairBad ≤ ENNReal.ofReal (Real.exp (-v)) := by
    have hh := hpair n Z x t hn₁ hZ ht hreg (o + p₁) s k y hs₁ hsteep hY v hv
    rw [hp₂] at hh
    exact hh
  have hcombine := extend_combine_tails hG.le
    (show 2 * G + 1 ≤ C by dsimp [C]; linarith only [hG, hM, hRounding]) hconn₁ hconn₂ hpair₁
  refine (measure_three ?_).trans hcombine
  rintro ω ⟨q₁, q₂, hq₁R, hq₁Y, hq₂R, hq₂Y, hbad⟩
  apply by_contradiction
  intro hgood
  simp only [Set.mem_union, not_or] at hgood
  obtain ⟨hp₁R, hp₁Y⟩ := chart_round (r := r₁ - a) (y := y₁) hnR hw ht₂
  obtain ⟨hp₂R, hp₂Y⟩ := chart_round (r := r₂ + a) (y := y₂) hnR hw ht₂
  change |scCoordR n p₁ - (r₁ - a)| ≤ _ at hp₁R
  change |scCoordY t w p₁ - y₁| ≤ _ at hp₁Y
  change |scCoordR n p₂ - (r₂ + a)| ≤ _ at hp₂R
  change |scCoordY t w p₂ - y₂| ≤ _ at hp₂Y
  have aux (q p : Vertex 1) : q - (o + p) = (q - o) - p := by abel
  have hcost₁ : (passageTime ω (o + p₁) q₁ : ℝ) - scLinear μ t b (q₁ - (o + p₁)) ≤ H := by
    apply le_of_not_gt
    intro hlt
    apply hgood.1.1
    exact extend_core_part4 μ ρ c₁ G c hc θ a₀ hθ ha₀ N₀ hN₀ N n Z x t a hn ha₀a hZ b o r₁ y₁ v
      hn₀ hn₁ hnR hz hQlow hwlow hw hnT hwT' hwT hnθ hwθ hroundR hroundY ω q₁ hq₁R hq₁Y hp₁R hp₁Y
      aux hlt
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
    exact extend_core_hcostPair μ ρ hρ hρ' c₁ hc₁ G Bpair hBpair c hc θ a₀ ha₀ N₀ hN₀ N n Z x t a
      hn ha₀a hZ b o r₁ y₁ r₂ y₂ hr v hn₀ hn₁ hnR ha hr₀ hz hQlow hQ hnT hS hR hsR₁ hratio hB
      hpairError ω hgood
  have hlin : scLinear μ t b ((o + p₂) - (o + p₁)) =
      (s : ℝ) * slopeCost μ t + b * ((k : ℝ) - t * s) := by
    rw [show (o + p₂) - (o + p₁) = d by dsimp [d]; abel]
    unfold scLinear
    rw [hsR]
  have hshape := shape_rounding μ hspos hR ht₂ hτ' (hτS.symm ▸ hY) hboundB
  have htri := linear_triangle μ t b ω (o + p₁) q₁ q₂ (o + p₂)
  rw [hlin] at htri
  let E := slopeCost μ τ - slopeCost μ t - b * (τ - t)
  exact extend_core_part3 μ ρ hρ hρ' K c₁ hc₁ G hG Bpair hBpair c hc hM hRounding hCK hCM hCL θ a₀
    hθ ha₀ N₀ hN₀ N n Z x t a hn ha₀a hZ hx ht b hb o r₁ y₁ r₂ y₂ hr hτ v hv ht₂ hτ' hn₀ hn₁ hnR
    ha hr₀ hz hQlow hwlow hp hQ hw heq hboundB hnT hwT' hwT hnθ hwθ hroundR hroundY hS hR hY hsR₁
    hspos hτS hratio hB hW hpairError ω q₁ q₂ hq₁R hq₁Y hq₂R hq₂Y hbad hgood hp₁R hp₁Y hp₂R hp₂Y
    aux hcost₁ hcost₂ hcostPair hshape htri

/-- (u:extend) (pl:942–948), symmetric-secant centering; extended slope bounded by `K`. -/
theorem measure_exists_upperExtend_lt_le (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hF : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) (ρ : ℝ) (hρ : 0 < ρ) (hρ' : ρ < 1 / 2)
    (D Cw a₁ K c₁ : ℝ) (hD : 0 < D) (hCw : 0 < Cw) (ha₁ : 1 ≤ a₁) (hc₁ : 0 < c₁) :
    ∃ C θ₀ : ℝ, 0 < C ∧ 0 < θ₀ ∧ ∀ θ a₀ : ℝ, 0 < θ → θ ≤ θ₀ → 0 < a₀ → a₀ ≤ a₁ →
      ∃ n₁ : ℕ, 1 ≤ n₁ ∧ ∀ (n : ℕ) (Z x t a : ℝ), n₁ ≤ n → a₀ ≤ a → a ≤ a₁ → 1 ≤ Z → 1 ≤ x →
        |t| ≤ 1 →
        UpperTailProfile P μ ρ D x (fun s => Z * max 1 (((s : ℝ) / n) ^ ((1 - ρ) / 4))) →
        Z ^ 2 * scWidth μ n t (envelopeB μ ρ Z n t) ≤ envelopeB μ ρ Z n t ^ 2 →
        scWidth μ n t (envelopeB μ ρ Z n t) ≤ Cw * n →
        ∀ (o : Vertex 1) (r₁ y₁ r₂ y₂ : ℝ), c₁ * a ≤ r₂ - r₁ + 2 * a →
          |t + scWidth μ n t (envelopeB μ ρ Z n t) / n * ((y₂ - y₁) / (r₂ - r₁ + 2 * a))| ≤ K →
          ∀ v : ℝ, 1 ≤ v →
          P {ω | ∃ q₁ q₂ : Vertex 1,
              |scCoordR n (q₁ - o) - r₁| ≤ θ * a ∧
              |scCoordY t (scWidth μ n t (envelopeB μ ρ Z n t)) (q₁ - o) - y₁| ≤ θ * a ∧
              |scCoordR n (q₂ - o) - r₂| ≤ θ * a ∧
              |scCoordY t (scWidth μ n t (envelopeB μ ρ Z n t)) (q₂ - o) - y₂| ≤ θ * a ∧
              ((passageTime ω q₁ q₂ : ℝ) - scLinear μ t
                  (symmSecant μ t (scWidth μ n t (envelopeB μ ρ Z n t) / n)) (q₂ - q₁)) /
                  envelopeB μ ρ Z n t <
                (r₂ - r₁ + 2 * a) * reducedSlopeCost μ t
                    (scWidth μ n t (envelopeB μ ρ Z n t) / n)
                    ((y₂ - y₁) / (r₂ - r₁ + 2 * a)) - C * θ * a -
                  C * max (v / x) ((v / x) ^ 2) *
                    (a ^ ρ + scPairWeight ρ (r₂ - r₁ + 2 * a) (y₂ - y₁)) -
                  C / envelopeB μ ρ Z n t} ≤
            ENNReal.ofReal (C * Real.exp (-v)) := by
  obtain ⟨C, θ₀, hC, hθ₀, hcore⟩ := extend_core F hF P hP μ hμ ρ hρ hρ' D Cw a₁ K c₁ hD hCw ha₁ hc₁
  refine ⟨C, θ₀, hC, hθ₀, ?_⟩
  intro θ a₀ hθ hθ' ha₀ ha₀'
  obtain ⟨N, hN, h⟩ := hcore θ a₀ hθ hθ' ha₀ ha₀'
  refine ⟨N, hN, ?_⟩
  intro n Z x t a hn ha ha' hZ hx ht hprof hw₂ hw o r₁ y₁ r₂ y₂ hr hτ v hv
  let w := scWidth μ n t (envelopeB μ ρ Z n t)
  let b := symmSecant μ t (w / n)
  have h := h n Z x t a hn ha ha' hZ hx ht hprof hw₂ hw b (Or.inl rfl) o r₁ y₁ r₂ y₂ hr hτ v hv
  simpa only [reducedSlopeCost, add_sub_cancel_left] using h

/-- The uniform lower cell estimate after subtracting a supporting line. -/
theorem measure_exists_upperExtend_subgradient_lt_le (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hF : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ) (ρ : ℝ) (hρ : 0 < ρ)
    (hρ' : ρ < 1 / 2)
    (D Cw a₁ K c₁ : ℝ) (hD : 0 < D) (hCw : 0 < Cw) (ha₁ : 1 ≤ a₁) (hc₁ : 0 < c₁) :
    ∃ C θ₀ : ℝ, 0 < C ∧ 0 < θ₀ ∧ ∀ θ a₀ : ℝ, 0 < θ → θ ≤ θ₀ → 0 < a₀ → a₀ ≤ a₁ →
      ∃ n₁ : ℕ, 1 ≤ n₁ ∧ ∀ (n : ℕ) (Z x t a : ℝ), n₁ ≤ n → a₀ ≤ a → a ≤ a₁ → 1 ≤ Z → 1 ≤ x →
        |t| ≤ 1 →
        UpperTailProfile P μ ρ D x (fun s => Z * max 1 (((s : ℝ) / n) ^ ((1 - ρ) / 4))) →
        Z ^ 2 * scWidth μ n t (envelopeB μ ρ Z n t) ≤ envelopeB μ ρ Z n t ^ 2 →
        scWidth μ n t (envelopeB μ ρ Z n t) ≤ Cw * n →
        ∀ b : ℝ, (∀ s : ℝ, slopeCost μ t + b * (s - t) ≤ slopeCost μ s) →
        ∀ (o : Vertex 1) (r₁ y₁ r₂ y₂ : ℝ), c₁ * a ≤ r₂ - r₁ + 2 * a →
          |t + scWidth μ n t (envelopeB μ ρ Z n t) / n * ((y₂ - y₁) / (r₂ - r₁ + 2 * a))|
            ≤ K →
          ∀ v : ℝ, 1 ≤ v →
          P {ω | ∃ q₁ q₂ : Vertex 1,
              |scCoordR n (q₁ - o) - r₁| ≤ θ * a ∧
              |scCoordY t (scWidth μ n t (envelopeB μ ρ Z n t)) (q₁ - o) - y₁| ≤ θ * a ∧
              |scCoordR n (q₂ - o) - r₂| ≤ θ * a ∧
              |scCoordY t (scWidth μ n t (envelopeB μ ρ Z n t)) (q₂ - o) - y₂| ≤ θ * a ∧
              ((passageTime ω q₁ q₂ : ℝ) - scLinear μ t b (q₂ - q₁)) / envelopeB μ ρ Z n t <
                - C * θ * a - C * max (v / x) ((v / x) ^ 2) *
                    (a ^ ρ + scPairWeight ρ (r₂ - r₁ + 2 * a) (y₂ - y₁)) -
                  C / envelopeB μ ρ Z n t} ≤
            ENNReal.ofReal (C * Real.exp (-v)) := by
  obtain ⟨C, θ₀, hC, hθ₀, h⟩ := extend_core F hF P hP μ hμ ρ hρ hρ' D Cw a₁ K c₁ hD hCw ha₁ hc₁
  refine ⟨C, θ₀, hC, hθ₀, ?_⟩
  intro θ a₀ hθ hθ' ha₀ ha₀'
  obtain ⟨n₁, hn₁, htail⟩ := h θ a₀ hθ hθ' ha₀ ha₀'
  refine ⟨n₁, hn₁, ?_⟩
  intro n Z x t a hn ha ha' hZ hx ht hreg hw₂ hw b hb o r₁ y₁ r₂ y₂ hr hτ v hv
  let Q := envelopeB μ ρ Z n t
  let w := scWidth μ n t Q
  let r := r₂ - r₁ + 2 * a
  let τ := t + w / n * ((y₂ - y₁) / r)
  have hr₀ : 0 ≤ r := (mul_nonneg hc₁.le (ha₀.le.trans ha)).trans hr
  have hs : 0 ≤ slopeCost μ τ - slopeCost μ t - b * (τ - t) := by
    linarith only [hb τ]
  have hshape : 0 ≤ r * ((slopeCost μ τ - slopeCost μ t - b * (τ - t)) /
      secondDiff μ t (w / n)) := mul_nonneg hr₀ (div_nonneg hs (secondDiff_nonneg μ t (w / n)))
  refine (measure_mono ?_).trans
    (htail n Z x t a hn ha ha' hZ hx ht hreg hw₂ hw b (Or.inr hb) o r₁ y₁ r₂ y₂ hr hτ v hv)
  rintro ω ⟨q₁, q₂, h₁, h₂, h₃, h₄, h₅⟩
  refine ⟨q₁, q₂, h₁, h₂, h₃, h₄, h₅.trans_le ?_⟩
  linarith only [hshape]

end FPPCurvature
