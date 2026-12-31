/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Probability.Distributions.SetBernoulli
public import LeanPool.FPPFluctuations.Lattice.ApRecord.Defs
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.TimeConstant.IsTimeConstant
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
import LeanPool.FPPFluctuations.Lattice.ApRecord.Admissible
import LeanPool.FPPFluctuations.Lattice.ApRecord.Passage
import LeanPool.FPPFluctuations.Lattice.ThmD
import LeanPool.FPPFluctuations.Lattice.Tails.Connect
import LeanPool.FPPFluctuations.Lattice.Tails.Stopping
import LeanPool.FPPFluctuations.Lattice.ApCells.Pair
import LeanPool.FPPFluctuations.Lattice.ApGeom.Bounds
import LeanPool.FPPFluctuations.Lattice.Convex.Basic
import LeanPool.FPPFluctuations.Lattice.Curv
import LeanPool.FPPFluctuations.Lattice.ScCell.Geometry
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Lattice
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.Geodesics.Basic
import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Inputs.AeExistsIsPathWalkCostEqPassageTime
import Mathlib.Data.Int.Interval

/-!
# Point-to-point and block-scale aperture tails

Uniform admissibility gives the point-to-point bound in `aperture.tex:83–89`.
For the block bound in `aperture.tex:665–689`, first-hit pieces have disjoint
witnesses. The secant longitudinal terms telescope, so one estimate handles both
short and long lists of stopping pieces.
-/

public section

namespace FPPLattice

open CurvatureVariance CurvatureVariance.Infra.FPP MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal BigOperators Topology

/-- The point-to-point aperture estimate, conditional on the central parameter bound. -/
theorem exists_measure_abs_passageTime_sub_gt_le_of_bounds_of_inputs
    (h_bddAbove_apertureA_of_bounds : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F],
      (∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F) →
      F {minWeight F} < 1 / 2 → ∀ (P : Measure (Config 1)) [IsProbabilityMeasure P],
      IsIIDWeights P F → ∀ (μ : PtNorm 1), IsTimeConstant P μ → ∀ (t₀ : ℝ), |t₀| ≤ 1 →
      ∀ (d₀ D₀ b₀ δ r : ℝ), 0 < d₀ → 0 < D₀ → 1 / 2 < δ → δ ≤ 1 → 0 < r →
      (∀ v : ℝ, |v| ≤ r →
        d₀ * v ^ 2 ≤ slopeCost μ (t₀ + v) - slopeCost μ t₀ - b₀ * v ∧
          slopeCost μ (t₀ + v) - slopeCost μ t₀ - b₀ * v ≤ D₀ * |v| ^ (1 + δ)) →
      BddAbove (apertureA P μ t₀ '' {s | 1 ≤ s}))
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hatom : F {minWeight F} < 1 / 2) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ) (t₀ : ℝ) (ht₀ : |t₀| ≤ 1)
    (d₀ D₀ b₀ δ r : ℝ) (hd₀ : 0 < d₀) (hD₀ : 0 < D₀) (hδ : 1 / 2 < δ) (hδ₁ : δ ≤ 1) (hr : 0 < r)
    (hG : ∀ v : ℝ, |v| ≤ r →
      d₀ * v ^ 2 ≤ slopeCost μ (t₀ + v) - slopeCost μ t₀ - b₀ * v ∧
        slopeCost μ (t₀ + v) - slopeCost μ t₀ - b₀ * v ≤ D₀ * |v| ^ (1 + δ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → ∀ y : ℤ, |(y : ℝ)| ≤ 2 * n → ∀ x : ℝ, 1 ≤ x →
      P {ω | C * ((n : ℝ) ^ ((1 : ℝ) / 3) * x +
            (n : ℝ) ^ ((8 : ℝ) / 15) * |(y : ℝ) / n - t₀| ^ ((3 : ℝ) / 5) * x ^ ((7 : ℝ) / 10)) <
          |(passageTime ω 0 (vtx n y) : ℝ) - n * slopeCost μ ((y : ℝ) / n)|} ≤
        ENNReal.ofReal (Real.exp (-x)) := by
  obtain ⟨B, hB⟩ :=
    h_bddAbove_apertureA_of_bounds F hexp hatom P hP μ hμ t₀ ht₀ d₀ D₀ b₀ δ r
      hd₀ hD₀ hδ hδ₁ hr hG
  obtain ⟨K, _, hK⟩ := exists_apertureA_le F (assumptionW_of_atom_lt_half F hexp hatom)
  let A := max 1 B
  have hA : 1 ≤ A := le_max_left _ _
  refine ⟨A, zero_lt_one.trans_le hA,
    measure_abs_passageTime_sub_gt_le_of_isApertureAdmissible P μ t₀ A hA ?_⟩
  intro s hs
  have hInf := isApertureAdmissible_apertureA P μ t₀ s hs ⟨_, hK P hP μ hμ t₀ s hs⟩
  have hsImage : apertureA P μ t₀ s ∈ apertureA P μ t₀ '' {s | 1 ≤ s} := ⟨s, hs, rfl⟩
  exact hInf.mono ((hB hsImage).trans (le_max_right 1 B))

private theorem apBlock_shape_scale (c : ApertureChart) (μ : PtNorm 1) (b : ℝ)
    {r : ℝ} (hr : 0 < r) (y : ℝ) :
    c.shape μ b (r, y) = r * c.shape μ b (1, y / r) := by
  have he : pt2 (c.length * r) (c.slope * c.length * r + c.width μ * y) =
      r • pt2 (c.length * 1) (c.slope * c.length * 1 + c.width μ * (y / r)) := by
    apply WithLp.ofLp_injective
    apply Prod.ext
    · change c.length * r = r * (c.length * 1)
      ring
    · apply PiLp.ext
      intro i
      have hi : i = 0 := Subsingleton.elim _ _
      subst i
      change c.slope * c.length * r + c.width μ * y =
        r * (c.slope * c.length * 1 + c.width μ * (y / r))
      field_simp
  unfold ApertureChart.shape
  dsimp only
  rw [he, map_smul_eq_mul, Real.norm_eq_abs, abs_of_pos hr]
  field_simp
private theorem apBlock_shape_secant_ge (c : ApertureChart) (μ : PtNorm 1)
    {r : ℝ} (hr : 0 < r) (y : ℝ) :
    -r ≤ c.shape μ (c.secant μ) (r, y) ∧
      (r ≤ |y| → |y| ≤ c.shape μ (c.secant μ) (r, y)) := by
  obtain ⟨_, _, _, hsmall, hlarge, _⟩ := apertureChart_shape_bounds μ c
  rw [apBlock_shape_scale c μ _ hr y]
  have hlarge' (h : r ≤ |y|) : |y| ≤ r * c.shape μ (c.secant μ) (1, y / r) := by
    have hh := hlarge (y / r) (by rwa [abs_div, abs_of_pos hr, le_div_iff₀ hr, one_mul])
    have hh' := mul_le_mul_of_nonneg_left hh hr.le
    rw [abs_div, abs_of_pos hr, mul_div_cancel₀ _ hr.ne'] at hh'
    exact hh'
  refine ⟨?_, hlarge'⟩
  by_cases h : r ≤ |y|
  · linarith only [hlarge' h, abs_nonneg y, hr]
  · have hh : |c.shape μ (c.secant μ) (1, y / r)| ≤ 1 :=
      (hsmall (y / r) (by rw [abs_div, abs_of_pos hr, div_le_one hr]; exact le_of_not_ge h)).trans
        (by rw [abs_div, abs_of_pos hr, div_le_one hr]; exact le_of_not_ge h)
    simpa only [mul_neg, mul_one] using mul_le_mul_of_nonneg_left (abs_le.mp hh).1 hr.le

private theorem apBlock_anchor_delta (c : ApertureChart) (μ : PtNorm 1) (z z' : ℝ × ℝ) :
    let d := c.coords μ (c.anchor μ z') - c.coords μ (c.anchor μ z)
    |d.1 - (z'.1 - z.1)| ≤ 1 / c.length ∧
    |d.2 - (z'.2 - z.2)| ≤ (1 + |c.slope|) / c.width μ := by
  let ε₁ (z : ℝ × ℝ) := ((c.anchor μ z).1 : ℝ) - c.length * z.1
  let ε₂ (z : ℝ × ℝ) := (vtxY (c.anchor μ z) : ℝ) -
    (c.slope * c.length * z.1 + c.width μ * z.2)
  have he₁ (z) : |ε₁ z| ≤ 1 / 2 := (abs_sub_comm _ _).trans_le (abs_sub_round _)
  have he₂ (z) : |ε₂ z| ≤ 1 / 2 := (abs_sub_comm _ _).trans_le (abs_sub_round _)
  have h₁ : |ε₁ z' - ε₁ z| ≤ 1 :=
    (abs_sub _ _).trans (by linarith only [he₁ z', he₁ z])
  have h₂ : |ε₂ z' - ε₂ z| ≤ 1 :=
    (abs_sub _ _).trans (by linarith only [he₂ z', he₂ z])
  dsimp only
  constructor
  · have hFirst : (((c.anchor μ z').1 : ℝ) - (c.anchor μ z).1) / c.length - (z'.1 - z.1) =
        (ε₁ z' - ε₁ z) / c.length := by
      dsimp [ε₁]
      field_simp [c.length_pos.ne']
      ring
    rw [aperture_coords_sub_fst, hFirst, abs_div, abs_of_pos c.length_pos]
    exact div_le_div_of_nonneg_right h₁ c.length_pos.le
  · rw [aperture_coords_sub_snd, show (((vtxY (c.anchor μ z') : ℝ) - vtxY (c.anchor μ z)) -
        c.slope * (((c.anchor μ z').1 : ℝ) - (c.anchor μ z).1)) / c.width μ -
        (z'.2 - z.2) = ((ε₂ z' - ε₂ z) - c.slope * (ε₁ z' - ε₁ z)) / c.width μ by
          dsimp [ε₁, ε₂]; field_simp [(c.width_pos μ).ne']; ring, abs_div, abs_of_pos (c.width_pos
            μ)]
    apply div_le_div_of_nonneg_right _ (c.width_pos μ).le
    apply (abs_sub _ _).trans
    rw [abs_mul]
    exact add_le_add h₂ (by simpa only [mul_one] using
      mul_le_mul_of_nonneg_left h₁ (abs_nonneg c.slope))
private theorem apBlock_abs_coord_delta_le (c : ApertureChart) (μ : PtNorm 1)
    {z z' : ℝ × ℝ} {e : ℝ} {x y : Vertex 1}
    (hx : x ∈ c.cell μ z e) (hy : y ∈ c.cell μ z' e) :
    |(c.coords μ y - c.coords μ x).1 - (z'.1 - z.1)| ≤ e ∧
    |(c.coords μ y - c.coords μ x).2 - (z'.2 - z.2)| ≤ e := by
  refine ⟨?_, ?_⟩
  · have hh := abs_sub_le ((c.coords μ y).1 - z'.1) 0 ((c.coords μ x).1 - z.1)
    simp only [sub_zero, zero_sub, abs_neg] at hh
    change |(c.coords μ y).1 - (c.coords μ x).1 - (z'.1 - z.1)| ≤ e
    rw [show (c.coords μ y).1 - (c.coords μ x).1 - (z'.1 - z.1) =
      ((c.coords μ y).1 - z'.1) - ((c.coords μ x).1 - z.1) by ring]
    linarith only [hh, hx.1, hy.1]
  · have hh := abs_sub_le ((c.coords μ y).2 - z'.2) 0 ((c.coords μ x).2 - z.2)
    simp only [sub_zero, zero_sub, abs_neg] at hh
    change |(c.coords μ y).2 - (c.coords μ x).2 - (z'.2 - z.2)| ≤ e
    rw [show (c.coords μ y).2 - (c.coords μ x).2 - (z'.2 - z.2) =
      ((c.coords μ y).2 - z'.2) - ((c.coords μ x).2 - z.2) by ring]
    linarith only [hh, hx.2, hy.2]

private theorem apBlock_anchor_near (c : ApertureChart) (μ : PtNorm 1) (z : ℝ × ℝ) :
    |(c.coords μ (c.anchor μ z)).1 - z.1| ≤ 1 / c.length ∧
    |(c.coords μ (c.anchor μ z)).2 - z.2| ≤ (1 + |c.slope|) / c.width μ := by
  have hh := apBlock_anchor_delta c μ 0 z
  have hzero : c.anchor μ 0 = 0 := by simp [ApertureChart.anchor, vtx]; rfl
  have hcoords : c.coords μ 0 = 0 := by simp [ApertureChart.coords, vtxY]
  simpa only [hzero, hcoords, sub_zero, Prod.fst_zero, Prod.snd_zero] using hh

private noncomputable def apBlockStepBound (R r : ℝ) (full : Bool) : ℝ :=
  if full then R * (1 / 2 - 7 * r) else -10 * R

private theorem apBlock_backward_cost_ge (c : ApertureChart) (μ : PtNorm 1) (R : ℝ)
    (hR : 10 ≤ R) (z z' : ℝ × ℝ) (full : Bool)
    (ht : |z'.1 - z.1| ≤ 2) (hs : |z'.2 - z.2| ≤ R + 2)
    (hback : z'.1 - z.1 < -1 / 20)
    (hα : 1000 * (R + 3) * (|c.secant μ| * c.width μ / c.Q + 1) ≤
      c.length * slopeCost μ c.slope / c.Q)
    {x y : Vertex 1} (hx : x ∈ c.cell μ z (1 / 1000)) (hy : y ∈ c.cell μ z' (1 / 1000))
    {cost : ℝ} (hc : 0 ≤ cost) :
    apBlockStepBound R (z'.1 - z.1) full ≤ c.reduced μ (c.secant μ) x y cost := by
  let d := c.coords μ y - c.coords μ x
  let α := c.length * slopeCost μ c.slope / c.Q
  let β := c.secant μ * c.width μ / c.Q
  have hd := apBlock_abs_coord_delta_le c μ hx hy
  have ht' : d.1 ≤ -1 / 25 := by
    linarith only [(abs_le.mp hd.1).2, hback]
  have hs' : |d.2| ≤ R + 3 := by
    have hh := abs_sub_le d.2 (z'.2 - z.2) 0
    simp only [sub_zero] at hh
    linarith only [hh, hd.2, hs]
  have hα₀ : 0 ≤ α := div_nonneg
    (mul_nonneg c.length_pos.le (apply_nonneg _ _)) c.Q_pos.le
  have hβ : |β| = |c.secant μ| * c.width μ / c.Q := by
    dsimp [β]
    rw [abs_div, abs_mul, abs_of_pos c.Q_pos, abs_of_pos (c.width_pos μ)]
  rw [← hβ] at hα
  have hl : β * d.2 ≤ |β| * (R + 3) := by
    calc
      _ ≤ |β * d.2| := le_abs_self _
      _ = |β| * |d.2| := abs_mul _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left hs' (abs_nonneg _)
  have he : c.reduced μ (c.secant μ) x y cost = cost / c.Q - α * d.1 - β * d.2 := by
    dsimp only [α, β, d]
    rw [aperture_coords_sub_fst, aperture_coords_sub_snd]
    unfold ApertureChart.reduced ApertureChart.linear
    field_simp [c.length_pos.ne', (c.width_pos μ).ne', c.Q_pos.ne']
    ring
  have hb : 15 * R ≤ c.reduced μ (c.secant μ) x y cost := by
    have hh := mul_le_mul_of_nonneg_left ht' hα₀
    have hh' := mul_le_mul_of_nonneg_right hα (show 0 ≤ (1 : ℝ) / 25 by norm_num)
    rw [he]
    nlinarith only [hh, hh', hl, hR, abs_nonneg β,
      mul_nonneg (abs_nonneg β) (show 0 ≤ R by linarith only [hR]), div_nonneg hc c.Q_pos.le]
  refine le_trans ?_ hb
  cases full with
  | false => simp only [apBlockStepBound, Bool.false_eq_true, ite_false]; linarith only [hR]
  | true =>
    simp only [apBlockStepBound, ite_true]
    exact (mul_le_mul_of_nonneg_left
      (show 1 / 2 - 7 * (z'.1 - z.1) ≤ 15 by linarith only [(abs_le.mp ht).1])
      (by linarith only [hR])).trans_eq (mul_comm _ _)

private theorem apBlock_forward_shape_ge (c : ApertureChart) (μ : PtNorm 1)
    {R r y : ℝ} (full : Bool) (hR : 10 ≤ R) (hr : -1 / 20 ≤ r)
    (hfull : full = true → 1 ≤ |r| + 1 / 1000 ∨ R ≤ |y| + 1 / 1000)
    (d : ℝ × ℝ) (hd₁ : |d.1 - (r + 1 / 10)| ≤ 1 / 1000)
    (hd₂ : |d.2 - y| ≤ 1 / 1000) (hd₃ : d.1 ≤ 3) :
    apBlockStepBound R r full ≤ c.shape μ (c.secant μ) d := by
  have hd : 0 < d.1 := by linarith only [(abs_le.mp hd₁).1, hr]
  have H := apBlock_shape_secant_ge c μ hd d.2
  rw [Prod.mk.eta] at H
  cases full with
  | false =>
    simp only [apBlockStepBound, Bool.false_eq_true, ite_false]
    linarith only [H.1, hd₃, hR]
  | true =>
    simp only [apBlockStepBound, ite_true]
    by_cases h : r ≤ 1 / 3
    · have hsmall : |r| ≤ 1 / 3 := abs_le.mpr ⟨by linarith only [hr], h⟩
      have hy : R ≤ |y| + 1 / 1000 :=
        (hfull rfl).resolve_left (by linarith only [hsmall])
      have hh := abs_sub_abs_le_abs_sub y d.2
      rw [abs_sub_comm y d.2] at hh
      have hR' : R - 1 / 500 ≤ |d.2| := by linarith only [hy, hh, hd₂]
      have hp := H.2 (by linarith only [hR', hR, hd₃])
      have hle : R * (1 / 2 - 7 * r) ≤ R * (17 / 20) :=
        mul_le_mul_of_nonneg_left (by linarith only [hr]) (by linarith only [hR])
      linarith only [hle, hp, hR', hR]
    · have hle : R * (1 / 2 - 7 * r) ≤ R * (-1) :=
        mul_le_mul_of_nonneg_left (by linarith only [le_of_not_ge h]) (by linarith only [hR])
      linarith only [hle, H.1, hd₃, hR]

private theorem apBlock_connector_cell (c : ApertureChart) (μ : PtNorm 1) (P : Measure (Config 1))
    (z : ℝ × ℝ) (back : Bool) (C v : ℝ)
    (hL : 1 / c.length ≤ 1 / 1000)
    (hW : (1 + |c.slope|) / c.width μ ≤ 1 / 1000)
    (htrial : let o := c.anchor μ (z.1 + (if back then 1 / 20 else -(1 / 20)), z.2)
      P {ω | ∃ q : Vertex 1, |scCoordR c.length q - 1 / 20| ≤ (1 / 8) * (1 / 20) ∧
        |scCoordY c.slope (c.width μ) q| ≤ (1 / 8) * (1 / 20) ∧
        C * c.Q * v < (passageTime ω o (if back then o - q else o + q) : ℝ) -
          scLinear μ c.slope (c.secant μ) q} ≤ ENNReal.ofReal (Real.exp (-v))) :
    let o := c.anchor μ (z.1 + (if back then 1 / 20 else -(1 / 20)), z.2)
    P {ω | ∃ x ∈ c.cell μ z (1 / 1000), C * v <
      if back then c.reduced μ (c.secant μ) x o (passageTime ω x o : ℝ)
      else c.reduced μ (c.secant μ) o x (passageTime ω o x : ℝ)} ≤
        ENNReal.ofReal (Real.exp (-v)) := by
  let z₀ : ℝ × ℝ := (z.1 + (if back then 1 / 20 else -(1 / 20)), z.2)
  let o := c.anchor μ z₀
  have ho := apBlock_anchor_near c μ z₀
  refine (measure_mono ?_).trans htrial
  rintro ω ⟨x, hx, hω⟩
  let l := if back then x else o
  let r := if back then o else x
  let d := r - l
  have hlin : scLinear μ c.slope (c.secant μ) d = c.linear μ (c.secant μ) l r := by
    simp only [scLinear, ApertureChart.linear, d, Prod.fst_sub, Prod.snd_sub, Pi.sub_apply,
      Int.cast_sub, vtxY]
  have hcost : passageTime ω o (if back then o - d else o + d) = passageTime ω l r := by
    cases back <;> simp only [d, l, r, Bool.false_eq_true, ite_false, ite_true]
    · rw [show o + (x - o) = x by abel]
    · rw [sub_sub_cancel, passageTime_symm]
  have hR : scCoordR c.length d = (c.coords μ r - c.coords μ l).1 := by
    rw [aperture_coords_sub_fst]
    simp only [scCoordR, d, Prod.fst_sub, Int.cast_sub]
  have hY : scCoordY c.slope (c.width μ) d = (c.coords μ r - c.coords μ l).2 := by
    rw [aperture_coords_sub_snd]
    simp only [scCoordY, d, Prod.fst_sub, Prod.snd_sub, Pi.sub_apply, Int.cast_sub, vtxY]
  refine ⟨d, ?_, ?_, ?_⟩
  · rw [hR]
    have h₀ := abs_le.mp (ho.1.trans hL)
    have h₁ := abs_le.mp hx.1
    apply abs_le.mpr
    cases back <;> dsimp [l, r, z₀, o] at h₀ ⊢ <;>
      constructor <;> linarith only [h₀.1, h₀.2, h₁.1, h₁.2]
  · rw [hY]
    have h₀ := abs_le.mp (ho.2.trans hW)
    have h₁ := abs_le.mp hx.2
    apply abs_le.mpr
    cases back <;> dsimp [l, r, z₀, o] at h₀ ⊢ <;>
      constructor <;> linarith only [h₀.1, h₀.2, h₁.1, h₁.2]
  · rw [hlin, hcost]
    have hlt : C * v < c.reduced μ (c.secant μ) l r (passageTime ω l r : ℝ) := by
      cases back <;> exact hω
    exact (by
      rw [ApertureChart.reduced, lt_div_iff₀ c.Q_pos] at hlt
      convert hlt using 1
      ring)

private theorem apBlock_extended_slope (c : ApertureChart) (μ : PtNorm 1) {R B t₀ : ℝ}
    (hR : 10 ≤ R) (_hB : 0 ≤ B)
    (ht : |c.slope| ≤ 3 / 2) (hnear : |c.slope - t₀| ≤ c.length ^ (-(1 : ℝ) / 3))
    (hw : c.width μ / c.length ≤ B * c.length ^ (-(1 : ℝ) / 3))
    (hw' : 40 * (R + 3) * (c.width μ / c.length) ≤ 1 / 2)
    (x y : Vertex 1)
    (hx : 1 / 40 ≤ (c.coords μ y - c.coords μ x).1)
    (hX : (c.coords μ y - c.coords μ x).1 ≤ 3)
    (hy : |(c.coords μ y - c.coords μ x).2| ≤ R + 3) :
    let n := (y.1 - x.1).toNat
    let j := vtxY y - vtxY x
    1 ≤ n ∧ y - x = vtx n j ∧ |(j : ℝ)| ≤ 2 * n ∧ (n : ℝ) ≤ 3 * c.length ∧
      |(j : ℝ) / n - t₀| ≤ (1 + 40 * B) * (R + 3) * c.length ^ (-(1 : ℝ) / 3) := by
  dsimp only
  let n := (y.1 - x.1).toNat
  let j := vtxY y - vtxY x
  let τ := (j : ℝ) / n
  let d := c.coords μ y - c.coords μ x
  have hd : 0 < d.1 := by linarith only [hx]
  have hd' : d.1 = ((y.1 : ℝ) - x.1) / c.length := aperture_coords_sub_fst c μ x y
  have hax : x.1 < y.1 := by
    rw [hd', lt_div_iff₀ c.length_pos, zero_mul] at hd
    exact_mod_cast sub_pos.mp hd
  have hnZ : (n : ℤ) = y.1 - x.1 := Int.toNat_of_nonneg (sub_nonneg.mpr hax.le)
  have hn : 1 ≤ n := by omega
  have hnR : (n : ℝ) = (y.1 : ℝ) - x.1 := by exact_mod_cast hnZ
  have hdR : d.1 = n / c.length := by rw [hd', hnR]
  have hN : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (show n ≠ 0 by omega)
  have hj : (j : ℝ) = (vtxY y : ℝ) - vtxY x := Int.cast_sub _ _
  have hs : τ - c.slope = (c.width μ / c.length) * (d.2 / d.1) := by
    dsimp only [τ, d]
    rw [aperture_coords_sub_fst, aperture_coords_sub_snd, ← hnR, ← hj]
    field_simp [c.length_pos.ne', (c.width_pos μ).ne', hN.ne']
  have hu : |τ - c.slope| ≤ 40 * (R + 3) * (c.width μ / c.length) := by
    rw [hs, abs_mul, abs_of_nonneg (div_nonneg (c.width_pos μ).le c.length_pos.le),
      abs_div, abs_of_pos hd]
    rw [mul_comm (40 * (R + 3))]
    apply mul_le_mul_of_nonneg_left _ (div_nonneg (c.width_pos μ).le c.length_pos.le)
    apply (div_le_iff₀ hd).mpr
    have hh := mul_le_mul_of_nonneg_left (show 1 / 40 ≤ d.1 from hx) (show 0 ≤ 40 * (R + 3) by
      positivity)
    linarith only [hh, hy]
  have hτ : |τ| ≤ 2 := by
    have hh := abs_sub_le τ c.slope 0
    simp only [sub_zero] at hh
    linarith only [hh, ht, hu, hw']
  refine ⟨hn, ?_, ?_, ?_, ?_⟩
  · rw [hnZ]
    exact (scCell_vtx_self (y - x)).symm
  · rwa [show |τ| = |(j : ℝ)| / n by dsimp [τ]; rw [abs_div, abs_of_pos hN],
      div_le_iff₀ hN] at hτ
  · rw [hdR] at hX
    exact (div_le_iff₀ c.length_pos).1 hX
  · have hh := abs_sub_le τ c.slope t₀
    have hww := mul_le_mul_of_nonneg_left hw (show 0 ≤ 40 * (R + 3) by positivity)
    have hd := le_mul_of_one_le_left (Real.rpow_nonneg c.length_pos.le (-(1 : ℝ) / 3))
      (show 1 ≤ R + 3 by linarith only [hR])
    dsimp only [τ] at hu hh
    nlinarith only [hh, hu, hww, hd, hnear]

private theorem apBlock_piece_lower_tail
    (F : Measure ℝ≥0) [IsProbabilityMeasure F] (P : Measure (Config 1)) (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (c : ApertureChart) (t₀ A B C R : ℝ)
    (hA : 0 < A) (hB : 0 ≤ B) (hC : 0 < C) (hR : 10 ≤ R)
    (hQ : c.Q = c.length ^ ((1 : ℝ) / 3)) (ht : |c.slope| ≤ 3 / 2)
    (hnear : |c.slope - t₀| ≤ c.length ^ (-(1 : ℝ) / 3))
    (hw : c.width μ / c.length ≤ B * c.length ^ (-(1 : ℝ) / 3))
    (hw' : 40 * (R + 3) * (c.width μ / c.length) ≤ 1 / 2)
    (hL : 1 / c.length ≤ 1 / 1000)
    (hW : (1 + |c.slope|) / c.width μ ≤ 1 / 1000)
    (hα : 1000 * (R + 3) * (|c.secant μ| * c.width μ / c.Q + 1) ≤
      c.length * slopeCost μ c.slope / c.Q)
    (htail : ∀ (n : ℕ), 1 ≤ n → ∀ y : ℤ, |(y : ℝ)| ≤ 2 * n → ∀ v : ℝ, 1 ≤ v →
      P {ω | A * apertureQ t₀ n ((y : ℝ) / n) v <
        |(passageTime ω 0 (vtx n y) : ℝ) - n * slopeCost μ ((y : ℝ) / n)|} ≤
          ENNReal.ofReal (Real.exp (-v)))
    (hconnector : ∀ (o : Vertex 1) (back : Bool) (v : ℝ), 1 ≤ v →
      P {ω | ∃ q : Vertex 1, |scCoordR c.length q - 1 / 20| ≤ (1 / 8) * (1 / 20) ∧
        |scCoordY c.slope (c.width μ) q| ≤ (1 / 8) * (1 / 20) ∧
        C * c.Q * v < (passageTime ω o (if back then o - q else o + q) : ℝ) -
          scLinear μ c.slope (c.secant μ) q} ≤ ENNReal.ofReal (Real.exp (-v)))
    (z z' : ℝ × ℝ) (full : Bool) (v : ℝ) (hv : 1 ≤ v)
    (hz₁ : |z'.1 - z.1| ≤ 2) (hz₂ : |z'.2 - z.2| ≤ R + 2)
    (hfull : full = true → 1 ≤ |z'.1 - z.1| + 1 / 1000 ∨ R ≤ |z'.2 - z.2| + 1 / 1000) :
    let M := 2 * C + A * (3 ^ ((1 : ℝ) / 3) + 3 ^ ((8 : ℝ) / 15) * (1 + 40 * B) ^ ((3 : ℝ) / 5))
    P {ω | ∃ x ∈ c.cell μ z (1 / 1000), ∃ y ∈ c.cell μ z' (1 / 1000),
      c.reduced μ (c.secant μ) x y (passageTime ω x y : ℝ) <
        apBlockStepBound R (z'.1 - z.1) full - M * (R + 3) ^ ((3 : ℝ) / 5) * v} ≤
      ENNReal.ofReal (3 * Real.exp (-v)) := by
  dsimp only
  let L := A * (3 ^ ((1 : ℝ) / 3) + 3 ^ ((8 : ℝ) / 15) * (1 + 40 * B) ^ ((3 : ℝ) / 5))
  let G := (R + 3) ^ ((3 : ℝ) / 5)
  let M := 2 * C + L
  have hv₀ := zero_le_one.trans hv
  have hL₀ : 0 ≤ L := by dsimp [L]; positivity
  have hG : 1 ≤ G := Real.one_le_rpow (by linarith only [hR]) (by norm_num)
  have hM : 0 ≤ M := by dsimp [M]; positivity
  let b := c.secant μ
  by_cases hback : z'.1 - z.1 < -1 / 20
  · have he : {ω | ∃ x ∈ c.cell μ z (1 / 1000), ∃ y ∈ c.cell μ z' (1 / 1000),
          c.reduced μ b x y (passageTime ω x y : ℝ) <
            apBlockStepBound R (z'.1 - z.1) full - M * G * v} = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      rintro ω ⟨x, hx, y, hy, hω⟩
      have hh := apBlock_backward_cost_ge c μ R hR z z' full hz₁ hz₂ hback hα hx hy
        (show 0 ≤ (passageTime ω x y : ℝ) by positivity)
      exact (not_lt_of_ge hh) (hω.trans_le (sub_le_self _ (by positivity)))
    rw [he, measure_empty]
    exact zero_le
  · let z₀ : ℝ × ℝ := (z.1 - 1 / 20, z.2)
    let z₁ : ℝ × ℝ := (z'.1 + 1 / 20, z'.2)
    let u := c.anchor μ z₀
    let w := c.anchor μ z₁
    let d := c.coords μ w - c.coords μ u
    have hdelta := apBlock_anchor_delta c μ z₀ z₁
    have hd₁ : |d.1 - (z'.1 - z.1 + 1 / 10)| ≤ 1 / 1000 := by
      have he : z₁.1 - z₀.1 = z'.1 - z.1 + 1 / 10 := by dsimp [z₀, z₁]; ring
      rw [← he]
      exact hdelta.1.trans hL
    have hd₂ : |d.2 - (z'.2 - z.2)| ≤ 1 / 1000 := hdelta.2.trans hW
    have hd₀ : 1 / 40 ≤ d.1 := by linarith only [(abs_le.mp hd₁).1, le_of_not_gt hback]
    have hd₃ : d.1 ≤ 3 := by linarith only [(abs_le.mp hd₁).2, (abs_le.mp hz₁).2]
    have hdy : |d.2| ≤ R + 3 := by
      have hh := abs_sub_le d.2 (z'.2 - z.2) 0
      simp only [sub_zero] at hh
      linarith only [hh, hd₂, hz₂]
    have hshape := apBlock_forward_shape_ge c μ full hR (le_of_not_gt hback) hfull d hd₁ hd₂ hd₃
    let n := (w.1 - u.1).toNat
    let j := vtxY w - vtxY u
    obtain ⟨hn, he, hj, hns, hnear'⟩ :=
      apBlock_extended_slope c μ hR hB ht hnear hw hw' u w hd₀ hd₃ hdy
    have htail' := measure_apertureQ_lt_abs_residual_translate F P hP μ t₀ A htail u w he hn hj hv
    have hQ' := apertureQ_le_block_scale (Nat.cast_nonneg n) c.length_pos
      (by norm_num : (0 : ℝ) ≤ 3) (by positivity : 0 ≤ (1 + 40 * B) * (R + 3)) hv hns hnear'
    have hthreshold : A * apertureQ t₀ n ((j : ℝ) / n) v ≤ L * G * c.Q * v := by
      rw [Real.mul_rpow (by positivity) (show 0 ≤ R + 3 by linarith only [hR]), ← hQ] at hQ'
      refine (mul_le_mul_of_nonneg_left hQ' hA.le).trans ?_
      dsimp only [L, G]
      have h := le_mul_of_one_le_right (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 3) (1 / 3)) hG
      have hh := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left h hA.le) c.Q_pos.le) hv₀
      dsimp only [G] at hh
      nlinarith only [hh]
    let E := {ω | ∃ x ∈ c.cell μ z (1 / 1000), C * v <
      c.reduced μ b u x (passageTime ω u x : ℝ)}
    let E' := {ω | ∃ y ∈ c.cell μ z' (1 / 1000), C * v <
      c.reduced μ b y w (passageTime ω y w : ℝ)}
    let H := {ω | A * apertureQ t₀ n ((j : ℝ) / n) v <
      |(passageTime ω u w : ℝ) - μ.val (point w - point u)|}
    have hE : P E ≤ ENNReal.ofReal (Real.exp (-v)) := by
      simpa only [Bool.false_eq_true, ite_false, E, z₀, u, sub_eq_add_neg, b] using
        apBlock_connector_cell c μ P z false C v hL hW (hconnector u false v hv)
    have hE' : P E' ≤ ENNReal.ofReal (Real.exp (-v)) := by
      simpa only [ite_true, E', z₁, w, b] using
        apBlock_connector_cell c μ P z' true C v hL hW (hconnector w true v hv)
    refine (measure_mono (t := (E ∪ E') ∪ H) ?_).trans ((measure_union_le _ _).trans
      ((add_le_add ((measure_union_le _ _).trans (add_le_add hE hE')) htail').trans ?_))
    · rintro ω ⟨x, hx, y, hy, hω⟩
      by_contra hn
      have hn₁ : ω ∉ E := fun h => hn (Or.inl (Or.inl h))
      have hn₂ : ω ∉ E' := fun h => hn (Or.inl (Or.inr h))
      have hn₃ : ω ∉ H := fun h => hn (Or.inr h)
      have hh₁ := le_of_not_gt (fun h => hn₁ ⟨x, hx, h⟩)
      have hh₂ := le_of_not_gt (fun h => hn₂ ⟨y, hy, h⟩)
      have hh₃ : |(passageTime ω u w : ℝ) - μ.val (point w - point u)| ≤ L * G * c.Q * v :=
        (le_of_not_gt hn₃).trans hthreshold
      have hh₃' : -(L * G * v) ≤
          ((passageTime ω u w : ℝ) - μ.val (point w - point u)) / c.Q := by
        apply (le_div_iff₀ c.Q_pos).mpr
        have h := (abs_le.mp hh₃).1
        nlinarith only [h]
      have hh := aperture_reduced_triangle c μ b ω u x w
      have hh' := aperture_reduced_triangle c μ b ω x y w
      rw [aperture_reduced_eq_shape_add] at hh
      have hh₄ := mul_le_mul_of_nonneg_right
        (le_mul_of_one_le_right hC.le hG) hv₀
      change c.reduced μ b x y (passageTime ω x y : ℝ) <
        apBlockStepBound R (z'.1 - z.1) full - M * G * v at hω
      dsimp only [M] at hω
      linarith only [hh, hh', hh₁, hh₂, hh₃', hh₄, hshape, hω]
    · rw [← ENNReal.ofReal_add (by positivity) (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      ring_nf
      exact le_rfl

private theorem apBlock_telescope {m : ℕ} (f : Fin (m + 1) → ℝ) :
    (∑ i : Fin m, (f i.succ - f i.castSucc)) = f (Fin.last m) - f 0 := by
  induction m with
  | zero => simp [show Fin.last 0 = 0 by rfl]
  | succ m ih =>
    rw [Fin.sum_univ_succ]
    have he := ih (fun i => f i.succ)
    simp only [Fin.succ_last] at he
    rw [show (∑ i : Fin m, (f i.succ.succ - f i.succ.castSucc)) =
      ∑ i : Fin m, (f i.succ.succ - f i.castSucc.succ) by
        apply Finset.sum_congr rfl
        intro i _
        rw [Fin.castSucc_succ], he]
    simp only [Fin.castSucc_zero]
    ring_nf
private theorem apBlock_sum_reduced (c : ApertureChart) (μ : PtNorm 1) (b : ℝ)
    {x y : Vertex 1} (p : (latticeGraph 1).Walk x y) (ω : Config 1)
    {m : ℕ} (cut : Fin (m + 1) → ℕ) (hcut : StrictMono cut) (hzero : cut 0 = 0) :
    (∑ i : Fin m, c.reduced μ b (p.getVert (cut i.castSucc)) (p.getVert (cut i.succ))
      (walkCost ω (apertureWalkPiece p (cut i.castSucc) (cut i.succ) (hcut
        Fin.castSucc_lt_succ).le) : ℝ)) +
        c.reduced μ b (p.getVert (cut (Fin.last m))) y (walkCost ω (p.drop (cut (Fin.last m))) : ℝ)
          =
      c.reduced μ b x y (walkCost ω p : ℝ) := by
  let f (i : ℕ) := c.reduced μ b (p.getVert i) y (walkCost ω (p.drop i) : ℝ)
  have he (i : Fin m) :
      c.reduced μ b (p.getVert (cut i.castSucc)) (p.getVert (cut i.succ))
        (walkCost ω (apertureWalkPiece p (cut i.castSucc) (cut i.succ) (hcut
          Fin.castSucc_lt_succ).le) : ℝ) =
        f (cut i.castSucc) - f (cut i.succ) := by
    have hc := apertureWalkPiece_cost_add p ω (hcut (Fin.castSucc_lt_succ (i := i))).le
    dsimp [f]
    unfold ApertureChart.reduced ApertureChart.linear
    rw [← sub_div]
    congr 1
    linarith only [hc]
  simp_rw [he]
  have hs : (∑ i : Fin m, (f (cut i.castSucc) - f (cut i.succ))) =
      f (cut 0) - f (cut (Fin.last m)) := by
    have hh := apBlock_telescope (fun i => -f (cut i))
    simpa only [neg_sub_neg] using hh
  rw [hs, sub_add_cancel]
  rw [hzero]
  simp [f, CurvatureVariance.Infra.Geodesics.walkCost_copy]

private noncomputable def apBlockLabel (z : ℝ × ℝ) : ℤ × ℤ :=
  (round (1000 * z.1), round (1000 * z.2))

private noncomputable def apBlockCenter (p : ℤ × ℤ) : ℝ × ℝ :=
  ((p.1 : ℝ) / 1000, (p.2 : ℝ) / 1000)

private theorem apBlock_label_mem (c : ApertureChart) (μ : PtNorm 1) (x : Vertex 1) :
    x ∈ c.cell μ (apBlockCenter (apBlockLabel (c.coords μ x))) (1 / 1000) := by
  have he (z : ℝ) : |z - (round (1000 * z) : ℝ) / 1000| ≤ 1 / 1000 / 2 := by
    rw [show z - (round (1000 * z) : ℝ) / 1000 = (1000 * z - round (1000 * z)) / 1000 by ring,
      abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 1000), div_le_iff₀ (by norm_num : (0 : ℝ) <
        1000)]
    convert abs_sub_round (1000 * z) using 1
    norm_num
  exact ⟨he _, he _⟩

private theorem apBlock_center_incr (p q : ℤ × ℤ) :
    (apBlockCenter q - apBlockCenter p).1 = ((q.1 - p.1 : ℤ) : ℝ) / 1000 ∧
    (apBlockCenter q - apBlockCenter p).2 = ((q.2 - p.2 : ℤ) : ℝ) / 1000 := by
  simp only [apBlockCenter, Prod.fst_sub, Prod.snd_sub, Int.cast_sub, sub_div, and_self]

private theorem apBlock_lower_cover (P : Measure (Config 1)) (μ : PtNorm 1) (c : ApertureChart)
    {R : ℕ} (hR : 10 ≤ R) {k : ℝ} (hk : 1 ≤ k)
    (hL : 1 / c.length ≤ 1 / 1000) (hW : max 1 |c.slope| / c.width μ ≤ 1 / 1000)
    {u w : Vertex 1} (hu : c.coords μ u = (0, 0)) (hw : c.coords μ w = (k, 0))
    (hpath : ∀ᵐ ω ∂P, ∃ γ : (latticeGraph 1).Walk u w, γ.IsPath ∧
      walkCost ω γ = passageTime ω u w) :
    let V : ℤ := 1000 * ((R : ℤ) + 2)
    let I (m : ℕ) := ApertureBlockList 2000 V m
    let z {m : ℕ} (p : I m) (i : Fin (m + 1)) := apBlockCenter (p.val i)
    let full {m : ℕ} (i : Fin m) : Bool := decide (i.val + 1 < m)
    let Mark {m : ℕ} (p : I m) := ∀ i : Fin m, full i = true →
      1 ≤ |(z p i.succ).1 - (z p i.castSucc).1| + 1 / 1000 ∨
        (R : ℝ) ≤ |(z p i.succ).2 - (z p i.castSucc).2| + 1 / 1000
    let L {m : ℕ} (p : I m) (i : Fin m) :=
      apBlockStepBound R ((z p i.succ).1 - (z p i.castSucc).1) (full i)
    let X {m : ℕ} (p : I m) (i : Fin m) := c.cell μ (z p i.castSucc) (1 / 1000)
    let Y {m : ℕ} (p : I m) (i : Fin m) := c.cell μ (z p i.succ) (1 / 1000)
    let B {m : ℕ} (p : I m) (i : Fin m) (x y : Vertex 1) :=
      c.linear μ (c.secant μ) x y + c.Q * L p i
    let threshold (m : ℕ) := c.Q * ((R : ℝ) * m / 2 + (R : ℝ) * k)
    let E (m : ℕ) (p : I m) : Set (Config 1) :=
      if Mark p then {ω | ∃ w, ApertureBlockCertificate (X p) (Y p) (B p) w ∧
        threshold m < ∑ i, apertureBlockWitnessLoss 1 0 ω (w i)} else ∅
    (0 < (R : ℝ)) →
    (∀ {m : ℕ} (p : I m) (i : Fin m),
      |(z p i.succ).1 - (z p i.castSucc).1| ≤ 2 ∧
        |(z p i.succ).2 - (z p i.castSucc).2| ≤ (R : ℝ) + 2) →
    {ω | c.reduced μ (c.secant μ) u w (passageTime ω u w : ℝ) < -(33 * R * k)} ≤ᵐ[P]
      ⋃ m, ⋃ p : I m, E m p := by
  classical
  intro V I z full Mark L X Y B threshold E hR₀ hinc
  filter_upwards [hpath] with ω ⟨γ, hγ, hcost⟩ hω
  obtain ⟨m, cut, hc, hzero, hlast, hsteps⟩ :=
    exists_aperture_cuts_to_end μ c 1 R zero_lt_one hR₀ γ
  have hm : 0 < m := by
    by_contra! h
    have hz : m = 0 := by omega
    subst m
    have he : γ.length = 0 := by
      rw [show Fin.last 0 = 0 from rfl, hzero] at hlast
      exact hlast.symm
    have huv : u = w := by
      have h := γ.getVert_length
      rw [he, SimpleGraph.Walk.getVert_zero] at h
      exact h
    rw [huv, hw] at hu
    exact (by linarith only [congrArg Prod.fst hu, hk] : False)
  let v (i : Fin (m + 1)) := γ.getVert (cut i)
  let p₀ (i : Fin (m + 1)) := apBlockLabel (c.coords μ (v i))
  have hp₀ : p₀ 0 = 0 := by
    simp only [p₀, v, hzero, SimpleGraph.Walk.getVert_zero, hu, apBlockLabel,
      mul_zero, round_zero, Prod.zero_eq_mk]
  have hv (i : Fin (m + 1)) :
      v i ∈ c.cell μ (apBlockCenter (p₀ i)) (1 / 1000) := apBlock_label_mem c μ _
  have hδ (i : Fin m) := apBlock_abs_coord_delta_le c μ (hv i.castSucc) (hv i.succ)
  have hcent (i : Fin m) :
      |(apBlockCenter (p₀ i.succ) - apBlockCenter (p₀ i.castSucc)).1| ≤ 2 ∧
      |(apBlockCenter (p₀ i.succ) - apBlockCenter (p₀ i.castSucc)).2| ≤ (R : ℝ) + 2 := by
    have hh := hsteps i
    let a := c.coords μ (v i.succ) - c.coords μ (v i.castSucc)
    let b := apBlockCenter (p₀ i.succ) - apBlockCenter (p₀ i.castSucc)
    have hd : |a.1 - b.1| ≤ 1 / 1000 ∧ |a.2 - b.2| ≤ 1 / 1000 := hδ i
    have ha₁ : |a.1| ≤ 1 + 1 / c.length := hh.2.1
    have ha₂ : |a.2| ≤ (R : ℝ) + max 1 |c.slope| / c.width μ := hh.2.2
    have h₁ := abs_sub_abs_le_abs_sub b.1 a.1
    have h₂ := abs_sub_abs_le_abs_sub b.2 a.2
    rw [abs_sub_comm b.1 a.1] at h₁
    rw [abs_sub_comm b.2 a.2] at h₂
    change |b.1| ≤ 2 ∧ |b.2| ≤ (R : ℝ) + 2
    exact ⟨by linarith only [h₁, hd.1, ha₁, hL], by linarith only [h₂, hd.2, ha₂, hW]⟩
  let p : I m := ⟨p₀, hp₀, fun i => by
    have hh := hcent i
    have he := apBlock_center_incr (p₀ i.castSucc) (p₀ i.succ)
    rw [he.1, he.2, abs_div, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 1000),
      div_le_iff₀ (by norm_num : (0 : ℝ) < 1000), div_le_iff₀ (by norm_num : (0 : ℝ) < 1000),
      ← Int.cast_abs, ← Int.cast_abs] at hh
    refine ⟨Finset.mem_Icc.mpr (abs_le.mp ?_), Finset.mem_Icc.mpr (abs_le.mp ?_)⟩
    · exact_mod_cast hh.1
    · exact_mod_cast (show |(((p₀ i.succ).2 - (p₀ i.castSucc).2 : ℤ) : ℝ)| ≤
          (1000 : ℝ) * ((R : ℝ) + 2) by
        rw [← Int.cast_abs]; linarith only [hh.2])⟩
  have hmark : Mark p := by
    intro i hi
    have hi' : i.succ < Fin.last m := of_decide_eq_true hi
    have hneq : cut i.succ ≠ γ.length := by rw [← hlast]; exact (hc hi').ne
    let a := c.coords μ (v i.succ) - c.coords μ (v i.castSucc)
    let b := z p i.succ - z p i.castSucc
    have hd : |a.1 - b.1| ≤ 1 / 1000 ∧ |a.2 - b.2| ≤ 1 / 1000 := hδ i
    have hh : 1 ≤ |a.1| ∨ (R : ℝ) ≤ |a.2| := (hsteps i).1.resolve_left hneq
    change 1 ≤ |b.1| + 1 / 1000 ∨ (R : ℝ) ≤ |b.2| + 1 / 1000
    rcases hh with h | h
    · exact Or.inl (by linarith only [h, abs_sub_abs_le_abs_sub a.1 b.1, hd.1])
    · exact Or.inr (by linarith only [h, abs_sub_abs_le_abs_sub a.2 b.2, hd.2])
  let γ' (i : Fin m) := apertureWalkPiece γ (cut i.castSucc) (cut i.succ) (hc
    Fin.castSucc_lt_succ).le
  have hγ' (i : Fin m) := apertureWalkPiece_isPath hγ (hc (Fin.castSucc_lt_succ (i := i))).le
  let witness (i : Fin m) := (walkEdgeFinset (γ' i), B p i (v i.castSucc) (v i.succ))
  have hcert : ApertureBlockCertificate (X p) (Y p) (B p) witness := by
    refine ⟨?_, fun i => apertureCheapWitness_of_path (γ' i) (hγ' i) (hv _) (hv _)⟩
    have hpair (i j : Fin m) (hij : i < j) : Disjoint (witness i).1 (witness j).1 :=
      apertureWalkPiece_disjoint_finset hγ (hc Fin.castSucc_lt_succ).le
        (hc.monotone (show i.succ ≤ j.castSucc from Nat.succ_le_of_lt hij))
        (hc Fin.castSucc_lt_succ).le
    intro i j hij
    rcases lt_or_gt_of_ne hij with h | h
    · exact hpair i j h
    · exact (hpair j i h).symm
  refine mem_iUnion.mpr ⟨m, mem_iUnion.mpr ⟨p, ?_⟩⟩
  simp only [E, ite_eq_left hmark, mem_ofPred_eq]
  refine ⟨witness, hcert, ?_⟩
  have hdet : (R : ℝ) * m / 2 - 32 * (R : ℝ) * k ≤ ∑ i, L p i := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
    let f (i : Fin (m + 2)) := (z p i).1
    have hf₀ : f 0 = 0 := by simp [f, z, p, hp₀, apBlockCenter]
    have hf₁ : f (Fin.last (m + 1)) ≤ k + 1 / 1000 := by
      have hh := (abs_le.mp (hv (Fin.last (m + 1))).1).1
      rw [show v (Fin.last (m + 1)) = w by simp [v, hlast], hw] at hh
      linarith only [hh]
    have hf₂ : f (Fin.last m).castSucc ≤ k + 2 + 1 / 1000 := by
      have hh := (abs_le.mp (hinc p (Fin.last m)).1).1
      rw [Fin.succ_last] at hh
      linarith only [hh, hf₁]
    rw [Fin.sum_univ_castSucc]
    have hstep (i : Fin m) : L p i.castSucc = (R : ℝ) * (1 / 2 -
        7 * (f i.succ.castSucc - f i.castSucc.castSucc)) := by
      simp only [L, full, Fin.val_castSucc, apBlockStepBound,
        decide_eq_true_eq, ite_eq_left (show i.val + 1 < m + 1 by omega), f, Fin.succ_castSucc]
    have hend : L p (Fin.last m) = -10 * (R : ℝ) := by simp [L, full, apBlockStepBound]
    simp_rw [hstep, hend, ← Finset.mul_sum, Finset.sum_sub_distrib,
      ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [apBlock_telescope (fun i => f i.castSucc)]
    simp only [Fin.castSucc_zero, hf₀, sub_zero, Nat.cast_succ]
    nlinarith only [mul_le_mul_of_nonneg_left hf₂ (show 0 ≤ (R : ℝ) by positivity),
      mul_le_mul_of_nonneg_left hk (show 0 ≤ (R : ℝ) by positivity), hR₀]
  have htotal := apBlock_sum_reduced c μ (c.secant μ) γ ω cut hc hzero
  rw [hlast, SimpleGraph.Walk.drop_of_length_le le_rfl,
    CurvatureVariance.Infra.Geodesics.walkCost_copy, γ.getVert_length] at htotal
  have hnil : c.reduced μ (c.secant μ) w w
      (walkCost ω (SimpleGraph.Walk.nil : (latticeGraph 1).Walk w w) : ℝ) = 0 := by
    change c.reduced μ (c.secant μ) w w 0 = 0
    simp [ApertureChart.reduced, ApertureChart.linear]
  rw [hnil, add_zero, hcost] at htotal
  have hsum' := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    le_max_right 0 (((witness i).2 - ∑ e ∈ (witness i).1, (ω e : ℝ)) / 1 - 0))
  simp only [div_one, sub_zero, Finset.sum_sub_distrib] at hsum'
  have hdiff (i : Fin m) : (witness i).2 - ∑ e ∈ (witness i).1, (ω e : ℝ) =
      c.Q * (L p i - c.reduced μ (c.secant μ) (v i.castSucc) (v i.succ) (walkCost ω (γ' i) : ℝ))
        := by
    dsimp only [witness, B]
    rw [← walkCost_eq_sum_walkEdgeFinset ω _ (hγ' i)]
    unfold ApertureChart.reduced
    field_simp [c.Q_pos.ne']
    ring
  have hh := Finset.sum_congr (show (Finset.univ : Finset (Fin m)) = Finset.univ from rfl) (fun i
    _ => hdiff i)
  rw [← Finset.mul_sum, Finset.sum_sub_distrib] at hh
  simp only [Finset.sum_sub_distrib] at hh
  change c.reduced μ (c.secant μ) u w (passageTime ω u w : ℝ) < -(33 * R * k) at hω
  simp only [apertureBlockWitnessLoss, div_one, sub_zero]
  have hb := mul_lt_mul_of_pos_left (show (R : ℝ) * m / 2 + (R : ℝ) * k <
    (∑ i, L p i) - c.reduced μ (c.secant μ) u w (passageTime ω u w : ℝ) by linarith only [hdet,
      hω])
    c.Q_pos
  rw [← htotal] at hb
  change threshold m < c.Q * ((∑ i, L p i) -
    ∑ i, c.reduced μ (c.secant μ) (v i.castSucc) (v i.succ) (walkCost ω (γ' i) : ℝ)) at hb
  exact hb.trans_le (hh.ge.trans hsum')

private theorem apBlock_lower_lists
    (P : Measure (Config 1))
    (μ : PtNorm 1) (c : ApertureChart) (R : ℕ) (hR : 10 ≤ R)
    (k A D₁ D₂ d : ℝ) (hk : 1 ≤ k) (hA : 0 < A) (hD₁ : 0 < D₁) (hD₂ : 0 < D₂) (hd : 0 < d)
    (hL : 1 / c.length ≤ 1 / 1000) (hW : max 1 |c.slope| / c.width μ ≤ 1 / 1000)
    (hgeom : (4001 * 6001 * (R : ℝ)) * (D₂ * 3) * Real.exp (-(d * (R / 2 : ℝ) / A)) ≤ 1 / 2)
    {u w : Vertex 1} (hu : c.coords μ u = (0, 0)) (hw : c.coords μ w = (k, 0))
    (hpath : ∀ᵐ ω ∂P, ∃ γ : (latticeGraph 1).Walk u w, γ.IsPath ∧ walkCost ω γ = passageTime ω u w)
    (hsum : ∀ (m : ℕ) (X Y : Fin m → Set (Vertex 1)) (B : Fin m → Vertex 1 → Vertex 1 → ℝ),
      (∀ i v, 1 ≤ v →
        P {ω | ∃ x ∈ X i, ∃ y ∈ Y i, (passageTime ω x y : ℝ) < B i x y - (A * c.Q) * v} ≤
          ENNReal.ofReal (3 * Real.exp (-v))) →
      ∀ b : ℝ, P {ω | ∃ w, ApertureBlockCertificate X Y B w ∧
        b < ∑ i, apertureBlockWitnessLoss 1 0 ω (w i)} ≤
        ENNReal.ofReal (D₁ * (D₂ * 3) ^ m * Real.exp (-(d * b / (A * c.Q)))))
    (htail : ∀ (z z' : ℝ × ℝ) (full : Bool) (v : ℝ), 1 ≤ v →
      |z'.1 - z.1| ≤ 2 → |z'.2 - z.2| ≤ (R : ℝ) + 2 →
      (full = true → 1 ≤ |z'.1 - z.1| + 1 / 1000 ∨ (R : ℝ) ≤ |z'.2 - z.2| + 1 / 1000) →
      P {ω | ∃ x ∈ c.cell μ z (1 / 1000), ∃ y ∈ c.cell μ z' (1 / 1000),
        c.reduced μ (c.secant μ) x y (passageTime ω x y : ℝ) <
          apBlockStepBound R (z'.1 - z.1) full - A * v} ≤
        ENNReal.ofReal (3 * Real.exp (-v))) :
    P {ω | c.reduced μ (c.secant μ) u w (passageTime ω u w : ℝ) < -(33 * R * k)} ≤
      ENNReal.ofReal (2 * D₁ * Real.exp (-(d * (R : ℝ) * k / A))) := by
  classical
  let V : ℤ := 1000 * ((R : ℤ) + 2)
  let I (m : ℕ) := ApertureBlockList 2000 V m
  let z {m : ℕ} (p : I m) (i : Fin (m + 1)) := apBlockCenter (p.val i)
  let full {m : ℕ} (i : Fin m) : Bool := decide (i.val + 1 < m)
  let Mark {m : ℕ} (p : I m) := ∀ i : Fin m, full i = true →
    1 ≤ |(z p i.succ).1 - (z p i.castSucc).1| + 1 / 1000 ∨
      (R : ℝ) ≤ |(z p i.succ).2 - (z p i.castSucc).2| + 1 / 1000
  let L {m : ℕ} (p : I m) (i : Fin m) :=
    apBlockStepBound R ((z p i.succ).1 - (z p i.castSucc).1) (full i)
  let X {m : ℕ} (p : I m) (i : Fin m) := c.cell μ (z p i.castSucc) (1 / 1000)
  let Y {m : ℕ} (p : I m) (i : Fin m) := c.cell μ (z p i.succ) (1 / 1000)
  let B {m : ℕ} (p : I m) (i : Fin m) (x y : Vertex 1) :=
    c.linear μ (c.secant μ) x y + c.Q * L p i
  let threshold (m : ℕ) := c.Q * ((R : ℝ) * m / 2 + (R : ℝ) * k)
  let E (m : ℕ) (p : I m) : Set (Config 1) :=
    if Mark p then {ω | ∃ w, ApertureBlockCertificate (X p) (Y p) (B p) w ∧
      threshold m < ∑ i, apertureBlockWitnessLoss 1 0 ω (w i)} else ∅
  have hRr : 10 ≤ (R : ℝ) := by exact_mod_cast hR
  have hR₀ : 0 < (R : ℝ) := by linarith only [hRr]
  have hinc {m} (p : I m) (i : Fin m) :
      |(z p i.succ).1 - (z p i.castSucc).1| ≤ 2 ∧
        |(z p i.succ).2 - (z p i.castSucc).2| ≤ (R : ℝ) + 2 := by
    have hh := p.property.2 i
    have h₁ := Finset.mem_Icc.mp hh.1
    have h₂ := Finset.mem_Icc.mp hh.2
    have he := apBlock_center_incr (p.val i.castSucc) (p.val i.succ)
    change |(apBlockCenter (p.val i.succ) - apBlockCenter (p.val i.castSucc)).1| ≤ 2 ∧ _
    rw [he.1]
    constructor
    · rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 1000), div_le_iff₀ (by norm_num : (0 : ℝ) <
      1000)]
      exact_mod_cast abs_le.mpr h₁
    · change |(apBlockCenter (p.val i.succ) - apBlockCenter (p.val i.castSucc)).2| ≤ _
      rw [he.2, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 1000),
        div_le_iff₀ (by norm_num : (0 : ℝ) < 1000), ← Int.cast_abs]
      have h := abs_le.mpr h₂
      exact_mod_cast (show |(p.val i.succ).2 - (p.val i.castSucc).2| ≤ ((R : ℤ) + 2) * 1000 by
        exact (show _ ≤ 1000 * ((R : ℤ) + 2) from h).trans_eq (mul_comm _ _))
  let η := d * (R / 2 : ℝ) / A
  let J := D₁ * Real.exp (-(d * (R : ℝ) * k / A))
  have hJ : 0 ≤ J := by dsimp [J]; positivity
  have hbound (m : ℕ) (p : I m) :
      P (E m p) ≤ ENNReal.ofReal (J * (D₂ * 3 * Real.exp (-η)) ^ m) := by
    by_cases h : Mark p
    · rw [show E m p = {ω | ∃ w, ApertureBlockCertificate (X p) (Y p) (B p) w ∧
          threshold m < ∑ i, apertureBlockWitnessLoss 1 0 ω (w i)} by simp only [E, ite_eq_left h]]
      refine (hsum m (X p) (Y p) (B p) ?_ (threshold m)).trans_eq ?_
      · intro i v hv
        refine (measure_mono ?_).trans (htail _ _ _ _ hv (hinc p i).1 (hinc p i).2 (h i))
        rintro ω ⟨x, hx, y, hy, hω⟩
        refine ⟨x, hx, y, hy, ?_⟩
        rw [ApertureChart.reduced, div_lt_iff₀ c.Q_pos]
        change (passageTime ω x y : ℝ) < c.linear μ (c.secant μ) x y +
          c.Q * L p i - (A * c.Q) * v at hω
        change _ < (L p i - A * v) * c.Q
        linarith only [hω]
      · congr 1
        dsimp only [threshold, J, η]
        rw [mul_pow (D₂ * 3), ← Real.exp_natCast_mul]
        have he : -(d * (c.Q * ((R : ℝ) * m / 2 + R * k)) / (A * c.Q)) =
            -(d * (R : ℝ) * k / A) + (m : ℝ) * -(d * ((R : ℝ) / 2) / A) := by
          field_simp [hA.ne', c.Q_pos.ne']
          ring
        rw [he, Real.exp_add]
        ring
    · simp only [E, ite_eq_right h, measure_empty, zero_le]
  have hcard (m : ℕ) : (Fintype.card (I m) : ℝ) ≤ (4001 * 6001 * (R : ℝ)) ^ m := by
    refine (Nat.cast_le.mpr (card_apertureBlockList_le 2000 V m)).trans ?_
    have hV : ((2 * V + 1).toNat : ℤ) = 2 * V + 1 := Int.toNat_of_nonneg (by dsimp [V]; positivity)
    have hV' : ((2 * V + 1).toNat : ℝ) = 2 * (1000 * ((R : ℝ) + 2)) + 1 := by
      have h : ((2 * V + 1).toNat : ℝ) = ((2 * V + 1 : ℤ) : ℝ) :=
        congrArg (fun x : ℤ => (x : ℝ)) hV
      rw [h]
      dsimp [V]
      push_cast
      ring
    push_cast
    rw [hV']
    apply pow_le_pow_left₀ (by positivity)
    nlinarith only [hRr]
  have hall (m : ℕ) : P (⋃ p : I m, E m p) ≤ ENNReal.ofReal (J * (1 / 2 : ℝ) ^ m) := by
    refine (measure_iUnion_fintype_le P (E m)).trans ?_
    refine (Finset.sum_le_sum (fun p _ => hbound m p)).trans ?_
    rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℝ≥0∞, smul_eq_mul,
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    calc
      _ ≤ (4001 * 6001 * (R : ℝ)) ^ m * (J * (D₂ * 3 * Real.exp (-η)) ^ m) :=
        mul_le_mul_of_nonneg_right (hcard m) (by positivity)
      _ = J * ((4001 * 6001 * (R : ℝ)) * (D₂ * 3) * Real.exp (-η)) ^ m := by
        rw [show (4001 * 6001 * (R : ℝ)) * (D₂ * 3) * Real.exp (-η) =
            (4001 * 6001 * (R : ℝ)) * (D₂ * 3 * Real.exp (-η)) by ring,
          mul_pow (4001 * 6001 * (R : ℝ))]
        ac_rfl
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hgeom _) hJ
  have hcover := apBlock_lower_cover P μ c hR hk hL hW hu hw hpath hR₀ hinc
  refine (measure_mono_ae hcover).trans ((measure_iUnion_le _).trans
    ((tsum_le_tsum hall).trans ?_))
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity)
    (summable_geometric_two.mul_left _), tsum_mul_left, tsum_geometric_two]
  exact ENNReal.ofReal_le_ofReal (by dsimp [J]; ring_nf; rfl)

/-- The two-sided tail at a real block scale (aperture.tex, bigtail), conditional on the
central aperture parameter bound. -/
theorem exists_measure_abs_passageTime_sub_gt_le_block_of_inputs
    (h_bddAbove_apertureA_of_bounds : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F],
      (∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F) →
      F {minWeight F} < 1 / 2 → ∀ (P : Measure (Config 1)) [IsProbabilityMeasure P],
      IsIIDWeights P F → ∀ (μ : PtNorm 1), IsTimeConstant P μ → ∀ (t₀ : ℝ), |t₀| ≤ 1 →
      ∀ (d₀ D₀ b₀ δ r : ℝ), 0 < d₀ → 0 < D₀ → 1 / 2 < δ → δ ≤ 1 → 0 < r →
      (∀ v : ℝ, |v| ≤ r →
        d₀ * v ^ 2 ≤ slopeCost μ (t₀ + v) - slopeCost μ t₀ - b₀ * v ∧
          slopeCost μ (t₀ + v) - slopeCost μ t₀ - b₀ * v ≤ D₀ * |v| ^ (1 + δ)) →
      BddAbove (apertureA P μ t₀ '' {s | 1 ≤ s}))
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hatom : F {minWeight F} < 1 / 2) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ) (t₀ : ℝ) (ht₀ : |t₀| ≤ 1)
    (d₀ D₀ b₀ δ r : ℝ) (hd₀ : 0 < d₀) (hD₀ : 0 < D₀) (hδ : 1 / 2 < δ) (hδ₁ : δ ≤ 1) (hr : 0 < r)
    (hG : ∀ v : ℝ, |v| ≤ r →
      d₀ * v ^ 2 ≤ slopeCost μ (t₀ + v) - slopeCost μ t₀ - b₀ * v ∧
        slopeCost μ (t₀ + v) - slopeCost μ t₀ - b₀ * v ≤ D₀ * |v| ^ (1 + δ)) :
    ∃ c C s₀ : ℝ, 0 < c ∧ 0 < C ∧ 1 ≤ s₀ ∧ ∀ (n : ℕ) (y : ℤ),
      1 ≤ n → |(y : ℝ)| ≤ 2 * n →
      ∀ s : ℝ, s₀ ≤ s → s ≤ n → |(y : ℝ) / n - t₀| ≤ s ^ (-(1 : ℝ) / 3) →
        P {ω | C * ((n : ℝ) / s) * s ^ ((1 : ℝ) / 3) <
            |(passageTime ω 0 (vtx n y) : ℝ) - n * slopeCost μ ((y : ℝ) / n)|} ≤
          ENNReal.ofReal (C * Real.exp (-(c * ((n : ℝ) / s)))) := by
  obtain ⟨A, hA, ht⟩ := exists_measure_abs_passageTime_sub_gt_le_of_bounds_of_inputs
    h_bddAbove_apertureA_of_bounds F hexp hatom P hP μ hμ t₀ ht₀ d₀ D₀ b₀ δ r
    hd₀ hD₀ hδ hδ₁ hr hG
  have ht' : ∀ (n : ℕ), 1 ≤ n → ∀ y : ℤ, |(y : ℝ)| ≤ 2 * n → ∀ v : ℝ, 1 ≤ v →
      P {ω | A * apertureQ t₀ n ((y : ℝ) / n) v <
        |(passageTime ω 0 (vtx n y) : ℝ) - n * slopeCost μ ((y : ℝ) / n)|} ≤
          ENNReal.ofReal (Real.exp (-v)) := by simpa only [apertureQ] using ht
  have hW := assumptionW_of_atom_lt_half F hexp hatom
  obtain ⟨Cᵤ, Kᵤ, dᵤ, hCᵤ, hKᵤ, hdᵤ, hupper⟩ :=
    exists_measure_aperture_upper_real_blocks_le F hW P hP μ t₀ A ht₀ hA ht'
  obtain ⟨d₁, r₁, hd₁, hr₁, hlower⟩ :=
    exists_mul_sq_le_secondDiff_of_bounds μ t₀ d₀ D₀ b₀ δ r hd₀ hD₀ hδ hδ₁ hr hG
  obtain ⟨B, s₁, hB, hs₁, hwidth⟩ :=
    exists_apertureBlockChart_width_bounds μ t₀ d₁ r₁ hd₁ hr₁ hlower
  obtain ⟨C₀, hC₀, hconnect⟩ :=
    exists_measure_apertureBlock_connector_le F P hP μ t₀ A B hA hB.le ht'
  obtain ⟨D₁, D₂, d, hD₁, hD₂, hd, hsum⟩ := exists_measure_apertureBlockWitnessLoss_sum_gt_le
  let M := 2 * C₀ + A * (3 ^ ((1 : ℝ) / 3) + 3 ^ ((8 : ℝ) / 15) * (1 + 40 * B) ^ ((3 : ℝ) / 5))
  have hM : 0 < M := by dsimp [M]; positivity
  obtain ⟨R, hR, hgeom⟩ := exists_apertureBlock_transverse_threshold hM hd hD₂
  have hRr : 10 ≤ (R : ℝ) := by exact_mod_cast hR
  have hRp : 0 < (R : ℝ) := by linarith only [hRr]
  obtain ⟨s₂, hs₂, hchart⟩ := exists_apertureBlock_chart_conditions μ t₀ R B ht₀ hRr hB
  let a := M * ((R : ℝ) + 3) ^ ((3 : ℝ) / 5)
  let dₗ := d * (R : ℝ) / a
  let c₀ := min dᵤ dₗ
  let C := max (max Cᵤ (33 * (R : ℝ))) (Kᵤ + 2 * D₁)
  let s₀ := max s₁ s₂
  have ha : 0 < a := by dsimp [a]; positivity
  have hC : 0 < C := hCᵤ.trans_le ((le_max_left _ _).trans (le_max_left _ _))
  refine ⟨c₀, C, s₀, lt_min hdᵤ (by dsimp [dₗ]; positivity), hC,
    hs₁.trans (le_max_left _ _), ?_⟩
  intro n y hn _hy s hs hsn hnear
  have hs₁' : s₁ ≤ s := (le_max_left _ _).trans hs
  have hs₂' : s₂ ≤ s := (le_max_right _ _).trans hs
  have hsBig : 1000 ≤ s := hs₂.trans hs₂'
  have hs₀ : 0 < s := by linarith only [hsBig]
  have hn₀ : 0 < (n : ℝ) := hs₀.trans_le hsn
  let k := (n : ℝ) / s
  let t := (y : ℝ) / n
  let c := apertureBlockChart s t hs₀
  let b := c.secant μ
  have hk : 1 ≤ k := (one_le_div hs₀).mpr hsn
  have hk₀ := zero_le_one.trans hk
  have hcq : c.Q = s ^ ((1 : ℝ) / 3) := rfl
  have hq : c.Q = c.length ^ ((1 : ℝ) / 3) := rfl
  obtain ⟨hwidth₁, hwidth₂⟩ := hwidth s t hs₀ hs₁' hnear
  have hratio : c.width μ / c.length ≤ B * c.length ^ (-(1 : ℝ) / 3) := by
    calc
      _ ≤ B * s ^ ((2 : ℝ) / 3) / s := div_le_div_of_nonneg_right hwidth₂ hs₀.le
      _ = _ := by
        change B * s ^ ((2 : ℝ) / 3) / s = B * s ^ (-(1 : ℝ) / 3)
        rw [mul_div_assoc]
        congr 1
        nth_rw 2 [← Real.rpow_one s]
        rw [← Real.rpow_sub hs₀]
        norm_num
  obtain ⟨hslope, htime, hround, hwidth₃, hwidth₄, hα⟩ :=
    hchart c hs₂' hq hnear hwidth₁ hratio
  have hconn := hconnect c hq hslope hnear hratio hwidth₃ (1 / 20) (1 / 8) b
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by change 32 ≤ s * (1 / 20); linarith only [hsBig]) (by simp [b, c.Q_pos.le])
  have hrw : max 1 |c.slope| / c.width μ ≤ 1 / 1000 :=
    (div_le_div_of_nonneg_right (max_le (le_add_of_nonneg_right (abs_nonneg _))
    (le_add_of_nonneg_left zero_le_one))
      (c.width_pos μ).le).trans hround
  have hz : c.coords μ 0 = (0, 0) := by simp [ApertureChart.coords, vtxY]
  have htn : t * (n : ℝ) = y := div_mul_cancel₀ _ hn₀.ne'
  have hw : c.coords μ (vtx n y) = (k, 0) := by
    simp only [ApertureChart.coords, c, apertureBlockChart, vtx, vtxY, Int.cast_natCast, k]
    rw [htn, sub_self, zero_div]
  have hl : c.linear μ b 0 (vtx n y) = (n : ℝ) * slopeCost μ t := by
    simp [ApertureChart.linear, c, apertureBlockChart, vtx, vtxY, htn]
  have hpath := ae_exists_isPath_walkCost_eq_passageTime le_rfl F hW.2 P hP
  have hlow := apBlock_lower_lists P μ c R hR k a D₁ D₂ d hk ha hD₁ hD₂ hd
    htime hrw hgeom hz hw (hpath.mono (fun _ h => h 0 (vtx n y)))
    (fun m X Y B h v =>
      hsum F P hP m X Y B (a * c.Q) 3 (mul_pos ha c.Q_pos) (by norm_num) h v)
    (fun z z' full v hv h₁ h₂ h₃ =>
      apBlock_piece_lower_tail F P hP μ c t₀ A B C₀ R hA hB.le hC₀ hRr hq hslope hnear
        hratio hwidth₄ htime hround hα ht' hconn z z' full v hv h₁ h₂ h₃)
  have hlo : P {ω | (passageTime ω 0 (vtx n y) : ℝ) - (n : ℝ) * slopeCost μ t <
      -(33 * (R : ℝ) * k * c.Q)} ≤ ENNReal.ofReal (2 * D₁ * Real.exp (-(dₗ * k))) := by
    have he : dₗ * k = d * (R : ℝ) * k / a := by dsimp [dₗ]; ring
    rw [he]
    refine (measure_mono ?_).trans hlow
    intro ω hω
    change c.reduced μ (c.secant μ) 0 (vtx n y) (passageTime ω 0 (vtx n y) : ℝ) < _
    rwa [ApertureChart.reduced, div_lt_iff₀ c.Q_pos, hl, neg_mul]
  let X (ω : Config 1) := (passageTime ω 0 (vtx n y) : ℝ) - (n : ℝ) * slopeCost μ t
  let U := {ω | Cᵤ * k * c.Q < X ω}
  let D := {ω | X ω < -(33 * (R : ℝ) * k * c.Q)}
  have hu : P U ≤ ENNReal.ofReal (Kᵤ * Real.exp (-(dᵤ * k))) :=
    hupper n y s (by linarith only [hsBig]) hsn hnear
  have hsub : {ω | C * k * c.Q < |X ω|} ⊆ U ∪ D := by
    intro ω hω
    have h₁ : Cᵤ * k * c.Q ≤ C * k * c.Q :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        ((le_max_left _ _).trans (le_max_left _ _)) hk₀) c.Q_pos.le
    have h₂ : 33 * (R : ℝ) * k * c.Q ≤ C * k * c.Q :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        ((le_max_right _ _).trans (le_max_left _ _)) hk₀) c.Q_pos.le
    change C * k * c.Q < |X ω| at hω
    by_cases h : 0 ≤ X ω
    · rw [abs_of_nonneg h] at hω
      exact Or.inl (h₁.trans_lt hω)
    · rw [abs_of_neg (lt_of_not_ge h)] at hω
      exact Or.inr (by change X ω < _; linarith only [h₂, hω])
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans
    ((add_le_add hu hlo).trans ?_))
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ Kᵤ * Real.exp (-(c₀ * k)) + (2 * D₁) * Real.exp (-(c₀ * k)) :=
      add_le_add
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg
          (mul_le_mul_of_nonneg_right (min_le_left _ _) hk₀))) hKᵤ.le)
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg
          (mul_le_mul_of_nonneg_right (min_le_right _ _) hk₀))) (by positivity))
    _ = (Kᵤ + 2 * D₁) * Real.exp (-(c₀ * k)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

end FPPLattice
