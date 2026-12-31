/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import LeanPool.FPPFluctuations.Lattice.ApGeom.Defs
public import LeanPool.FPPFluctuations.Lattice.ApRecord.Defs
public import LeanPool.FPPFluctuations.Lattice.Convex.Defs
public import LeanPool.FPPFluctuations.Lattice.Planar.Defs
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.TimeConstant.IsTimeConstant
import LeanPool.FPPFluctuations.Lattice.ApGeom.AngleChart
import LeanPool.FPPFluctuations.Lattice.ApGeom.Width
import LeanPool.FPPFluctuations.Lattice.ApRecord.Admissible
import LeanPool.FPPFluctuations.Lattice.ApRecord.Passage
import LeanPool.FPPFluctuations.Lattice.Convex.Reduced
import LeanPool.FPPFluctuations.Lattice.Convex.Secant
import LeanPool.FPPFluctuations.Lattice.ThmD
import Mathlib.Algebra.Order.Round
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Percolation.BondCriticalProb

/-!
# Aperture chart and record normalization

The coordinates and reduced shape of aperture.tex, lines 315–390.
-/

@[expose] public section

namespace FPPLattice

open CurvatureVariance MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology BigOperators

/-- Positive longitudinal and cost scales of the aperture chart. -/
structure ApertureChart where
  /-- Longitudinal distance used to define the aperture. -/
  length : ℝ
  length_pos : 0 < length
  /-- Positive passage-time cost scale associated with the aperture. -/
  Q : ℝ
  Q_pos : 0 < Q
  /-- Centerline slope of the aperture. -/
  slope : ℝ

/-- Symmetric slope width and its physical counterpart. -/
noncomputable def ApertureChart.widthSlope (c : ApertureChart) (μ : PtNorm 1) : ℝ :=
  symWidth μ c.slope (c.Q / c.length)

/-- Transverse width of the aperture at its longitudinal length. -/
noncomputable def ApertureChart.width (c : ApertureChart) (μ : PtNorm 1) : ℝ :=
  c.length * c.widthSlope μ

/-- Symmetric secant of the chart at the aperture's slope and angular width. -/
noncomputable def ApertureChart.secant (c : ApertureChart) (μ : PtNorm 1) : ℝ :=
  symmSecant μ c.slope (c.widthSlope μ)

theorem ApertureChart.width_pos (c : ApertureChart) (μ : PtNorm 1) : 0 < c.width μ :=
  mul_pos c.length_pos (symWidth_spec μ c.slope (div_pos c.Q_pos c.length_pos)).1

/-- The inverse physical coordinate transform. -/
noncomputable def ApertureChart.coords (c : ApertureChart) (μ : PtNorm 1) (x : Vertex 1) : ℝ × ℝ :=
  ((x.1 : ℝ) / c.length, ((vtxY x : ℝ) - c.slope * x.1) / c.width μ)

/-- Round the physical coordinates of a fixed scaled point to nearest vertices. -/
noncomputable def ApertureChart.anchor (c : ApertureChart) (μ : PtNorm 1) (z : ℝ × ℝ) : Vertex 1 :=
  vtx (round (c.length * z.1)) (round (c.slope * c.length * z.1 + c.width μ * z.2))

/-- The homogeneous linear subtraction on an actual lattice displacement. -/
noncomputable def ApertureChart.linear (c : ApertureChart) (μ : PtNorm 1) (b : ℝ) (x y : Vertex 1)
  : ℝ :=
  ((y.1 : ℝ) - x.1) * slopeCost μ c.slope +
    b * (((vtxY y : ℝ) - vtxY x) - c.slope * ((y.1 : ℝ) - x.1))

/-- Cost residual after removal of the chart's tangent contribution and rescaling. -/
noncomputable def ApertureChart.reduced (c : ApertureChart) (μ : PtNorm 1)
    (b : ℝ) (x y : Vertex 1) (cost : ℝ) : ℝ :=
  (cost - c.linear μ b x y) / c.Q

/-- The exact homogeneous reduced shape, including zero and negative time displacements. -/
noncomputable def ApertureChart.shape (c : ApertureChart) (μ : PtNorm 1) (b : ℝ)
    (z : ℝ × ℝ) : ℝ :=
  (μ.val (pt2 (c.length * z.1) (c.slope * c.length * z.1 + c.width μ * z.2)) -
    (c.length * z.1 * slopeCost μ c.slope + b * c.width μ * z.2)) / c.Q

/-- Physical displacement at record `j` corresponding to its normalized spatial coordinate. -/
noncomputable def ApertureRecordSeq.z {P : Measure (Config 1)} {μ : PtNorm 1} {t₀ : ℝ}
    (S : ApertureRecordSeq P μ t₀) (j : ℕ) : ℝ := apertureA P μ t₀ (S.n j) * S.x j

/-- Fluctuation unit at record `j` and its associated slope and displacement. -/
noncomputable def ApertureRecordSeq.Q {P : Measure (Config 1)} {μ : PtNorm 1} {t₀ : ℝ}
    (S : ApertureRecordSeq P μ t₀) (j : ℕ) : ℝ :=
  apertureQ t₀ (S.n j) ((S.y j : ℝ) / S.n j) (S.z j)

theorem apertureRecordQ_pos (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hzero : F {0} < ENNReal.ofReal (bondCriticalProb 1)) (P : Measure (Config 1))
      [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ) (t₀ : ℝ)
    (S : ApertureRecordSeq P μ t₀) (j : ℕ) : 0 < S.Q j := by
  obtain ⟨C, _, htrial⟩ := exists_apertureA_le F ⟨hexp, hzero⟩
  have hA := (isApertureAdmissible_apertureA P μ t₀ (S.n j) (S.one_le j)
    ⟨_, htrial P hP μ hμ t₀ (S.n j) (S.one_le j)⟩).1
  have hn : 0 < (S.n j : ℝ) := by exact_mod_cast (S.one_le j)
  have hz : 0 < S.z j := mul_pos (zero_lt_one.trans_le hA) (zero_lt_one.trans_le (S.one_le_x j))
  unfold ApertureRecordSeq.Q apertureQ
  positivity

/-- The scaled charts along a record sequence. -/
noncomputable def ApertureRecordSeq.chart {P : Measure (Config 1)} {μ : PtNorm 1} {t₀ : ℝ}
    (S : ApertureRecordSeq P μ t₀) (hQ : ∀ j, 0 < S.Q j) (j : ℕ) : ApertureChart where
  length := S.n j
  length_pos := by exact_mod_cast (show 0 < S.n j from S.one_le j)
  Q := S.Q j
  Q_pos := hQ j
  slope := (S.y j : ℝ) / S.n j

private theorem apCells_norm_eq_mul_slope (μ : PtNorm 1) {x : ℝ} (hx : 0 < x) (t : ℝ) :
    μ.val (pt2 x (x * t)) = x * slopeCost μ t := by
  have he : x • pt2 1 t = pt2 x (x * t) := by rw [apGeom_pt2_smul, mul_one]
  rw [← he, map_smul_eq_mul, Real.norm_eq_abs, abs_of_pos hx, slopeCost]

private theorem apCells_pt2_add (x y u v : ℝ) :
    pt2 x y + pt2 u v = pt2 (x + u) (y + v) := by
  apply WithLp.ofLp_injective
  apply Prod.ext
  · rfl
  · apply PiLp.ext
    intro i
    rfl

private theorem apCells_support_le_norm (μ : PtNorm 1) (t b : ℝ)
    (hb : ∀ s : ℝ, slopeCost μ t + b * (s - t) ≤ slopeCost μ s)
    (x y : ℝ) : x * slopeCost μ t + b * (y - t * x) ≤ μ.val (pt2 x y) := by
  -- Adding a positive multiple of the supporting ray puts the point in the slope chart.
  let k := |x| + 1
  have hk : 0 < k := by dsimp [k]; positivity
  have hxk : 0 < x + k := by dsimp [k]; linarith only [neg_abs_le x]
  have hratio : (x + k) * ((y + k * t) / (x + k)) = y + k * t := by
    field_simp
  have hu := mul_le_mul_of_nonneg_left (hb ((y + k * t) / (x + k))) hxk.le
  have he : (x + k) * (slopeCost μ t + b * ((y + k * t) / (x + k) - t)) =
      x * slopeCost μ t + b * (y - t * x) + k * slopeCost μ t := by
    rw [mul_add, mul_left_comm (x + k) b, mul_sub, hratio]
    ring
  rw [he, ← apCells_norm_eq_mul_slope μ hxk, hratio, ← apCells_pt2_add] at hu
  have htri := map_add_le_add μ.val (pt2 x y) (pt2 k (k * t))
  rw [apCells_norm_eq_mul_slope μ hk] at htri
  linarith only [hu, htri]

/-- The symmetric secant normalization and the support normalization for local estimates. -/
theorem apertureChart_shape_bounds (μ : PtNorm 1) (c : ApertureChart) :
    c.shape μ (c.secant μ) (1, 0) = 0 ∧
    c.shape μ (c.secant μ) (1, 1) = 1 ∧ c.shape μ (c.secant μ) (1, -1) = 1 ∧
    (∀ v : ℝ, |v| ≤ 1 → |c.shape μ (c.secant μ) (1, v)| ≤ |v|) ∧
    (∀ v : ℝ, 1 ≤ |v| → |v| ≤ c.shape μ (c.secant μ) (1, v)) ∧
    (∀ b : ℝ, (∀ s : ℝ, slopeCost μ c.slope + b * (s - c.slope) ≤ slopeCost μ s) →
      |b - c.secant μ| * c.width μ ≤ c.Q ∧ ∀ z : ℝ × ℝ, 0 ≤ c.shape μ b z) := by
  have hq := div_pos c.Q_pos c.length_pos
  obtain ⟨hu, heq⟩ := symWidth_spec μ c.slope hq
  change 0 < c.widthSlope μ at hu
  change secondDiff μ c.slope (c.widthSlope μ) = c.Q / c.length at heq
  have he (v : ℝ) : c.shape μ (c.secant μ) (1, v) =
      reducedSlopeCost μ c.slope (c.widthSlope μ) v := by
    unfold ApertureChart.shape ApertureChart.width ApertureChart.secant reducedSlopeCost
    simp only [mul_one, heq]
    rw [show c.slope * c.length + c.length * c.widthSlope μ * v =
      c.length * (c.slope + c.widthSlope μ * v) by ring, apCells_norm_eq_mul_slope μ c.length_pos]
    field_simp
    ring
  obtain ⟨h0, h1, hm, hsmall, hlarge, _⟩ :=
    reducedSlopeCost_bounds μ hu (heq ▸ hq)
  simp only [he]
  refine ⟨h0, h1, hm, hsmall, hlarge, fun b hb => ⟨?_, ?_⟩⟩
  · have h := abs_symmSecant_sub_le μ hu hb
    change |c.secant μ - b| ≤ _ at h
    rw [abs_sub_comm, heq, div_div] at h
    exact (le_div_iff₀ (c.width_pos μ)).mp h
  · intro z
    unfold ApertureChart.shape
    apply div_nonneg _ c.Q_pos.le
    apply sub_nonneg.mpr
    have h := apCells_support_le_norm μ c.slope b hb (c.length * z.1)
      (c.slope * c.length * z.1 + c.width μ * z.2)
    rwa [show c.slope * c.length * z.1 + c.width μ * z.2 - c.slope * (c.length * z.1) =
      c.width μ * z.2 by ring, ← mul_assoc b] at h

end FPPLattice
