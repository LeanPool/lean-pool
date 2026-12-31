/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import LeanPool.FPPFluctuations.Lattice.ApCells.Defs
import LeanPool.FPPFluctuations.Lattice.ApCells.Size
import LeanPool.FPPFluctuations.Lattice.ApRecord.Admissible
import LeanPool.FPPFluctuations.Lattice.ApRecord.Passage
import LeanPool.FPPFluctuations.Lattice.ApRecord.Sizes
import LeanPool.FPPFluctuations.Lattice.ApGeom.Width
import LeanPool.FPPFluctuations.Lattice.Curv
import LeanPool.FPPFluctuations.Lattice.ThmD
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Model
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Walks
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Percolation.BondCriticalProb

/-!
# Aperture pair errors

The record trial on the exact integer displacement, and its conversion to the
normalized pair estimate of aperture.tex, lines 395–402.
-/

@[expose] public section

namespace FPPLattice

open CurvatureVariance MeasureTheory ProbabilityTheory Filter Set
open CurvatureVariance.Infra.FPP
open scoped NNReal ENNReal Topology BigOperators

/-- The error profile from aperture (pair). Used at v ≥ 1 and positive longitudinal displacement. -/
noncomputable def apertureCellTail (v : ℝ) : ℝ := max (v ^ ((7 : ℝ) / 10)) v

/-- Scale and height factor in the aperture bound for a pair of endpoints. -/
noncomputable def aperturePairFactor (r y : ℝ) : ℝ :=
  r ^ ((1 : ℝ) / 3) * max 1 (r ^ ((1 : ℝ) / 4)) +
    (r ^ ((8 : ℝ) / 15) + r ^ (-(1 : ℝ) / 15) * |y| ^ ((3 : ℝ) / 5)) *
      max 1 (r ^ ((7 : ℝ) / 40))

/-- Lattice points of a cell in physical coordinates. -/
def ApertureChart.cell (c : ApertureChart) (μ : PtNorm 1) (z : ℝ × ℝ) (s : ℝ) : Set (Vertex 1) :=
  {x | |(c.coords μ x).1 - z.1| ≤ s / 2 ∧ |(c.coords μ x).2 - z.2| ≤ s / 2}

theorem aperture_point_sub (x y : Vertex 1) :
    point y - point x = pt2 ((y.1 : ℝ) - x.1) ((vtxY y : ℝ) - vtxY x) := by
  apply WithLp.ofLp_injective
  apply Prod.ext
  · rfl
  · apply PiLp.ext
    intro i
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    rfl

theorem aperture_reduced_eq_shape_add (c : ApertureChart) (μ : PtNorm 1)
    (b : ℝ) (x y : Vertex 1) (cost : ℝ) :
    c.reduced μ b x y cost = c.shape μ b (c.coords μ y - c.coords μ x) +
      (cost - μ.val (point y - point x)) / c.Q := by
  have hn := c.length_pos.ne'
  have hw := (c.width_pos μ).ne'
  have h₁ : c.length * ((c.coords μ y - c.coords μ x).1) = (y.1 : ℝ) - x.1 := by
    change c.length * ((y.1 : ℝ) / c.length - (x.1 : ℝ) / c.length) = _
    field_simp
  have h₂ : c.width μ * ((c.coords μ y - c.coords μ x).2) =
      (vtxY y : ℝ) - vtxY x - c.slope * ((y.1 : ℝ) - x.1) := by
    change c.width μ * (((vtxY y : ℝ) - c.slope * y.1) / c.width μ -
      ((vtxY x : ℝ) - c.slope * x.1) / c.width μ) = _
    field_simp
    ring
  unfold ApertureChart.reduced ApertureChart.shape ApertureChart.linear
  rw [mul_assoc c.slope, mul_assoc b, h₁, h₂, aperture_point_sub,
    show c.slope * ((y.1 : ℝ) - x.1) + ((vtxY y : ℝ) - vtxY x -
      c.slope * ((y.1 : ℝ) - x.1)) = (vtxY y : ℝ) - vtxY x by ring, ← add_div]
  congr 1
  ring

theorem aperture_reduced_triangle (c : ApertureChart) (μ : PtNorm 1) (b : ℝ)
    (ω : Config 1) (x y z : Vertex 1) :
    c.reduced μ b x z (passageTime ω x z : ℝ) ≤
      c.reduced μ b x y (passageTime ω x y : ℝ) +
      c.reduced μ b y z (passageTime ω y z : ℝ) := by
  have h : (passageTime ω x z : ℝ) ≤
      (passageTime ω x y : ℝ) + (passageTime ω y z : ℝ) := by
    exact_mod_cast (passageTime_triangle (ω := ω) x y z)
  unfold ApertureChart.reduced ApertureChart.linear
  rw [← add_div]
  apply (div_le_div_iff_of_pos_right c.Q_pos).2
  linarith only [h, show
    ((z.1 : ℝ) - x.1) * slopeCost μ c.slope +
      b * (((vtxY z : ℝ) - vtxY x) - c.slope * ((z.1 : ℝ) - x.1)) =
    ((y.1 : ℝ) - x.1) * slopeCost μ c.slope +
      b * (((vtxY y : ℝ) - vtxY x) - c.slope * ((y.1 : ℝ) - x.1)) +
    (((z.1 : ℝ) - y.1) * slopeCost μ c.slope +
      b * (((vtxY z : ℝ) - vtxY y) - c.slope * ((z.1 : ℝ) - y.1))) by ring]

private theorem apCells_trial_translate (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (P : Measure (Config 1)) (hP : IsIIDWeights P F) (μ : PtNorm 1) (t₀ : ℝ)
    {s : ℕ} (hs : 1 ≤ s) {A : ℝ} (hA : IsApertureAdmissible P μ t₀ s A)
    (x y : Vertex 1) {k : ℤ} (hxy : y - x = vtx s k) (hk : |(k : ℝ)| ≤ 2 * s)
    {v : ℝ} (hv : 1 ≤ v) :
    P {ω | apertureQ t₀ s ((k : ℝ) / s) (A * v) <
        |(passageTime ω x y : ℝ) - μ.val (point y - point x)|} ≤ ENNReal.ofReal (Real.exp
            (-v)) := by
  have hd := identDistrib_passageTime_add (IsIIDWeights.measurePreserving_translate hP x) 0 (vtx s
    k)
  have he : vtx s k + x = y := by rw [← hxy, sub_add_cancel]
  rw [zero_add, he] at hd
  rw [← point_sub, hxy, norm_point_vtx_eq_mul_slopeCost μ s hs k]
  have hm : MeasurableSet {u : ℝ≥0 | apertureQ t₀ s ((k : ℝ) / s) (A * v) <
      |(u : ℝ) - s * slopeCost μ ((k : ℝ) / s)|} :=
    measurableSet_lt measurable_const (continuous_abs.measurable.comp
      (measurable_coe_nnreal_real.sub_const _))
  exact (hd.measure_mem_eq hm).trans_le (hA.2 k hk v hv)

private theorem apCells_rpow_three_fifths_add (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (x + y) ^ ((3 : ℝ) / 5) ≤ 2 * (x ^ ((3 : ℝ) / 5) + y ^ ((3 : ℝ) / 5)) := by
  have hm : 0 ≤ max x y := hx.trans (le_max_left _ _)
  have hsum : x + y ≤ 2 * max x y := by linarith only [le_max_left x y, le_max_right x y]
  have htwo : (2 : ℝ) ^ ((3 : ℝ) / 5) ≤ 2 := by
    simpa only [Real.rpow_one] using
      (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
        (by norm_num : (3 : ℝ) / 5 ≤ 1))
  calc
    _ ≤ (2 * max x y) ^ ((3 : ℝ) / 5) := Real.rpow_le_rpow (add_nonneg hx hy) hsum (by norm_num)
    _ = _ := Real.mul_rpow (by norm_num) hm
    _ ≤ 2 * (x ^ ((3 : ℝ) / 5) + y ^ ((3 : ℝ) / 5)) := by
      apply mul_le_mul htwo _ (Real.rpow_nonneg hm _) (by norm_num)
      rcases le_total x y with h | h
      · rw [max_eq_right h]
        exact le_add_of_nonneg_left (Real.rpow_nonneg hx _)
      · rw [max_eq_left h]
        exact le_add_of_nonneg_right (Real.rpow_nonneg hy _)

theorem apertureCellTail_nonneg {v : ℝ} (hv : 0 ≤ v) : 0 ≤ apertureCellTail v :=
  hv.trans (le_max_right _ _)

theorem aperturePairFactor_nonneg {r : ℝ} (hr : 0 ≤ r) (y : ℝ) :
    0 ≤ aperturePairFactor r y := by unfold aperturePairFactor; positivity

theorem apertureCellTail_mul_le {u v : ℝ} (hu : 1 ≤ u) (hv : 0 ≤ v) :
    apertureCellTail (u * v) ≤ u * apertureCellTail v := by
  have hu₀ := zero_le_one.trans hu
  unfold apertureCellTail
  rw [Real.mul_rpow hu₀ hv]
  refine max_le ?_ (mul_le_mul_of_nonneg_left (le_max_right _ _) hu₀)
  exact mul_le_mul (by
    simpa only [Real.rpow_one] using
      (Real.rpow_le_rpow_of_exponent_le hu (by norm_num : (7 : ℝ) / 10 ≤ 1)))
    (le_max_left _ _) (Real.rpow_nonneg hv _) hu₀

private theorem apCells_trial_scale
    {n s z Q A v R t₀ t τ u Y E K : ℝ}
    (hn : 0 < n) (hs : 1 ≤ s) (hz : 1 ≤ z) (hR : 0 < R) (hns : s = n * R)
    (hA : 0 ≤ A) (hv : 0 ≤ v) (hu : 0 ≤ u) (hY : 0 ≤ Y) (hE : 0 ≤ E)
    (hK : 1 ≤ K) (hAreg : A * v ≤ z * max 1 (R ^ ((1 : ℝ) / 4)) * (v : ℝ))
    (hbase : n ^ ((1 : ℝ) / 3) * z ≤ Q)
    (hcurv : n ^ ((8 : ℝ) / 15) * (|t - t₀| + u) ^ ((3 : ℝ) / 5) *
      z ^ ((7 : ℝ) / 10) ≤ K * Q)
    (hslope : |τ - t₀| ≤ (|t - t₀| + u) * max 1 (Y / R) + E / s) :
    apertureQ t₀ s τ (A * v) ≤
      (2 * K + 1) * apertureCellTail v *
      (aperturePairFactor R Y + E ^ ((3 : ℝ) / 5) * R ^ ((1 : ℝ) / 3) *
        max 1 (R ^ ((7 : ℝ) / 40))) * Q := by
  have hs₀ := zero_lt_one.trans_le hs
  have hz₀ := zero_le_one.trans hz
  have hb := apertureCellTail_nonneg hv
  have hQ := (mul_nonneg (Real.rpow_nonneg hn.le _) hz₀).trans hbase
  let m := max 1 (R ^ ((1 : ℝ) / 4))
  let k := max 1 (R ^ ((7 : ℝ) / 40))
  have hm : 0 ≤ m := zero_le_one.trans (le_max_left _ _)
  have hk : 0 ≤ k := zero_le_one.trans (le_max_left _ _)
  have hmk : m ^ ((7 : ℝ) / 10) = k := by
    dsimp [m, k]
    rcases le_total 1 (R ^ ((1 : ℝ) / 4)) with h | h
    · have h' := Real.rpow_le_rpow (by norm_num) h (by norm_num : (0 : ℝ) ≤ 7 / 10)
      rw [Real.one_rpow, ← Real.rpow_mul hR.le,
        show (1 / 4 : ℝ) * (7 / 10) = 7 / 40 by norm_num] at h'
      rw [max_eq_right h, max_eq_right h', ← Real.rpow_mul hR.le]
      norm_num
    · have h' := Real.rpow_le_rpow (Real.rpow_nonneg hR.le _) h
        (by norm_num : (0 : ℝ) ≤ 7 / 10)
      rw [Real.one_rpow, ← Real.rpow_mul hR.le,
        show (1 / 4 : ℝ) * (7 / 10) = 7 / 40 by norm_num] at h'
      rw [max_eq_left h, max_eq_left h', Real.one_rpow]
  have h1 : s ^ ((1 : ℝ) / 3) * (A * v) ≤
      R ^ ((1 : ℝ) / 3) * m * apertureCellTail v * Q := calc
    _ ≤ s ^ ((1 : ℝ) / 3) * (z * m * v) :=
      mul_le_mul_of_nonneg_left hAreg (Real.rpow_nonneg hs₀.le _)
    _ = (R ^ ((1 : ℝ) / 3) * m) * v * (n ^ ((1 : ℝ) / 3) * z) := by
      rw [hns, Real.mul_rpow hn.le hR.le]
      ring
    _ ≤ _ := by gcongr; exact le_max_right _ _
  have hzpow : (A * v) ^ ((7 : ℝ) / 10) ≤ z ^ ((7 : ℝ) / 10) * k * apertureCellTail v := calc
    _ ≤ (z * m * v) ^ ((7 : ℝ) / 10) :=
      Real.rpow_le_rpow (mul_nonneg hA hv) hAreg (by norm_num)
    _ ≤ _ := by
      rw [Real.mul_rpow (mul_nonneg hz₀ hm) hv, Real.mul_rpow hz₀ hm, hmk]
      exact mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)
  have hM : 0 ≤ |t - t₀| + u := add_nonneg (abs_nonneg _) hu
  have hmax : (max 1 (Y / R)) ^ ((3 : ℝ) / 5) ≤ 1 + (Y / R) ^ ((3 : ℝ) / 5) := by
    have h := Real.rpow_nonneg (div_nonneg hY hR.le) ((3 : ℝ) / 5)
    rcases le_total 1 (Y / R) with h' | h'
    · rw [max_eq_right h']; linarith
    · rw [max_eq_left h', Real.one_rpow]; linarith
  have hτ : |τ - t₀| ^ ((3 : ℝ) / 5) ≤
      2 * ((|t - t₀| + u) ^ ((3 : ℝ) / 5) * (1 + (Y / R) ^ ((3 : ℝ) / 5)) +
        (E / s) ^ ((3 : ℝ) / 5)) := by
    have hm' : 0 ≤ max 1 (Y / R) := zero_le_one.trans (le_max_left _ _)
    refine (Real.rpow_le_rpow (abs_nonneg _) hslope (by norm_num)).trans
      ((apCells_rpow_three_fifths_add _ _ (mul_nonneg hM hm') (div_nonneg hE hs₀.le)).trans ?_)
    rw [Real.mul_rpow hM hm']
    gcongr
  have hp : R ^ ((8 : ℝ) / 15) * (1 + (Y / R) ^ ((3 : ℝ) / 5)) =
      R ^ ((8 : ℝ) / 15) + R ^ (-(1 / 15 : ℝ)) * |Y| ^ ((3 : ℝ) / 5) := by
    rw [mul_add, mul_one, Real.div_rpow hY hR.le, abs_of_nonneg hY, mul_div_left_comm,
      ← Real.rpow_sub hR]
    rw [show (8 / 15 : ℝ) - 3 / 5 = -(1 / 15) by norm_num, mul_comm (Y ^ _)]
  have h2 : s ^ ((8 : ℝ) / 15) * (|t - t₀| + u) ^ ((3 : ℝ) / 5) *
      (1 + (Y / R) ^ ((3 : ℝ) / 5)) * z ^ ((7 : ℝ) / 10) ≤
      K * Q * (R ^ ((8 : ℝ) / 15) + R ^ (-(1 / 15 : ℝ)) * |Y| ^ ((3 : ℝ) / 5)) := calc
    _ = (n ^ ((8 : ℝ) / 15) * (|t - t₀| + u) ^ ((3 : ℝ) / 5) *
        z ^ ((7 : ℝ) / 10)) * (R ^ ((8 : ℝ) / 15) * (1 + (Y / R) ^ ((3 : ℝ) / 5))) := by
      conv_lhs => rw [hns, Real.mul_rpow hn.le hR.le]
      ring
    _ ≤ _ := by rw [← hp]; gcongr
  have h3 : s ^ ((8 : ℝ) / 15) * (E / s) ^ ((3 : ℝ) / 5) * z ^ ((7 : ℝ) / 10) ≤
      E ^ ((3 : ℝ) / 5) * R ^ ((1 : ℝ) / 3) * Q := calc
    _ = E ^ ((3 : ℝ) / 5) * s ^ (-(1 / 15 : ℝ)) * z ^ ((7 : ℝ) / 10) := by
      rw [Real.div_rpow hE hs₀.le, mul_div_left_comm, ← Real.rpow_sub hs₀]
      congr 3
      norm_num
    _ ≤ E ^ ((3 : ℝ) / 5) * s ^ ((1 : ℝ) / 3) * z := by
      have hsp := Real.rpow_le_rpow_of_exponent_le hs (by norm_num : -(1 / 15 : ℝ) ≤ 1 / 3)
      have hzp : z ^ ((7 : ℝ) / 10) ≤ z := by
        simpa only [Real.rpow_one] using
          (Real.rpow_le_rpow_of_exponent_le hz (by norm_num : (7 : ℝ) / 10 ≤ 1))
      exact mul_le_mul (mul_le_mul_of_nonneg_left hsp (Real.rpow_nonneg hE _)) hzp
        (Real.rpow_nonneg hz₀ _) (by positivity)
    _ = E ^ ((3 : ℝ) / 5) * R ^ ((1 : ℝ) / 3) * (n ^ ((1 : ℝ) / 3) * z) := by
      rw [hns, Real.mul_rpow hn.le hR.le]
      ring
    _ ≤ _ := by gcongr
  have hterm : s ^ ((8 : ℝ) / 15) * |τ - t₀| ^ ((3 : ℝ) / 5) * (A * v) ^ ((7 : ℝ) / 10) ≤
      2 * (K * Q * (R ^ ((8 : ℝ) / 15) + R ^ (-(1 / 15 : ℝ)) * |Y| ^ ((3 : ℝ) / 5)) +
        E ^ ((3 : ℝ) / 5) * R ^ ((1 : ℝ) / 3) * Q) * (k * apertureCellTail v) := calc
    _ ≤ s ^ ((8 : ℝ) / 15) *
        (2 * ((|t - t₀| + u) ^ ((3 : ℝ) / 5) * (1 + (Y / R) ^ ((3 : ℝ) / 5)) +
          (E / s) ^ ((3 : ℝ) / 5))) * (z ^ ((7 : ℝ) / 10) * k * apertureCellTail v) := by gcongr
    _ = 2 * (s ^ ((8 : ℝ) / 15) * (|t - t₀| + u) ^ ((3 : ℝ) / 5) *
        (1 + (Y / R) ^ ((3 : ℝ) / 5)) * z ^ ((7 : ℝ) / 10) +
        s ^ ((8 : ℝ) / 15) * (E / s) ^ ((3 : ℝ) / 5) * z ^ ((7 : ℝ) / 10)) *
        (k * apertureCellTail v) := by ring
    _ ≤ _ := by gcongr
  have hprim : 0 ≤ R ^ ((1 : ℝ) / 3) * m * apertureCellTail v * Q := by positivity
  have hsecond : 0 ≤ (R ^ ((8 : ℝ) / 15) + R ^ (-(1 / 15 : ℝ)) * |Y| ^ ((3 : ℝ) / 5)) *
      k * apertureCellTail v * Q := by positivity
  have hextra : 0 ≤ E ^ ((3 : ℝ) / 5) * R ^ ((1 : ℝ) / 3) * k * apertureCellTail v * Q :=
    by positivity
  simp only [apertureQ, aperturePairFactor, neg_div]
  change _ ≤ (2 * K + 1) * apertureCellTail v *
    (R ^ ((1 : ℝ) / 3) * m + (R ^ ((8 : ℝ) / 15) + R ^ (-(1 / 15 : ℝ)) *
      |Y| ^ ((3 : ℝ) / 5)) * k + E ^ ((3 : ℝ) / 5) * R ^ ((1 : ℝ) / 3) * k) * Q
  nlinarith only [h1, hterm, hsecond, mul_nonneg (by linarith : 0 ≤ 2 * K) hprim,
    mul_nonneg (by linarith : 0 ≤ 2 * K - 1) hextra]

theorem aperture_coords_sub_fst (c : ApertureChart) (μ : PtNorm 1) (x y : Vertex 1) :
    (c.coords μ y - c.coords μ x).1 = ((y.1 : ℝ) - x.1) / c.length := by
  change (y.1 : ℝ) / c.length - (x.1 : ℝ) / c.length = _
  rw [sub_div]

theorem aperture_coords_sub_snd (c : ApertureChart) (μ : PtNorm 1) (x y : Vertex 1) :
    (c.coords μ y - c.coords μ x).2 =
      (((vtxY y : ℝ) - vtxY x) - c.slope * ((y.1 : ℝ) - x.1)) / c.width μ := by
  change ((vtxY y : ℝ) - c.slope * y.1) / c.width μ -
    ((vtxY x : ℝ) - c.slope * x.1) / c.width μ = _
  rw [← sub_div]
  congr 1
  ring

/-- Pair error allowing a bounded rounding residual in the physical transverse displacement. -/
theorem exists_measure_aperture_pair_residual_le (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hzero : F {0} < ENNReal.ofReal (bondCriticalProb 1)) (P : Measure (Config 1))
      [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ) (t₀ : ℝ) (ht₀ : |t₀| ≤ 1)
    (d₀ D₀ b₀ δ r : ℝ) (hd₀ : 0 < d₀) (hD₀ : 0 < D₀) (hδ : 1 / 2 < δ) (hδ₁ : δ ≤ 1) (hr : 0 < r)
    (hG : ∀ v : ℝ, |v| ≤ r →
      d₀ * v ^ 2 ≤ slopeCost μ (t₀ + v) - slopeCost μ t₀ - b₀ * v ∧
        slopeCost μ (t₀ + v) - slopeCost μ t₀ - b₀ * v ≤ D₀ * |v| ^ (1 + δ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (S : ApertureRecordSeq P μ t₀) (hQ : ∀ j, 0 < S.Q j),
      ∀ᶠ j in atTop, ∀ x y : Vertex 1, x.1 < y.1 →
        |((vtxY y : ℝ) - vtxY x)| ≤ 2 * ((y.1 : ℝ) - x.1) →
        ∀ v Y E : ℝ, 1 ≤ v → 0 ≤ Y → 0 ≤ E →
        let c := S.chart hQ j
        let R := (c.coords μ y - c.coords μ x).1
        |(vtxY y : ℝ) - vtxY x - c.slope * ((y.1 : ℝ) - x.1)| ≤ c.width μ * Y + E →
        P {ω | C * apertureCellTail (v / S.x j) *
          (aperturePairFactor R Y + E ^ ((3 : ℝ) / 5) * R ^ ((1 : ℝ) / 3) *
            max 1 (R ^ ((7 : ℝ) / 40))) <
          |((passageTime ω x y : ℝ) - μ.val (point y - point x)) / c.Q|} ≤
          ENNReal.ofReal (Real.exp (-v)) := by
  obtain ⟨L, _, hsize⟩ :=
    apertureRecord_sizes_of_bounds F hexp hzero P hP μ hμ t₀ ht₀ d₀ D₀ b₀ δ r hd₀ hD₀ hδ hδ₁ hr hG
  obtain ⟨_, _, htrial⟩ := exists_apertureA_le F ⟨hexp, hzero⟩
  have hadm (s : ℕ) (hs : 1 ≤ s) :=
    isApertureAdmissible_apertureA P μ t₀ s hs ⟨_, htrial P hP μ hμ t₀ s hs⟩
  let M := max 1 L
  let K := 2 * M
  have hM : 1 ≤ M := le_max_left _ _
  have hK : 1 ≤ K := by dsimp [K]; linarith only [hM]
  refine ⟨2 * K + 1, by linarith only [hK], fun S hQ => ?_⟩
  filter_upwards [(hsize S hQ).2.2.2.2.2.2.2.1] with j hj
  intro x y hxy hys v Y E hv hY hE
  dsimp only
  let c := S.chart hQ j
  let N := (y.1 - x.1).toNat
  let k := vtxY y - vtxY x
  let R := (c.coords μ y - c.coords μ x).1
  let Z := S.z j
  let A := apertureA P μ t₀ N
  let τ := (k : ℝ) / N
  have hNx : (N : ℤ) = y.1 - x.1 := Int.toNat_of_nonneg (sub_nonneg.mpr hxy.le)
  have hN : 1 ≤ N := by omega
  have hn : 0 < c.length := c.length_pos
  have hs : 1 ≤ (N : ℝ) := by exact_mod_cast hN
  have hs₀ := zero_lt_one.trans_le hs
  have hNr : (N : ℝ) = (y.1 : ℝ) - x.1 := by exact_mod_cast hNx
  have hk : (k : ℝ) = (vtxY y : ℝ) - vtxY x := Int.cast_sub _ _
  have hRdef : R = (N : ℝ) / c.length := by
    dsimp only [R]
    rw [aperture_coords_sub_fst, hNr]
  have hR : 0 < R := hRdef ▸ div_pos hs₀ hn
  have hns : (N : ℝ) = c.length * R := by rw [hRdef, mul_div_cancel₀ _ hn.ne']
  have hZ : 1 ≤ Z := one_le_mul_of_one_le_of_one_le
    (hadm (S.n j) (S.one_le j)).1 (S.one_le_x j)
  have hZ₀ := zero_lt_one.trans_le hZ
  have hx₀ := zero_lt_one.trans_le (S.one_le_x j)
  have hv₀ := zero_le_one.trans hv
  have hbase : c.length ^ ((1 : ℝ) / 3) * Z ≤ c.Q := le_add_of_nonneg_right (by
    change 0 ≤ c.length ^ ((8 : ℝ) / 15) * |c.slope - t₀| ^ ((3 : ℝ) / 5) *
      Z ^ ((7 : ℝ) / 10)
    positivity)
  let W := max (Real.sqrt (c.length * c.Q)) (c.length * |c.slope - t₀|)
  have hW : 0 ≤ W := (Real.sqrt_nonneg _).trans (le_max_left _ _)
  have hu : 0 ≤ c.widthSlope μ := (symWidth_spec μ c.slope (div_pos c.Q_pos hn)).1.le
  have hw : c.widthSlope μ ≤ M * (W / c.length) := by
    have hh : c.width μ ≤ L * W := hj.1
    have he := hh.trans (mul_le_mul_of_nonneg_right (le_max_right 1 L) hW)
    rwa [ApertureChart.width, mul_comm c.length, ← le_div_iff₀ hn, mul_div_assoc] at he
  have hsize' : c.length ^ ((8 : ℝ) / 15) *
      (|c.slope - t₀| + W / c.length) ^ ((3 : ℝ) / 5) * Z ^ ((7 : ℝ) / 10) ≤ 2 * c.Q :=
    (apertureQ_size t₀ hn hZ₀ c.slope).2
  have hcurv : c.length ^ ((8 : ℝ) / 15) * (|c.slope - t₀| + c.widthSlope μ) ^ ((3 : ℝ) / 5) *
      Z ^ ((7 : ℝ) / 10) ≤ K * c.Q := by
    have hD : 0 ≤ |c.slope - t₀| + W / c.length := add_nonneg (abs_nonneg _) (div_nonneg hW hn.le)
    have hDM : |c.slope - t₀| + c.widthSlope μ ≤ M * (|c.slope - t₀| + W / c.length) := by
      rw [mul_add]
      exact add_le_add (le_mul_of_one_le_left (abs_nonneg _) hM) hw
    calc
      _ ≤ c.length ^ ((8 : ℝ) / 15) * (M * (|c.slope - t₀| + W / c.length)) ^ ((3 : ℝ) / 5) *
          Z ^ ((7 : ℝ) / 10) := by gcongr
      _ = M ^ ((3 : ℝ) / 5) * (c.length ^ ((8 : ℝ) / 15) *
          (|c.slope - t₀| + W / c.length) ^ ((3 : ℝ) / 5) * Z ^ ((7 : ℝ) / 10)) := by
        rw [Real.mul_rpow (zero_le_one.trans hM) hD]
        ring
      _ ≤ M * (2 * c.Q) := mul_le_mul (by
        simpa only [Real.rpow_one] using
          Real.rpow_le_rpow_of_exponent_le hM (by norm_num : (3 : ℝ) / 5 ≤ 1))
        hsize' (by positivity) (zero_le_one.trans hM)
      _ = _ := by dsimp [K]; ring
  intro hres
  have hτ : |τ - t₀| ≤ (|c.slope - t₀| + c.widthSlope μ) * max 1 (Y / R) + E / N := by
    have ht : |τ - c.slope| ≤ c.widthSlope μ * (Y / R) + E / N := by
      have hh : |(k : ℝ) - c.slope * N| ≤ c.width μ * Y + E := by rwa [hk, hNr]
      have he : τ - c.slope = ((k : ℝ) - c.slope * N) / N := by dsimp [τ]; field_simp
      rw [he, abs_div, abs_of_pos hs₀]
      refine (div_le_div_of_nonneg_right hh hs₀.le).trans_eq ?_
      rw [add_div, ApertureChart.width, hRdef]
      field_simp
    calc
      _ ≤ |τ - c.slope| + |c.slope - t₀| := abs_sub_le _ _ _
      _ ≤ c.widthSlope μ * (Y / R) + E / N + |c.slope - t₀| :=
        add_le_add ht le_rfl
      _ ≤ _ := by
        have h₁ := mul_le_mul_of_nonneg_left (le_max_right 1 (Y / R)) hu
        have h₂ := mul_le_mul_of_nonneg_left (le_max_left 1 (Y / R)) (abs_nonneg (c.slope - t₀))
        rw [add_mul]
        linarith only [h₁, h₂]
  -- The trial uses A(N) times v. The general size bound takes v/x and hence A(N) times x.
  have hreg' : (A * S.x j) * (v / S.x j) ≤
      Z * max 1 (R ^ ((1 : ℝ) / 4)) * (v / S.x j) := by
    apply mul_le_mul_of_nonneg_right _ (div_nonneg hv₀ hx₀.le)
    have hh := mul_le_mul_of_nonneg_right (S.reg j N hN) hx₀.le
    rw [hRdef]
    change A * S.x j ≤ Z * max 1 (((N : ℝ) / S.n j) ^ ((1 : ℝ) / 4))
    simpa only [Z, ApertureRecordSeq.z, mul_right_comm (apertureA P μ t₀ (S.n j))] using hh
  have hbound := apCells_trial_scale hn hs hZ hR hns
    (mul_nonneg (zero_le_one.trans (hadm N hN).1) hx₀.le) (div_nonneg hv₀ hx₀.le)
    hu hY hE hK hreg' hbase hcurv hτ
  rw [show (A * S.x j) * (v / S.x j) = A * v by field_simp] at hbound
  have he : y - x = vtx N k := by
    apply Prod.ext
    · exact hNx.symm
    · funext i
      have hi : i = 0 := Subsingleton.elim _ _
      subst i
      rfl
  refine (measure_mono ?_).trans (apCells_trial_translate F P hP μ t₀ hN (hadm N hN)
    x y he (by rwa [hk, hNr]) hv)
  intro ω hω
  apply hbound.trans_lt
  change _ < |((passageTime ω x y : ℝ) - μ.val (point y - point x)) / c.Q| at hω
  rw [abs_div, abs_of_pos c.Q_pos, lt_div_iff₀ c.Q_pos] at hω
  exact hω

/-- Pair bound, with rounded or unrounded lattice endpoints and any acceptable physical slope. -/
theorem exists_measure_aperture_pair_le (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hzero : F {0} < ENNReal.ofReal (bondCriticalProb 1)) (P : Measure (Config 1))
      [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ) (t₀ : ℝ) (ht₀ : |t₀| ≤ 1)
    (d₀ D₀ b₀ δ r : ℝ) (hd₀ : 0 < d₀) (hD₀ : 0 < D₀) (hδ : 1 / 2 < δ) (hδ₁ : δ ≤ 1) (hr : 0 < r)
    (hG : ∀ v : ℝ, |v| ≤ r →
      d₀ * v ^ 2 ≤ slopeCost μ (t₀ + v) - slopeCost μ t₀ - b₀ * v ∧
        slopeCost μ (t₀ + v) - slopeCost μ t₀ - b₀ * v ≤ D₀ * |v| ^ (1 + δ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (S : ApertureRecordSeq P μ t₀) (hQ : ∀ j, 0 < S.Q j),
      ∀ᶠ j in atTop, ∀ x y : Vertex 1, x.1 < y.1 →
        |((vtxY y : ℝ) - vtxY x)| ≤ 2 * ((y.1 : ℝ) - x.1) →
        ∀ v : ℝ, 1 ≤ v →
        let c := S.chart hQ j
        let d := c.coords μ y - c.coords μ x
        P {ω | C * apertureCellTail (v / S.x j) * aperturePairFactor d.1 d.2 <
          |((passageTime ω x y : ℝ) - μ.val (point y - point x)) / c.Q|} ≤
          ENNReal.ofReal (Real.exp (-v)) := by
  obtain ⟨C, hC, hpair⟩ :=
    exists_measure_aperture_pair_residual_le F hexp hzero P hP μ hμ t₀ ht₀
      d₀ D₀ b₀ δ r hd₀ hD₀ hδ hδ₁ hr hG
  refine ⟨C, hC, fun S hQ => ?_⟩
  filter_upwards [hpair S hQ] with j hj
  intro x y hxy hs v hv
  let c := S.chart hQ j
  let Y := (c.coords μ y - c.coords μ x).2
  have hw := c.width_pos μ
  have he : |(vtxY y : ℝ) - vtxY x - c.slope * ((y.1 : ℝ) - x.1)| ≤ c.width μ * |Y| + 0 := by
    dsimp only [Y]
    rw [aperture_coords_sub_snd, abs_div, abs_of_pos hw, mul_div_cancel₀ _ hw.ne', add_zero]
  have h := hj x y hxy hs v |Y| 0 hv (abs_nonneg Y) le_rfl he
  simpa only [aperturePairFactor, abs_abs, Real.zero_rpow (by norm_num : (3 : ℝ) / 5 ≠ 0),
    zero_mul, add_zero] using h

end FPPLattice
