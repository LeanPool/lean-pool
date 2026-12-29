/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.IntCoordinates
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.TimeConstant.IsTimeConstant
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
public import LeanPool.FPPFluctuations.CurvatureVariance.Statements.Weights.AssumptionW
import LeanPool.FPPFluctuations.Lattice.Classical.Passage
import LeanPool.FPPFluctuations.Lattice.ScPen.Gap
import LeanPool.FPPFluctuations.Lattice.ScCell.Geometry
import LeanPool.FPPFluctuations.Lattice.ScTightLoc.Bounds
import LeanPool.FPPFluctuations.Lattice.ScTightLoc.Geometry
import LeanPool.FPPFluctuations.Lattice.ThmD
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Lattice
import Mathlib.Tactic.Linarith

/-! Lower-tail control for a displacement outside a fixed physical cone. -/

public section

namespace FPPLattice

open CurvatureVariance CurvatureVariance.Infra.FPP MeasureTheory Set
open scoped NNReal ENNReal

theorem intCell_far_pair_tail
    {Adm : (F : Measure ℝ≥0) → [IsProbabilityMeasure F] → Prop}
    (h_strictConvex : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
      (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
      (_hatom : Adm F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
      (_hP : IsIIDWeights P F) (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
      StrictConvex ℝ {x : Pt 1 | μ.val x ≤ 1})
    (h_assumptionW : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
      (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
      (_hatom : Adm F), AssumptionW 1 F)
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hatom : Adm F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) (H d k₀ : ℝ) (hH : 0 < H) (hd : 0 < d)
    (hk₀ : 0 < k₀) :
    ∃ c δ ε M : ℝ, 0 < c ∧ 0 < δ ∧ 0 < ε ∧ 1 ≤ M ∧
      ∀ (n t q w : ℝ) (hq : 0 < q), M ≤ n → |t| ≤ 1 → 0 < w → w ≤ ε * n →
        k₀ ≤ q → k₀ * q ≤ w → ∀ (x y : Vertex 1) (v : ℝ), 0 ≤ v →
        let a := ((y - x).1 : ℝ)
        let b := ((y - x).2 0 : ℝ)
        0 ≤ a → a ≤ H * n → d * n < |b - t * a| →
        P {ω | intFreeCost μ t (symmSecant μ t (w / n)) q hq ω x y <
          c * |(b - t * a) / w| - v} ≤
          ENNReal.ofReal (Real.exp (-(δ * (n + |a| + |b| + v)))) := by
  have hW := h_assumptionW F hexp hatom
  obtain ⟨C, hC, hconc⟩ := measure_abs_passageTime_sub_integral_gt_le F hW
  obtain ⟨_, _, hmean⟩ := integral_passageTime_sub_timeConstant_bounds F hW
  let η := (1 + 2 * H / d)⁻¹
  have hη : 0 < η := by dsimp [η]; positivity
  obtain ⟨κ, ε, hκ, hε, hgap⟩ := sc_exists_shape_gap μ
    (h_strictConvex F hexp hatom P hP μ hμ) η hη
  let α := min (κ / (3 * (1 + 1 / d))) (k₀ / 2)
  have hα : 0 < α := lt_min (by positivity) (by positivity)
  obtain ⟨δ, hδ, hscale⟩ := sc_tight_loc_concentration_scale hC hα
  refine ⟨κ * k₀ / 4, δ, ε, max 1 δ⁻¹, by positivity, hδ, hε, le_max_left _ _, ?_⟩
  intro n t q w hq hn ht hw hsmall hqk₀ hwk₀ x y v hv a b ha haH hfar
  let S := |a| + |b|
  let R := n + |a| + |b| + v
  let e := |b - t * a|
  have hn₁ : 1 ≤ n := (le_max_left _ _).trans hn
  have hn₀ := zero_lt_one.trans_le hn₁
  have hta : |t * a| ≤ a := by
    simpa only [abs_mul, abs_of_nonneg ha, one_mul] using mul_le_mul_of_nonneg_right ht ha
  have heS : e ≤ S := by
    have hh := abs_sub b (t * a)
    dsimp only [e, S]
    rw [abs_of_nonneg ha]
    linarith only [hh, hta]
  have hSe : η * S ≤ e := by
    have hn' : n ≤ e / d := (le_div_iff₀ hd).2 (by linarith only [hfar, mul_comm n d])
    have hab := abs_add_le (b - t * a) (t * a)
    rw [sub_add_cancel, ← show e = |b - t * a| from rfl] at hab
    have hS : S ≤ e + 2 * (H * n) := by
      dsimp only [S]
      rw [abs_of_nonneg ha]
      linarith only [hab, hta, haH]
    dsimp only [η]
    rw [inv_mul_eq_div, div_le_iff₀ (by positivity : 0 < 1 + 2 * H / d)]
    calc
      S ≤ e + 2 * (H * n) := hS
      _ ≤ e + 2 * (H * (e / d)) := by gcongr
      _ = _ := by ring
  have hpoint : point y - point x = pt2 a b := by
    rw [← point_sub, sc_tight_loc_point_coords]
  have hnorm : ‖point y - point x‖ ≤ S := by
    rw [← point_sub]
    exact sc_tight_loc_norm_le _
  have hxy : x ≠ y := by
    rintro rfl
    have he : e = 0 := by simp [e, b, a]
    exact (not_lt_of_ge (mul_nonneg hd.le hn₀.le)) (he ▸ hfar)
  have hshape := hgap t (w / n) a b (ht.trans (by norm_num)) (div_pos hw hn₀)
    ((div_le_iff₀ hn₀).2 hsmall) ha hSe
  have hmean' := (hmean P hP μ hμ x y hxy).1
  rw [hpoint] at hmean'
  let L := scLinear μ t (symmSecant μ t (w / n)) (y - x)
  have hL : L + κ * S ≤ ∫ ω, (passageTime ω x y : ℝ) ∂P := hshape.trans hmean'
  have hgain : q * (κ * k₀ / 4 * |(b - t * a) / w|) ≤ κ / 4 * S := by
    rw [abs_div, abs_of_pos hw, ← show e = |b - t * a| from rfl]
    have hqw := (le_div_iff₀ hk₀).2 (by simpa only [mul_comm] using hwk₀)
    calc
      q * (κ * k₀ / 4 * (e / w)) = κ / 4 * e * (k₀ * q / w) := by ring
      _ ≤ κ / 4 * e * 1 := mul_le_mul_of_nonneg_left
        ((div_le_iff₀ hw).2 (by simpa only [one_mul] using hwk₀)) (by dsimp [e]; positivity)
      _ ≤ κ / 4 * S := by simpa only [mul_one] using mul_le_mul_of_nonneg_left heS (by positivity)
  have hnS : n ≤ S / d := (le_div_iff₀ hd).2 (by linarith only [hfar, heS, mul_comm n d])
  have hαS : α * (n + S) ≤ κ / 3 * S := calc
    _ ≤ (κ / (3 * (1 + 1 / d))) * (n + S) :=
      mul_le_mul_of_nonneg_right (min_le_left _ _) (by dsimp [S]; positivity)
    _ ≤ (κ / (3 * (1 + 1 / d))) * (S / d + S) := by gcongr
    _ = _ := by field_simp [hd.ne', show d + 1 ≠ 0 by positivity]; ring
  have hαv : α * v ≤ q * v :=
    mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (by linarith only [hqk₀, hk₀])) hv
  have hdev : α * R ≤ κ * S - q * (κ * k₀ / 4 * |(b - t * a) / w|) + q * v := by
    rw [show R = n + S + v by dsimp [R, S]; ring]
    nlinarith only [hαS, hαv, hgain, mul_nonneg hκ.le (show 0 ≤ S by dsimp [S]; positivity)]
  have hnR : n ≤ R := by
    dsimp [R]
    linarith only [abs_nonneg a, abs_nonneg b, hv]
  have hvR : 1 ≤ δ * R := by
    rw [← mul_inv_cancel₀ hδ.ne']
    exact mul_le_mul_of_nonneg_left ((le_max_right _ _).trans (hn.trans hnR)) hδ.le
  have hnormR : ‖point y - point x‖ ≤ R := hnorm.trans (by dsimp [R, S]; linarith only [hn₀, hv])
  change P _ ≤ ENNReal.ofReal (Real.exp (-(δ * R)))
  refine (measure_mono ?_).trans (hconc P hP x y hxy (δ * R) hvR)
  intro ω hω
  have hbad : ((passageTime ω x y : ℝ) - L) / q <
      κ * k₀ / 4 * |(b - t * a) / w| - v := hω
  have hh := (div_lt_iff₀ hq).1 hbad
  have habs : α * R <
      |(passageTime ω x y : ℝ) - ∫ ω', (passageTime ω' x y : ℝ) ∂P| := by
    apply lt_of_lt_of_le _ (neg_le_abs _)
    linarith only [hL, hdev, hh,
      show (κ * k₀ / 4 * |(b - t * a) / w| - v) * q =
        q * (κ * k₀ / 4 * |(b - t * a) / w|) - q * v by ring]
  exact (hscale (norm_nonneg _) hnormR).trans_lt habs

private theorem intCell_cell_offset {w t : ℝ} (hw : 0 < w) (a i u : ℤ)
    (hu : scCoordY t w (vtx a u) ∈ Icc (i : ℝ) (i + 1)) :
    |((u - round (t * a + w * i) : ℤ) : ℝ)| ≤ w + 1 / 2 := by
  have hl := (le_div_iff₀ hw).1 hu.1
  have hh := (div_le_iff₀ hw).1 hu.2
  change (i : ℝ) * w ≤ (u : ℝ) - t * a at hl
  change (u : ℝ) - t * a ≤ ((i : ℝ) + 1) * w at hh
  have h₁ : |(u : ℝ) - (t * a + w * i)| ≤ w := by
    rw [abs_le]
    constructor <;> linarith only [hl, hh, hw, show ((i : ℝ) + 1) * w = w * i + w by ring,
      mul_comm (i : ℝ) w]
  rw [Int.cast_sub]
  have h := abs_add_le ((u : ℝ) - (t * a + w * i))
    (t * a + w * i - (round (t * a + w * i) : ℤ))
  rw [show (u : ℝ) - (t * a + w * i) + (t * a + w * i - (round (t * a + w * i) : ℤ)) =
    (u : ℝ) - (round (t * a + w * i) : ℤ) by ring] at h
  linarith only [h, h₁, abs_sub_round (t * a + w * i)]

theorem intCell_far_tail
    {Adm : (F : Measure ℝ≥0) → [IsProbabilityMeasure F] → Prop}
    (h_strictConvex : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
      (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
      (_hatom : Adm F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
      (_hP : IsIIDWeights P F) (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
      StrictConvex ℝ {x : Pt 1 | μ.val x ≤ 1})
    (h_assumptionW : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
      (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
      (_hatom : Adm F), AssumptionW 1 F)
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hatom : Adm F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) (H d k₀ : ℝ) (hH : 0 < H) (hd : 0 < d)
    (hk₀ : 0 < k₀) :
    ∃ c A β ε M : ℝ, 0 < c ∧ 0 < A ∧ 0 < β ∧ 0 < ε ∧ 1 ≤ M ∧
      ∀ (n t q w : ℝ) (hq : 0 < q) (hw : 0 < w), M ≤ n → |t| ≤ 1 → w ≤ ε * n →
        k₀ ≤ q → k₀ * q ≤ w → ∀ (a i : ℤ) (v : ℝ), 0 ≤ v →
        P {ω | ∃ x y : Vertex 1, x.1 = a ∧ 0 ≤ (y.1 - a : ℤ) ∧ (y.1 - a : ℝ) ≤ H * n ∧
          intSpace t w hw a (x.2 0) ∈ Icc (i : ℝ) (i + 1) ∧
          d * n < |((y - x).2 0 : ℝ) - t * (y - x).1| ∧
          intFreeCost μ t (symmSecant μ t (w / n)) q hq ω x y <
            c * |intSpace t w hw y.1 (y.2 0) - intSpace t w hw a (x.2 0)| - v} ≤
          ENNReal.ofReal (A * Real.exp (-(β * v))) := by
  obtain ⟨c, δ, ε, M, hc, hδ, hε, hM, hpair⟩ :=
    intCell_far_pair_tail (Adm := Adm) h_strictConvex h_assumptionW F hexp hatom P hP μ hμ H d k₀
      hH hd hk₀
  let β := δ / 2
  have hβ : 0 < β := half_pos hδ
  let g (j : ℤ) := Real.exp (-(β * |(j : ℝ)|))
  have hg (j : ℤ) : 0 < g j := Real.exp_pos _
  have hs : Summable g := by simpa only [g, neg_mul] using sc_tight_loc_summable_exp_int hβ
  let G := ∑' j : ℤ, g j
  have hG : 0 < G := (hg 0).trans_le (hs.le_tsum 0 fun j _ => (hg j).le)
  refine ⟨c, G ^ 3, β, min ε 1, M, hc, by positivity, hβ, lt_min hε one_pos, hM, ?_⟩
  intro n t q w hq hw hn ht hsmall hq₀ hwq a i v hv
  have hn₁ := hM.trans hn
  have hn₀ := zero_lt_one.trans_le hn₁
  have hwε : w ≤ ε * n := hsmall.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hn₀.le)
  have hwn : w ≤ n := hsmall.trans (by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (min_le_right ε 1) hn₀.le)
  let m₀ : ℤ := round (t * a + w * i)
  let X (j : ℤ) := vtx a (m₀ + j)
  let Y (j m k : ℤ) := vtx (a + m) (m₀ + j + k)
  let E (j m k : ℤ) : Set (Config 1) :=
    {ω | 0 ≤ m ∧ (m : ℝ) ≤ H * n ∧ scCoordY t w (X j) ∈ Icc (i : ℝ) (i + 1) ∧
      d * n < |(k : ℝ) - t * m| ∧
      intFreeCost μ t (symmSecant μ t (w / n)) q hq ω (X j) (Y j m k) <
        c * |((k : ℝ) - t * m) / w| - v}
  have hE (j m k : ℤ) : P (E j m k) ≤ ENNReal.ofReal
      (Real.exp (-(β * v)) * g j * g m * g k) := by
    by_cases h : 0 ≤ m ∧ (m : ℝ) ≤ H * n ∧ scCoordY t w (X j) ∈ Icc (i : ℝ) (i + 1) ∧
        d * n < |(k : ℝ) - t * m|
    · have h₁ : (Y j m k - X j).1 = m := by simp [X, Y, vtx]
      have h₂ : (Y j m k - X j).2 0 = k := by simp [X, Y, vtx]
      have hh := hpair n t q w hq hn ht hw hwε hq₀ hwq (X j) (Y j m k) v hv
      dsimp only at hh
      rw [h₁, h₂] at hh
      have htail := hh (by exact_mod_cast h.1) h.2.1 h.2.2.2
      have hj := intCell_cell_offset hw a i (m₀ + j) h.2.2.1
      have hj' : |(j : ℝ)| ≤ w + 1 / 2 := by
        simpa only [m₀, add_sub_cancel_left] using hj
      refine ((measure_mono (s := E j m k) (fun _ hω => hω.2.2.2.2)).trans htail).trans ?_
      apply ENNReal.ofReal_le_ofReal
      dsimp only [g]
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      dsimp only [β]
      nlinarith only [mul_nonneg hδ.le (show 0 ≤ n * 2 - |(j : ℝ)| by linarith only [hj', hwn,
        hn₁]),
        mul_nonneg hδ.le (abs_nonneg (m : ℝ)), mul_nonneg hδ.le (abs_nonneg (k : ℝ)),
        mul_nonneg hδ.le hv]
    · have hE₀ : E j m k = ∅ := by
        ext ω
        exact ⟨fun hω => False.elim (h ⟨hω.1, hω.2.1, hω.2.2.1, hω.2.2.2.1⟩),
          fun hω => False.elim hω⟩
      simp only [hE₀, measure_empty, zero_le]
  have hsub :
      {ω | ∃ x y : Vertex 1, x.1 = a ∧ 0 ≤ (y.1 - a : ℤ) ∧ (y.1 - a : ℝ) ≤ H * n ∧
        intSpace t w hw a (x.2 0) ∈ Icc (i : ℝ) (i + 1) ∧
        d * n < |((y - x).2 0 : ℝ) - t * (y - x).1| ∧
        intFreeCost μ t (symmSecant μ t (w / n)) q hq ω x y <
          c * |intSpace t w hw y.1 (y.2 0) - intSpace t w hw a (x.2 0)| - v} ⊆
        ⋃ j, ⋃ m, ⋃ k, E j m k := by
    rintro ω ⟨x, y, hx, hm, hmH, hi, hfar, hbad⟩
    let j := x.2 0 - m₀
    let m := y.1 - a
    let k := y.2 0 - x.2 0
    have hX : X j = x := by
      change vtx a (m₀ + (x.2 0 - m₀)) = x
      rw [show m₀ + (x.2 0 - m₀) = x.2 0 by omega, ← hx, scCell_vtx_self]
    have hY : Y j m k = y := by
      simpa only [Y, j, m, k, add_sub_cancel, add_sub_cancel_left] using scCell_vtx_self y
    have htime : ((y - x).1 : ℝ) = (m : ℝ) := by simp [m, hx]
    have hheight : ((y - x).2 0 : ℝ) = (k : ℝ) := by simp [k]
    rw [htime, hheight] at hfar
    have hspace : intSpace t w hw y.1 (y.2 0) - intSpace t w hw a (x.2 0) =
        ((k : ℝ) - t * m) / w := by
      simp only [intSpace, scCoordY, vtx, m, k, Int.cast_sub, ← sub_div]
      rw [← hx]
      congr 1
      ring
    rw [hspace] at hbad
    exact mem_iUnion.mpr ⟨j, mem_iUnion.mpr ⟨m, mem_iUnion.mpr ⟨k, by
      exact ⟨hm, by exact_mod_cast hmH, by simpa only [X, j, add_sub_cancel, intSpace] using hi,
        hfar, by rwa [hX, hY]⟩⟩⟩⟩
  have hts : ∑' j : ℤ, ENNReal.ofReal (g j) = ENNReal.ofReal G :=
    (ENNReal.ofReal_tsum_of_nonneg (fun j => (hg j).le) hs).symm
  let V := Real.exp (-(β * v))
  have hV : 0 ≤ V := Real.exp_nonneg _
  calc
    _ ≤ P (⋃ j, ⋃ m, ⋃ k, E j m k) := measure_mono hsub
    _ ≤ ∑' j : ℤ, ∑' m : ℤ, ∑' k : ℤ, P (E j m k) :=
      (measure_iUnion_le _).trans (tsum_le_tsum fun j =>
        (measure_iUnion_le _).trans (tsum_le_tsum fun m => measure_iUnion_le _))
    _ ≤ ∑' j : ℤ, ∑' m : ℤ, ∑' k : ℤ,
        ENNReal.ofReal V * ENNReal.ofReal (g j) * ENNReal.ofReal (g m) * ENNReal.ofReal (g k) := by
      refine tsum_le_tsum fun j => tsum_le_tsum fun m =>
        tsum_le_tsum fun k => (hE j m k).trans ?_
      rw [← ENNReal.ofReal_mul hV, ← ENNReal.ofReal_mul (mul_nonneg hV (hg j).le),
        ← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg hV (hg j).le) (hg m).le)]
    _ = _ := by
      simp only [ENNReal.tsum_mul_left, hts, mul_assoc]
      rw [ENNReal.tsum_mul_right, hts, ENNReal.tsum_mul_right, hts,
        ← ENNReal.ofReal_mul hG.le, ← ENNReal.ofReal_mul hG.le, ← ENNReal.ofReal_mul hV]
      congr 1
      ring

end FPPLattice
