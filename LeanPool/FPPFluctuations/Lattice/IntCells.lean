/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.IntCells.Strip
public import LeanPool.FPPFluctuations.Lattice.IntCoordinates
public import LeanPool.FPPFluctuations.Lattice.ScScale.Defs
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.TimeConstant.IsTimeConstant
public import LeanPool.FPPFluctuations.CurvatureVariance.Statements.Weights.AssumptionW
import LeanPool.FPPFluctuations.Lattice.IntCells.Far
import LeanPool.FPPFluctuations.Lattice.IntCells.NearCell
import LeanPool.FPPFluctuations.Lattice.IntCells.NearSum
import LeanPool.FPPFluctuations.Lattice.IntCells.Scales
import LeanPool.FPPFluctuations.Lattice.ScCell.Geometry
import LeanPool.FPPFluctuations.Lattice.ThmD
import Mathlib.Tactic.Linarith

/-! Uniform lower bounds from one intrinsic cell, with variable terminal time. -/

public section

namespace FPPLattice

open CurvatureVariance MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

/-- The uniform free-cell deficit of `intrinsic.tex`, lines 238–260, given the intrinsic
pair and cap estimates. -/
theorem int_cell_deficit_of_inputs
    {Adm : (F : Measure ℝ≥0) → [IsProbabilityMeasure F] → Prop}
    (h_strictConvex : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
      (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
      (_hatom : Adm F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
      (_hP : IsIIDWeights P F) (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
      StrictConvex ℝ {x : Pt 1 | μ.val x ≤ 1})
    (h_assumptionW : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
      (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
      (_hatom : Adm F), AssumptionW 1 F)
    (h_int_free_connect :
      ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
        (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
        (_hatom : Adm F)
        (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
        (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
        ∀ K : ℝ, 1 ≤ K → ∃ C θ : ℝ, 0 < C ∧ 0 < θ ∧ θ ≤ 1 / 32 ∧
          ∀ a : ℝ, 0 < a → a ≤ 1 → ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ t : ℝ, |t| ≤ 1 →
            ∀ n : ℕ, n₀ ≤ n → ∀ q w : ℝ, ∀ hq : 0 < q,
            0 < w → scaleR μ n t ≤ q → q ≤ K * envelopeB μ (1 / 10) 1 n t → envelopeB μ (1 / 10) 1 n
            t ≤ K * q →
            (n : ℝ) * secondDiff μ t (w / n) = q →
            ∀ x : Vertex 1, ∀ v : ℝ, 1 ≤ v →
              let b := symmSecant μ t (w / n)
              P {ω | ∃ d : Vertex 1, |(d.1 : ℝ) - a * n| ≤ θ * a * n ∧
                |(d.2 0 : ℝ) - t * d.1| ≤ θ * a * w ∧
                (C * a ^ (1 / 10 : ℝ) * v ^ 2 < intFreeCost μ t b q hq ω x (x + d) ∨
                  C * a ^ (1 / 10 : ℝ) * v ^ 2 < intFreeCost μ t b q hq ω (x - d) x)} ≤
                ENNReal.ofReal (C * Real.exp (-v)))
    (h_int_pair_tail :
      ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
        (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
        (_hatom : Adm F)
        (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
        (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
        ∀ K : ℝ, 1 ≤ K → ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, |t| ≤ 1 →
          ∀ n : ℕ, 1 ≤ n → ∀ q w : ℝ, 0 < q → 0 < w → envelopeB μ (1 / 10) 1 n t ≤ K * q → w ≤ q ^ 2
          →
          ∀ a i : ℤ, ∀ m : ℕ, 1 ≤ m → ∀ j : ℤ, |(j : ℝ) / m| ≤ 2 →
          ∀ v : ℝ, 1 ≤ v →
            P {ω | C * q * v ^ 2 * (intTimeFactor ((m : ℝ) / n) +
                Real.sqrt (|(j - t * m) / w|)) <
              |(passageTime ω (vtx a i) (vtx (a + m) (i + j)) : ℝ) -
                m * slopeCost μ ((j : ℝ) / m)|} ≤ ENNReal.ofReal (Real.exp (-v)))
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hatom : Adm F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    ∀ K H : ℝ, 1 ≤ K → 0 < H → ∃ c A b θ : ℝ, 0 < c ∧ 0 < A ∧ 0 < b ∧ 0 < θ ∧
      ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ t : ℝ, |t| ≤ 1 → ∀ n : ℕ, n₀ ≤ n →
      ∀ q w : ℝ, ∀ hq : 0 < q, ∀ hw : 0 < w,
      scaleR μ n t ≤ q → q ≤ K * envelopeB μ (1 / 10) 1 n t → envelopeB μ (1 / 10) 1 n t ≤ K * q →
      (n : ℝ) * secondDiff μ t (w / n) = q →
      ∀ a i : ℤ, ∀ v : ℝ, 1 ≤ v →
        let p := symmSecant μ t (w / n)
        P {ω | ∃ x y : Vertex 1,
          x.1 = a ∧ 0 ≤ (y.1 - a : ℤ) ∧ (y.1 - a : ℝ) ≤ H * n ∧
          intSpace t w hw a (x.2 0) ∈ Icc (i : ℝ) (i + 1) ∧
          intFreeCost μ t p q hq ω x y <
            c * |intSpace t w hw y.1 (y.2 0) - intSpace t w hw a (x.2 0)| - v} ≤
          ENNReal.ofReal (A * Real.exp (-(b * v ^ θ))) := by
  intro K H hK hH
  obtain ⟨U, θ, hU, hθ, hθ', hc⟩ := h_int_free_connect F hexp hatom P hP μ hμ K hK
  obtain ⟨N₁, hN₁, hcap⟩ := hc 1 one_pos le_rfl
  obtain ⟨D, hD, hpair⟩ := h_int_pair_tail F hexp hatom P hP μ hμ K hK
  obtain ⟨B, C, hB, hC, hnearCell⟩ := intCell_near_cell_tail P μ H θ U D hH hθ hθ' hU hD
  obtain ⟨A₁, β₁, L, hA₁, hβ₁, hL, hnear⟩ := intCell_near_sum P B C hB hC
  obtain ⟨k, hk, hlow⟩ := intCell_scale_lower μ K hK
  obtain ⟨c₂, A₂, β₂, ε, N₂, hc₂, hA₂, hβ₂, hε, _, hfar⟩ :=
    intCell_far_tail (Adm := Adm) h_strictConvex h_assumptionW F hexp hatom P hP μ hμ H (1 / 4) k hH
    (by norm_num) hk
  obtain ⟨N₃, _, hupper⟩ :=
    intCell_scale_upper μ (h_strictConvex F hexp hatom P hP μ hμ)
      K ε hK hε
  obtain ⟨N₄, _, hmesh⟩ := intCell_scale_mesh_threshold k θ hk hθ
  obtain ⟨N, hN⟩ := exists_nat_ge (max N₂ (max N₃ N₄))
  let c := min (1 / 2) c₂
  let β := min β₁ β₂
  let A := A₁ + A₂ + Real.exp (β * L ^ (1 / 4 : ℝ))
  have hβ : 0 < β := lt_min hβ₁ hβ₂
  have hA : 0 < A := by dsimp [A]; positivity
  refine ⟨c, A, β, 1 / 4, lt_min (by norm_num) hc₂, hA, hβ, by norm_num,
    max N₁ N, hN₁.trans (le_max_left _ _), ?_⟩
  intro t ht n hn q w hq hw hR hqu hql heq a i v hv p
  have hn₁ := (hN₁.trans (le_max_left N₁ N)).trans hn
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn₁
  have hn₀ := zero_lt_one.trans_le hnR
  have hnN : (N : ℝ) ≤ n := by exact_mod_cast (le_max_right N₁ N).trans hn
  let Y := scCoordY t w
  have hY (x : Vertex 1) : intSpace t w hw x.1 (x.2 0) = Y x := by
    rw [intSpace, scCell_vtx_self]
  by_cases hvL : L ≤ v
  · have hn₂ := (le_max_left N₂ (max N₃ N₄)).trans (hN.trans hnN)
    have hn₃ := (le_max_left N₃ N₄).trans ((le_max_right N₂ (max N₃ N₄)).trans (hN.trans hnN))
    have hn₄ := (le_max_right N₃ N₄).trans ((le_max_right N₂ (max N₃ N₄)).trans (hN.trans hnN))
    obtain ⟨hwε, hwq⟩ := hupper hn₃ ht hq hw hR hqu heq
    have hwε' := hwε.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hn₀.le)
    have hwn := hwε.trans (by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right (min_le_right ε 1) hn₀.le)
    obtain ⟨hqk, hwk⟩ := hlow hnR ht hw hql heq
    obtain ⟨hq₀, hθn, hθw⟩ := hmesh hn₄ hqk hwk
    let Q (x y : Vertex 1) : Prop := x.1 = a ∧ 0 ≤ (y.1 - a : ℤ) ∧ (y.1 - a : ℝ) ≤ H * n ∧
      |((y - x).2 0 : ℝ) - t * (y - x).1| ≤ n / 4
    have hnear' := hnear i Y Q (fun ω x y => intFreeCost μ t p q hq ω x y)
      (by
        intro j u hu
        have hcap' := hcap t ht n ((le_max_left N₁ N).trans hn) q w hq hw hR hqu hql heq
        have hpair' := hpair t ht n hn₁ q w hq hw hql hwq
        have hh := hnearCell n t q w hq hn₀ hw hwn ht hθn hθw heq u hu
          (by
            intro x
            simpa only [one_mul, Real.one_rpow, mul_one] using hcap' x u hu)
          (fun a i m hm j hj => hpair' a i m hm j hj u hu) a i j
        refine (measure_mono ?_).trans hh
        rintro ω ⟨x, y, ⟨hx, hxy, hHn, hnclose⟩, hi, hj, hcost⟩
        exact ⟨x, y, hx, hxy, hHn, hi, hj, hnclose, hcost⟩) v hvL
    have hfar' := hfar n t q w hq hw hn₂ ht hwε' hq₀ hwk a i v (zero_le_one.trans hv)
    refine (measure_mono ?_).trans ((measure_union_le _ _).trans ((add_le_add hnear' hfar').trans
    ?_))
    · rintro ω ⟨x, y, hx, hxy, hnH, hi, hcost⟩
      have hXa : intSpace t w hw a (x.2 0) = Y x := by rw [← hx, hY]
      rw [hY, hXa] at hcost
      rcases le_or_gt |((y - x).2 0 : ℝ) - t * (y - x).1| ((n : ℝ) / 4) with h | h
      · refine Or.inl ⟨x, y, ⟨hx, hxy, hnH, h⟩, hXa ▸ hi, hcost.trans_le ?_⟩
        have hh := mul_le_mul_of_nonneg_right (min_le_left (1 / 2 : ℝ) c₂) (abs_nonneg (Y y - Y x))
        linarith only [hh]
      · refine Or.inr ⟨x, y, hx, hxy, hnH, hi, ?_, ?_⟩
        · linarith only [h]
        · rw [hY, hXa]
          exact hcost.trans_le (sub_le_sub_right
            (mul_le_mul_of_nonneg_right (min_le_right (1 / 2 : ℝ) c₂) (abs_nonneg _)) _)
    · let V := v ^ (1 / 4 : ℝ)
      have hV : 0 ≤ V := by dsimp [V]; positivity
      have hVv : V ≤ v := by
        simpa only [V, Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hv
          (show (1 / 4 : ℝ) ≤ 1 by norm_num)
      have h₁ : Real.exp (-(β₁ * V)) ≤ Real.exp (-(β * V)) :=
        Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right (min_le_left _ _) hV))
      have h₂ : Real.exp (-(β₂ * v)) ≤ Real.exp (-(β * V)) :=
        Real.exp_le_exp.mpr (neg_le_neg
          ((mul_le_mul_of_nonneg_right (min_le_right _ _) hV).trans
            (mul_le_mul_of_nonneg_left hVv hβ₂.le)))
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      calc
        _ ≤ A₁ * Real.exp (-(β * V)) + A₂ * Real.exp (-(β * V)) :=
          add_le_add (mul_le_mul_of_nonneg_left h₁ hA₁.le) (mul_le_mul_of_nonneg_left h₂ hA₂.le)
        _ ≤ _ := by
          rw [← add_mul]
          exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (Real.exp_nonneg _))
            (Real.exp_nonneg _)
  · have hV := Real.rpow_le_rpow (zero_le_one.trans hv) (le_of_not_ge hvL)
      (show 0 ≤ (1 / 4 : ℝ) by norm_num)
    have hle : 1 ≤ A * Real.exp (-(β * v ^ (1 / 4 : ℝ))) := calc
      1 = Real.exp (β * L ^ (1 / 4 : ℝ)) * Real.exp (-(β * L ^ (1 / 4 : ℝ))) := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      _ ≤ _ := mul_le_mul (le_add_of_nonneg_left (by positivity : 0 ≤ A₁ + A₂))
        (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left hV hβ.le)))
        (Real.exp_nonneg _) hA.le
    exact prob_le_one.trans (by simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hle)

end FPPLattice
