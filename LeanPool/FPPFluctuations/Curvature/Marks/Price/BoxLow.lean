/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import LeanPool.FPPFluctuations.Curvature.Marks.Defs.Boxes
public import LeanPool.FPPFluctuations.Curvature.Found.Useful.Defs
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.TimeConstant.IsTimeConstant
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
import LeanPool.FPPFluctuations.Curvature.Marks.Defs.ApiRadii
import LeanPool.FPPFluctuations.Curvature.Profile.Defs.BasicAPI
import LeanPool.FPPFluctuations.Lattice.Scale
import Mathlib.MeasureTheory.OuterMeasure.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The lower cost bound for excursions between sites of a candidate box (pl:4489–4493). -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice MeasureTheory Set
open scoped NNReal ENNReal BigOperators

private theorem priceBox_offset (t : ℝ) (L : ℕ) (i₀ y₀ g : ℤ) (w : ℝ) (x : Vertex 1) :
    chanOffset t L i₀ y₀ x - g * ⌊w⌋ =
      lineOffset t 0 x - (lineOffset t 0 (cutSite L i₀ y₀) + g * ⌊w⌋) := by
  rw [chanOffset, ← lineOffset_sub]
  ring

private theorem priceBox_transverse_cell {D w b x : ℝ} (hw : 0 < w)
    (hx : |x - b| ≤ D * w) :
    ∃ i : Fin (⌊2 * D⌋₊ + 1),
      b - D * w + (i : ℕ) * w ≤ x ∧ x ≤ b - D * w + (i : ℕ) * w + w := by
  let z := (x - (b - D * w)) / w
  have hz : 0 ≤ z := div_nonneg (by linarith only [(abs_le.mp hx).1]) hw.le
  have hzmax : z ≤ 2 * D := (div_le_iff₀ hw).2 (by linarith only [(abs_le.mp hx).2])
  refine ⟨⟨⌊z⌋₊, Nat.lt_succ_of_le (Nat.floor_mono hzmax)⟩, ?_, ?_⟩
  · have hlo := (le_div_iff₀ hw).1 (Nat.floor_le hz)
    change (↑⌊z⌋₊ : ℝ) * w ≤ x - (b - D * w) at hlo
    change b - D * w + (↑⌊z⌋₊ : ℝ) * w ≤ x
    linarith only [hlo]
  · have hhi := (div_lt_iff₀ hw).1 (Nat.lt_floor_add_one z)
    change x - (b - D * w) < ((↑⌊z⌋₊ : ℝ) + 1) * w at hhi
    change x ≤ b - D * w + (↑⌊z⌋₊ : ℝ) * w + w
    linarith only [hhi]

private theorem priceBox_longitudinal_size (L : ℕ) (i₀ : ℤ) (ℓ K j : ℕ) :
    boxHi L i₀ ℓ K j ≤ boxLo L i₀ ℓ K j + shortLen L ℓ K := by
  unfold boxHi boxLo
  generalize shortLen L ℓ K = s
  omega

/-- The probability of a cheap excursion between box sites decays exponentially in the
cost threshold measured in units of `Q_s` (pl:4489–4493). -/
theorem boxLow_fail_le_of_inputs
    (h_allwalk_reducedCost_lower_of_useful :
      ∀ (F : Measure ℝ≥0) [_instF : IsProbabilityMeasure F] (_hU : UsefulLaw F)
        (P : Measure (Config 1)) [_instP : IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
        (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
        ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ t : ℝ, |t| ≤ 5 / 4 → ∀ m : ℝ, 1 ≤ m → ∀ a b : ℝ,
          ∀ v : ℝ, 1 ≤ v →
          P {ω | ∃ (x y : Vertex 1) (π : (latticeGraph 1).Walk x y),
              a ≤ x.1 ∧ (x.1 : ℝ) ≤ a + m ∧ b ≤ lineOffset t 0 x ∧ lineOffset t 0 x ≤ b + scaleW μ m
              t ∧
              reducedCost μ t (deriv (slopeCost μ) t) ω π <
                c * |lineOffset t 0 (y - x)| / scaleR μ m t +
                c * (max (-((y - x).1 : ℝ)) 0 / m) * scaleR μ m t -
                C * (v + max ((y - x).1 : ℝ) 0 / m) * scaleR μ m t} ≤
            ENNReal.ofReal (C * Real.exp (-(c * v))) ∧
          P {ω | ∃ (x y : Vertex 1) (π : (latticeGraph 1).Walk x y),
              a ≤ y.1 ∧ (y.1 : ℝ) ≤ a + m ∧ b ≤ lineOffset t 0 y ∧ lineOffset t 0 y ≤ b + scaleW μ m
              t ∧
              reducedCost μ t (deriv (slopeCost μ) t) ω π <
                c * |lineOffset t 0 (y - x)| / scaleR μ m t +
                c * (max (-((y - x).1 : ℝ)) 0 / m) * scaleR μ m t -
                C * (v + max ((y - x).1 : ℝ) 0 / m) * scaleR μ m t} ≤
            ENNReal.ofReal (C * Real.exp (-(c * v))))
    (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) (h₀ : ℝ) (_hh₀ : 0 < h₀) (_hh₀' : h₀ < 1 / 10000)
    (D₁ : ℝ) (_hD₁ : 1 ≤ D₁) :
    ∃ C c₃ : ℝ, 0 < C ∧ 0 < c₃ ∧ ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 1 →
      ∀ r ∈ markRadii h₀ k, ∀ (i₀ : ℤ) (ℓ K j : ℕ) (y₀ g : ℤ), 2 ^ 8 * K ∣ ℓ →
      (ℓ : ℝ) * (k ^ 19 : ℕ) ≤ r → j < K → ((ℓ / K * k ^ 19 : ℕ) : ℝ) ≥ (r : ℝ) / (2 * K) →
      ∀ B : ℝ, 1 ≤ B →
        P {ω | ¬ BoxLow μ t (k ^ 19) i₀ y₀ ℓ K j g (scaleW μ (shortLen (k ^ 19) ℓ K) t)
          (D₁ * scaleW μ (shortLen (k ^ 19) ℓ K) t) (B * scaleR μ (shortLen (k ^ 19) ℓ K) t) ω} ≤
          ENNReal.ofReal (C * Real.exp (-(c₃ * B))) := by
  obtain ⟨c, C, hc, hC, hamp⟩ := h_allwalk_reducedCost_lower_of_useful F hU P hP μ hμ
  -- Use cells with the full short-interval length and one transverse unit.
  let N := ⌊2 * D₁⌋₊ + 1
  refine ⟨((N : ℝ) * C + 1) * Real.exp (2 * c), c / C, by positivity, by positivity, 1, ?_⟩
  intro k hk t ht r hr i₀ ℓ K j y₀ g _ _ hj hl B _
  let L := k ^ 19
  let s := shortLen L ℓ K
  let w := scaleW μ s t
  let Q := scaleR μ s t
  let a : ℝ := boxLo L i₀ ℓ K j
  let b₀ := lineOffset t 0 (cutSite L i₀ y₀) + (g : ℝ) * ⌊w⌋ - D₁ * w
  have hL : 0 < L := pow_pos (by omega) _
  obtain ⟨q, _, heq, _, _⟩ := (mem_markRadii_iff h₀ k r).1 hr
  have hrpos : 0 < r := heq ▸ mul_pos (by positivity) hL
  have hK : 0 < K := by omega
  have hspos : 0 < (s : ℝ) := lt_of_lt_of_le (div_pos (by exact_mod_cast hrpos) (by positivity)) hl
  have hs : (1 : ℝ) ≤ s := by exact_mod_cast (show 1 ≤ s by exact_mod_cast hspos)
  have hw : 0 < w := scaleW_pos μ hspos t
  have hQ : 0 < Q := (FPPLattice.Provider.scaleR_spec μ hspos t).1
  change P {ω | ¬ BoxLow μ t L i₀ y₀ ℓ K j g w (D₁ * w) (B * Q) ω} ≤ _
  by_cases hB : 2 * C ≤ B
  · let v := B / C - 1
    have hv : 1 ≤ v := by
      have hd := (le_div_iff₀ hC).2 hB
      dsimp [v]
      linarith only [hd]
    let E (i : Fin N) : Set (Config 1) :=
      {ω | ∃ (x y : Vertex 1) (p : (latticeGraph 1).Walk x y),
        a ≤ x.1 ∧ (x.1 : ℝ) ≤ a + s ∧ b₀ + (i : ℕ) * w ≤ lineOffset t 0 x ∧
        lineOffset t 0 x ≤ b₀ + (i : ℕ) * w + w ∧
        reducedCost μ t (deriv (slopeCost μ) t) ω p <
          c * |lineOffset t 0 (y - x)| / Q +
          c * (max (-((y - x).1 : ℝ)) 0 / s) * Q -
          C * (v + max ((y - x).1 : ℝ) 0 / s) * Q}
    have hbound (i : Fin N) : P (E i) ≤ ENNReal.ofReal (C * Real.exp (-(c * v))) :=
      (hamp t (ht.trans (by norm_num)) s hs a (b₀ + (i : ℕ) * w) v hv).1
    have hsub : {ω | ¬ BoxLow μ t L i₀ y₀ ℓ K j g w (D₁ * w) (B * Q) ω} ⊆ ⋃ i, E i := by
      intro ω hω
      change ¬ BoxLow μ t L i₀ y₀ ℓ K j g w (D₁ * w) (B * Q) ω at hω
      unfold BoxLow at hω
      push Not at hω
      obtain ⟨x, hx, y, hy, p, _, hp⟩ := hω
      have hcols := priceBox_longitudinal_size L i₀ ℓ K j
      have hxlo : a ≤ x.1 := by dsimp only [a]; exact_mod_cast hx.1
      have hxhi : (x.1 : ℝ) ≤ a + s := by dsimp only [a, s]; exact_mod_cast hx.2.1.trans hcols
      have hyhi : (y.1 : ℝ) ≤ a + s := by dsimp only [a, s]; exact_mod_cast hy.2.1.trans hcols
      have hdist : ((y - x).1 : ℝ) ≤ s := by
        change (↑(y.1 - x.1) : ℝ) ≤ s
        rw [Int.cast_sub]
        linarith only [hyhi, hxlo]
      have hright : max ((y - x).1 : ℝ) 0 / s ≤ 1 :=
        (div_le_one hspos).2 (max_le hdist hspos.le)
      have hleft : 0 ≤ c * |lineOffset t 0 (y - x)| / Q +
          c * (max (-((y - x).1 : ℝ)) 0 / s) * Q := by positivity
      have hterm : C * (v + max ((y - x).1 : ℝ) 0 / s) ≤ B := calc
        _ ≤ C * (v + 1) := mul_le_mul_of_nonneg_left (add_le_add_right hright _) hC.le
        _ = B := by dsimp [v]; field_simp; ring
      have hstrip := hx.2.2
      rw [priceBox_offset] at hstrip
      obtain ⟨i, hi₁, hi₂⟩ := priceBox_transverse_cell hw hstrip
      refine mem_iUnion.mpr ⟨i, x, y, p, hxlo, hxhi, hi₁, hi₂, hp.trans_le ?_⟩
      have htermQ := mul_le_mul_of_nonneg_right hterm hQ.le
      linarith only [hleft, htermQ]
    calc
      _ ≤ P (⋃ i, E i) := measure_mono hsub
      _ ≤ ∑ i, P (E i) := measure_iUnion_fintype_le P E
      _ ≤ ∑ _i : Fin N, ENNReal.ofReal (C * Real.exp (-(c * v))) :=
        Finset.sum_le_sum fun i _ => hbound i
      _ = ENNReal.ofReal ((N : ℝ) * (C * Real.exp (-(c * v)))) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ENNReal.ofReal_mul (Nat.cast_nonneg N), ENNReal.ofReal_natCast]
      _ ≤ _ := by
        apply ENNReal.ofReal_le_ofReal
        rw [show -(c * v) = c + -(c / C * B) by dsimp [v]; ring, Real.exp_add, mul_assoc]
        have he : Real.exp c ≤ Real.exp (2 * c) := Real.exp_le_exp.mpr (by linarith only [hc])
        simp only [← mul_assoc]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul (le_add_of_nonneg_right zero_le_one) he (Real.exp_nonneg _) (by positivity))
          (Real.exp_nonneg _)
  · have hsmall : -(2 * c) ≤ -(c / C * B) := by
      have hmul := mul_le_mul_of_nonneg_left (le_of_not_ge hB) (by positivity : 0 ≤ c / C)
      have heq : c / C * (2 * C) = 2 * c := by field_simp
      linarith only [hmul, heq]
    refine ((measure_mono (subset_univ _)).trans_eq (measure_univ (μ := P))).trans ?_
    rw [← ENNReal.ofReal_one]
    apply ENNReal.ofReal_le_ofReal
    have hNC : 0 ≤ (N : ℝ) * C := by positivity
    have hfac : (1 : ℝ) ≤ (N : ℝ) * C + 1 := by linarith only [hNC]
    calc
      1 = Real.exp (2 * c) * Real.exp (-(2 * c)) := by rw [← Real.exp_add]; simp
      _ ≤ _ := by
        rw [mul_assoc]
        conv_lhs => rw [← one_mul (Real.exp (2 * c) * Real.exp (-(2 * c)))]
        exact mul_le_mul hfac
          (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hsmall) (Real.exp_nonneg _))
          (by positivity) (by positivity)

end FPPCurvature
