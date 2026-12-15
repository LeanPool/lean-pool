/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Profile.Defs.Basic
import LeanPool.FPPFluctuations.Curvature.Profile.Defs.BasicAPI
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Transfer from integer increments to the interpolated process, and normalization of the tail
parameter.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology BigOperators

namespace FPPCurvature

theorem rough_measure_union_tail {Ω : Type} [MeasurableSpace Ω] (Q : Measure Ω)
    (E G : Set Ω) (C D z : ℝ) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hE : Q E ≤ ENNReal.ofReal (C * Real.exp z))
    (hG : Q G ≤ ENNReal.ofReal (D * Real.exp z)) :
    Q (E ∪ G) ≤ ENNReal.ofReal ((C + D) * Real.exp z) := by
  apply (measure_union_le _ _).trans ((add_le_add hE hG).trans _)
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_mul]

theorem rough_exp_tail_mono {c c' C C' θ θ' v : ℝ} (hc : 0 ≤ c) (hC : 0 ≤ C)
    (hcc : c ≤ c') (hCC : C' ≤ C) (hθθ : θ ≤ θ') (hv : 1 ≤ v) :
    ENNReal.ofReal (C' * Real.exp (-(c' * v ^ θ'))) ≤
      ENNReal.ofReal (C * Real.exp (-(c * v ^ θ))) := by
  have hp := Real.rpow_le_rpow_of_exponent_le hv hθθ
  have hv0 := zero_lt_one.trans_le hv
  apply ENNReal.ofReal_le_ofReal
  exact (mul_le_mul_of_nonneg_right hCC (Real.exp_nonneg _)).trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg
      (mul_le_mul hcc hp (Real.rpow_nonneg hv0.le _) (hc.trans hcc)))) hC)

private theorem rough_interp_minus_floor (f : ℤ → ℝ) (x : ℝ) :
    |linInterp f x - f ⌊x⌋| ≤ |f (⌊x⌋ + 1) - f ⌊x⌋| := by
  rw [linInterp, add_sub_cancel_left, abs_mul, abs_of_nonneg (sub_nonneg.mpr (Int.floor_le x))]
  exact mul_le_of_le_one_left (abs_nonneg _) (by linarith only [Int.lt_floor_add_one x])

private theorem rough_abs_floor_sub {x y : ℝ} (h : 1 ≤ |x - y|) :
    |(⌊x⌋ : ℝ) - ⌊y⌋| ≤ 2 * |x - y| := by
  have hx₀ := Int.floor_le x
  have hx₁ := Int.lt_floor_add_one x
  have hy₀ := Int.floor_le y
  have hy₁ := Int.lt_floor_add_one y
  exact abs_le.mpr ⟨by linarith only [hx₀, hx₁, hy₀, hy₁, h, neg_abs_le (x - y)],
    by linarith only [hx₀, hx₁, hy₀, hy₁, h, le_abs_self (x - y)]⟩

private theorem rough_interp_pointwise (f : ℤ → ℝ) (x y A : ℝ) (hA : 0 ≤ A)
    (h₁ : |f (⌊x⌋ + 1) - f ⌊x⌋| ≤ A) (h₂ : |f (⌊y⌋ + 1) - f ⌊y⌋| ≤ A)
    (h₃ : |f ⌊x⌋ - f ⌊y⌋| ≤ A * Real.sqrt |(⌊x⌋ : ℝ) - ⌊y⌋|) :
    |linInterp f x - linInterp f y| ≤ 4 * A * Real.sqrt |x - y| := by
  by_cases hd : |x - y| ≤ 1
  · have hs : |x - y| ≤ Real.sqrt |x - y| :=
      Real.le_sqrt_of_sq_le (by nlinarith only [mul_nonneg (abs_nonneg (x-y)) (sub_nonneg.mpr hd)])
    calc
      _ ≤ |x - y| * (|f (⌊x⌋ + 1) - f ⌊x⌋| + |f (⌊y⌋ + 1) - f ⌊y⌋|) :=
        abs_linInterp_sub_le f hd
      _ ≤ Real.sqrt |x - y| * (A + A) :=
        mul_le_mul hs (add_le_add h₁ h₂) (add_nonneg (abs_nonneg _) (abs_nonneg _))
          (Real.sqrt_nonneg _)
      _ ≤ _ := by nlinarith only [mul_nonneg hA (Real.sqrt_nonneg |x-y|)]
  · have hdo : 1 ≤ |x - y| := (lt_of_not_ge hd).le
    have hs : 1 ≤ Real.sqrt |x - y| := by
      simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hdo
    have hsf : Real.sqrt |(⌊x⌋ : ℝ) - ⌊y⌋| ≤ 2 * Real.sqrt |x - y| := by
      apply (Real.sqrt_le_sqrt (rough_abs_floor_sub hdo)).trans
      rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
      exact mul_le_mul_of_nonneg_right (Real.sqrt_le_left (by norm_num) |>.mpr (by norm_num))
        (Real.sqrt_nonneg _)
    have hmiddle := h₃.trans (mul_le_mul_of_nonneg_left hsf hA)
    have ha := rough_interp_minus_floor f x |>.trans h₁
    have hb := rough_interp_minus_floor f y |>.trans h₂
    have htri := (abs_sub_le (linInterp f x) (f ⌊y⌋) (linInterp f y)).trans
      (add_le_add (abs_sub_le (linInterp f x) (f ⌊x⌋) (f ⌊y⌋)) le_rfl)
    rw [abs_sub_comm (f ⌊y⌋) (linInterp f y)] at htri
    nlinarith only [htri, ha, hb, hmiddle, mul_le_mul_of_nonneg_left hs hA]

/-- Linear interpolation increases the increment threshold by a universal factor. -/
theorem rough_interp_tail {Ω : Type} [MeasurableSpace Ω] (Q : Measure Ω)
    (X : ℤ → Ω → ℝ) (K c C θ p : ℝ) (hK : 0 ≤ K) (hC : 0 ≤ C)
    (hinc : ∀ i j : ℤ, i ≠ j → ∀ v : ℝ, 1 ≤ v →
      Q {ω | K * v ^ p * Real.sqrt |(i : ℝ) - j| < |X i ω - X j ω|} ≤
        ENNReal.ofReal (C * Real.exp (-(c * v ^ θ)))) (x y v : ℝ) (hv : 1 ≤ v) :
    Q {ω | (4 * K) * v ^ p * Real.sqrt |x - y| <
      |linInterp (fun i => X i ω) x - linInterp (fun i => X i ω) y|} ≤
      ENNReal.ofReal ((3 * C) * Real.exp (-(c * v ^ θ))) := by
  let A := K * v ^ p
  have hA : 0 ≤ A := mul_nonneg hK (Real.rpow_nonneg (zero_le_one.trans hv) _)
  let E (i j : ℤ) : Set Ω := {ω | A * Real.sqrt |(i : ℝ) - j| < |X i ω - X j ω|}
  have hE (i j : ℤ) : Q (E i j) ≤ ENNReal.ofReal (C * Real.exp (-(c * v ^ θ))) := by
    by_cases h : i = j
    · simp [E, h]
    · exact hinc i j h v hv
  have hdom : {ω | (4 * K) * v ^ p * Real.sqrt |x - y| <
      |linInterp (fun i => X i ω) x - linInterp (fun i => X i ω) y|} ⊆
      E (⌊x⌋ + 1) ⌊x⌋ ∪ E (⌊y⌋ + 1) ⌊y⌋ ∪ E ⌊x⌋ ⌊y⌋ := by
    intro ω hω
    by_contra hn
    have hu (i : ℤ) (hi : ω ∉ E (i + 1) i) : |X (i + 1) ω - X i ω| ≤ A := by
      have hh : |X (i + 1) ω - X i ω| ≤ A * Real.sqrt |((i + 1 : ℤ) : ℝ) - i| :=
        le_of_not_gt (fun h => hi h)
      simpa only [Int.cast_add, Int.cast_one, add_sub_cancel_left, abs_one, Real.sqrt_one,
        mul_one] using hh
    have h := rough_interp_pointwise (fun i => X i ω) x y A hA
      (hu _ (fun h => hn (Or.inl (Or.inl h))))
      (hu _ (fun h => hn (Or.inl (Or.inr h))))
      (le_of_not_gt (fun h => hn (Or.inr h)))
    apply (not_lt_of_ge h)
    change (4 * K) * v ^ p * Real.sqrt |x - y| < _ at hω
    simpa only [A, mul_assoc] using hω
  refine (measure_mono hdom).trans ?_
  have h₁ := rough_measure_union_tail Q _ _ C C (-(c * v ^ θ)) hC hC
    (hE (⌊x⌋ + 1) ⌊x⌋) (hE (⌊y⌋ + 1) ⌊y⌋)
  have h₂ := rough_measure_union_tail Q _ _ (C + C) C (-(c * v ^ θ))
    (add_nonneg hC hC) hC h₁ (hE ⌊x⌋ ⌊y⌋)
  convert h₂ using 2
  ring

/-- Absorb the polynomial threshold into the exponent of the stretched exponential. -/
theorem rough_normalize_tail {Ω : Type} [MeasurableSpace Ω] (Q : Measure Ω)
    [IsProbabilityMeasure Q] (K c C θ p : ℝ)
    (hK : 0 < K) (hc : 0 < c) (hC : 0 < C) (hθ : 0 < θ) (hp : 0 < p) :
    ∃ c' C' θ' : ℝ, 0 < c' ∧ 0 < C' ∧ 0 < θ' ∧
      ∀ (X : Ω → ℝ) (d : ℝ), 0 ≤ d →
        (∀ v : ℝ, 1 ≤ v → Q {ω | K * v ^ p * d < X ω} ≤
          ENNReal.ofReal (C * Real.exp (-(c * v ^ θ)))) →
        ∀ v : ℝ, 1 ≤ v → Q {ω | v * d < X ω} ≤ ENNReal.ofReal (C' * Real.exp (-(c' * v ^ θ'))) := by
  let θ' := θ / p
  let c' := c / K ^ θ'
  let C' := max C (Real.exp c)
  have hθ' : 0 < θ' := div_pos hθ hp
  have hc' : 0 < c' := div_pos hc (Real.rpow_pos_of_pos hK _)
  refine ⟨c', C', θ', hc', (by positivity), hθ', fun X d _ hX v hv => ?_⟩
  have hv0 := zero_lt_one.trans_le hv
  have he : c * (v / K) ^ θ' = c' * v ^ θ' := by
    rw [Real.div_rpow hv0.le hK.le]
    dsimp [c']
    ring
  by_cases hk : K ≤ v
  · let z := (v / K) ^ p⁻¹
    have hz : 1 ≤ z := Real.one_le_rpow ((one_le_div hK).mpr hk) (inv_nonneg.mpr hp.le)
    have hz₁ : K * z ^ p = v := by
      rw [← Real.rpow_mul (by positivity : 0 ≤ v / K), inv_mul_cancel₀ hp.ne', Real.rpow_one]
      field_simp
    have hz₂ : c * z ^ θ = c' * v ^ θ' := by
      rw [← Real.rpow_mul (by positivity : 0 ≤ v / K), show p⁻¹ * θ = θ' by
        dsimp [θ']; rw [div_eq_mul_inv, mul_comm], he]
    have h := hX z hz
    rw [hz₁, hz₂] at h
    exact h.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left _ _) (by
      positivity)))
  · have hpow : (v / K) ^ θ' ≤ 1 :=
      Real.rpow_le_one (by positivity) ((div_le_one hK).mpr (le_of_not_ge hk)) hθ'.le
    have hle : c' * v ^ θ' ≤ c := he ▸ mul_le_of_le_one_right hc.le hpow
    refine le_trans (measure_mono (subset_univ _)) ?_
    rw [measure_univ]
    have H : 1 ≤ C' * Real.exp (-(c' * v ^ θ')) := calc
      1 ≤ Real.exp (c + -(c' * v ^ θ')) := Real.one_le_exp_iff.mpr (by linarith only [hle])
      _ ≤ _ := by
        rw [Real.exp_add]
        exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_nonneg _)
    exact ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal H

end FPPCurvature
