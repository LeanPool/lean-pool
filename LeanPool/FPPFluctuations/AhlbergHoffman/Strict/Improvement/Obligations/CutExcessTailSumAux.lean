/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.IntegratedTails
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.CutExcessStationaryAuxMeas
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.SparsePathAuxBasic
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Marks

/-! Bounds for sums of the cut-excess tails. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace AhlbergHoffman.Strict.Improvement.CutExcessTailSumAux

/-- Integration of a power tail. -/
theorem lintegral_power_tail {a T : ℝ} (ha : a < -1) (hT : 0 < T) :
    ∫⁻ t in Ioi T, ENNReal.ofReal (t ^ a) =
      ENNReal.ofReal (-(T ^ (a + 1)) / (a + 1)) := by
  have hint := integrableOn_Ioi_rpow_of_lt ha hT
  have hnn : 0 ≤ᵐ[volume.restrict (Ioi T)] fun t : ℝ => t ^ a := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact Real.rpow_nonneg (hT.trans ht).le _
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn, integral_Ioi_rpow_of_lt ha hT]

/-- The square root of a squared nonnegative power tail. -/
theorem sqrt_power_tail {B t a : ℝ} (hB : 0 ≤ B) (ht : 0 ≤ t) :
    Real.sqrt ((B * t ^ a) ^ 2) = B * t ^ a := by
  exact Real.sqrt_sq (mul_nonneg hB (Real.rpow_nonneg ht _))

/-- The integrated-tail bracket for a polynomial tail. -/
theorem power_bracket {B a T : ℝ} (hB : 0 ≤ B) (ha : a < -1) (hT : 0 < T) :
    ENNReal.ofReal (T * Real.sqrt ((B * T ^ a) ^ 2)) +
      (∫⁻ t in Ioi T, ENNReal.ofReal (Real.sqrt ((B * t ^ a) ^ 2))) =
      ENNReal.ofReal ((B * (1 - 1 / (a + 1))) * T ^ (a + 1)) := by
  rw [sqrt_power_tail hB hT.le]
  have he : (∫⁻ t in Ioi T, ENNReal.ofReal (Real.sqrt ((B * t ^ a) ^ 2))) =
      ENNReal.ofReal B * ENNReal.ofReal (-(T ^ (a + 1)) / (a + 1)) := by
    calc
      _ = ∫⁻ t in Ioi T, ENNReal.ofReal (B * t ^ a) :=
        setLIntegral_congr_fun measurableSet_Ioi fun t ht => by
          rw [sqrt_power_tail hB (hT.trans ht).le]
      _ = _ := by
        simp_rw [ENNReal.ofReal_mul hB]
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_power_tail ha hT]
  rw [he, ← ENNReal.ofReal_mul hB, ← ENNReal.ofReal_add
    (mul_nonneg hT.le (mul_nonneg hB (Real.rpow_nonneg hT.le _)))
    (mul_nonneg hB (div_nonneg_of_nonpos (neg_nonpos.mpr (Real.rpow_nonneg hT.le _))
      (by linarith : a + 1 ≤ 0)))]
  congr 1
  rw [Real.rpow_add hT]
  simp only [Real.rpow_one]
  ring

/-- Uniform list estimate for polynomial tails. -/
theorem polynomial_lists (q : ℕ+) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ {Ω : Type} [MeasurableSpace Ω]
      (Q : Measure Ω) [IsProbabilityMeasure Q] (U : ℤ × ℤ → Ω → ℝ≥0)
      (_hU : ∀ z, Measurable (U z)) (col : ℤ × ℤ → Fin q)
      (_hind : ∀ r : Fin q, iIndepFun (fun z : {z : ℤ × ℤ // col z = r} => U z) Q)
      (B a : ℝ) (_hB : 0 ≤ B) (_ha : a < -1)
      (_htail : ∀ z t, 1 ≤ t → Q {ω | t < (U z ω : ℝ)} ≤
        ENNReal.ofReal ((B * t ^ a) ^ 2)) (T : ℝ) (_hT : 1 ≤ T) (R : ℕ),
      ∫⁻ ω, ⨆ (l : List (ℤ × ℤ))
        (_ : (List.zipWith (fun a b : ℤ × ℤ => |a.1 - b.1| + |a.2 - b.2|)
          l ((0, 0) :: l)).sum ≤ (R : ℤ)),
        ∑ z ∈ l.toFinset, (if T < (U z ω : ℝ) then (U z ω : ℝ≥0∞) else 0) ∂Q ≤
      ENNReal.ofReal ((C₀ * (B * (1 - 1 / (a + 1)))) * ((R : ℝ) + 1) * T ^ (a + 1)) := by
  obtain ⟨C₀, hC₀, hbound⟩ := (integrated_tails q).1
  refine ⟨C₀, hC₀, ?_⟩
  intro Ω _ Q _ U hU col hind B a hB ha htail T hT R
  have hT₀ : 0 < T := lt_of_lt_of_le zero_lt_one hT
  have hh := hbound Ω Q U hU col hind T hT₀.le
    (fun t => (B * t ^ a) ^ 2) (fun z t ht => htail z t (hT.trans ht)) R
  rw [power_bracket hB ha hT₀, ← ENNReal.ofReal_mul (by positivity : 0 ≤ C₀ * ((R : ℝ) + 1))] at hh
  convert hh using 1
  congr 1
  ring

/-- The registered cut tail is dominated by a squared power tail. -/
theorem cut_tail_power {C t : ℝ} (hC : 0 ≤ C) (ht : 0 < t) (m : ℕ) :
    4 * min 1 (ENNReal.ofReal (C / t) ^ m) ≤
      ENNReal.ofReal (((2 * (C ^ m + 1)) * t ^ (-(m : ℝ) / 2)) ^ 2) := by
  have hp : (t ^ (-(m : ℝ) / 2)) ^ 2 = (t ^ m)⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul ht.le]
    norm_num only [Nat.cast_ofNat]
    rw [show (-(m : ℝ) / 2) * (2 : ℝ) = -(m : ℝ) by ring,
      Real.rpow_neg ht.le, Real.rpow_natCast]
  have hc : 4 * C ^ m ≤ (2 * (C ^ m + 1)) ^ 2 := by
    have hd := pow_nonneg hC m
    nlinarith only [hd, sq_nonneg (C ^ m)]
  calc
    _ ≤ 4 * ENNReal.ofReal (C / t) ^ m := mul_le_mul le_rfl (min_le_right _ _) zero_le zero_le
    _ = ENNReal.ofReal (4 * (C / t) ^ m) := by
      rw [← ENNReal.ofReal_pow (div_nonneg hC ht.le), ENNReal.ofReal_mul (by norm_num)]
      norm_num
    _ ≤ _ := by
      apply ENNReal.ofReal_le_ofReal
      rw [mul_pow, hp, div_pow, div_eq_mul_inv]
      simpa only [mul_assoc] using
        mul_le_mul_of_nonneg_right hc (inv_nonneg.mpr (pow_nonneg ht.le m))

variable {P : Measure Config} [IsProbabilityMeasure P] {μ : PlaneNorm} {f : FlatFace μ}
  {g : RoadGeometry f} {n : ℕ+}

/-- The mean control bound makes each excess finite almost surely. -/
theorem ae_finite (π : RoadPair P g n) (ap : AccessParams) (b : ℤ × ℤ) (C : ℝ)
    (hmean : letI := worldMeasurableSpace π.U (Bool × ℤ)
      ∀ ℓ : Bool × ℤ, ∫⁻ x, cutControl π ap.S ap.rObs ap.K ap.H ap.aₙ b ℓ x
        ∂(worldLaw P π.U (Bool × ℤ)) ≤ ENNReal.ofReal C) :
    letI := worldMeasurableSpace π.U (Bool × ℤ)
    ∀ᵐ x ∂(worldLaw P π.U (Bool × ℤ)), cutExcess π ap b x ≠ ⊤ := by
  classical
  let := worldMeasurableSpace π.U (Bool × ℤ)
  let : Fintype Face := ⟨{.plusXi₁, .minusXi₁, .plusXi₂, .minusXi₂}, by
    intro face; cases face <;> simp⟩
  have hall := ae_all_iff.mpr fun face : Face =>
    ae_lt_top (CutExcessStationaryAux.measurable_cutControl π ap.S ap.rObs ap.K ap.H ap.aₙ b
      (candidateWall b face 1)) (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hmean _))
  filter_upwards [hall] with x hx
  apply ne_top_of_le_ne_top (iSup_ne_top fun face => (hx face).ne)
  apply iSup_mono
  intro face
  exact iInf₂_le 1 (by simp [candidateIndices])

/-- Finite excesses identify the walk maximum with a subfamily of the list maximum. -/
theorem walk_le_lists (π : RoadPair P g n) (ap : AccessParams) (x : World π.U (Bool × ℤ))
    (hx : ∀ z, cutExcess π ap z x ≠ ⊤) (T : ℝ) (hT : 0 ≤ T) (R : ℕ) :
    maxCutExcessTail π ap x T R ≤
      ⨆ (l : List (ℤ × ℤ))
        (_ : (List.zipWith (fun a b : ℤ × ℤ => |a.1 - b.1| + |a.2 - b.2|)
          l ((0, 0) :: l)).sum ≤ (R : ℤ)),
        ∑ z ∈ l.toFinset, (if T < ((cutExcess π ap z x).toNNReal : ℝ)
          then ((cutExcess π ap z x).toNNReal : ℝ≥0∞) else 0) := by
  classical
  apply iSup_le
  intro y
  apply iSup_le
  intro β
  apply iSup_le
  intro hβ
  have hbudget : SparsePathAux.travel (0, 0) β.support ≤ (R : ℤ) := by
    rw [SparsePathAux.travel_support]
    change (0 : ℤ) + (β.length : ℤ) ≤ (R : ℤ)
    rw [zero_add]
    exact_mod_cast hβ
  refine le_trans ?_ (le_iSup₂ (f := fun (l : List (ℤ × ℤ))
    (_ : SparsePathAux.travel (0, 0) l ≤ (R : ℤ)) =>
      ∑ z ∈ l.toFinset, (if T < ((cutExcess π ap z x).toNNReal : ℝ)
        then ((cutExcess π ap z x).toNNReal : ℝ≥0∞) else 0)) β.support hbudget)
  apply Finset.sum_le_sum
  intro z _
  have he := ENNReal.coe_toNNReal (hx z)
  have hi : ENNReal.ofReal T < cutExcess π ap z x ↔
      T < ((cutExcess π ap z x).toNNReal : ℝ) := by
    rw [← he]
    exact ENNReal.ofReal_lt_coe_iff hT
  simp only [hi, he, le_refl]

end AhlbergHoffman.Strict.Improvement.CutExcessTailSumAux
