/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.WindowAuxPrimeMeanAux

/-! # Finite summation of the window mean bounds -/

@[expose] public section

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology

attribute [local instance] AhlbergHoffman.Strict.PrivateField.sampleMeasurable
attribute [local instance] AhlbergHoffman.Strict.Improvement.worldMeasurableSpace

namespace AhlbergHoffman.Strict.Improvement.WindowAuxPrimeMeanAux

variable {P : Measure Config} [IsProbabilityMeasure P] {μ : PlaneNorm} {f : FlatFace μ}
  {g : RoadGeometry f} {n : ℕ+} {Λ : Type}

/-- A bounded real interval meets at most its length plus two integer periods. -/
theorem card_periods {lo hi L : ℝ} (hlo : lo ≤ hi) (hL : hi - lo ≤ L) :
    ((Finset.Icc ⌊lo⌋ ⌊hi⌋).card : ℝ) ≤ |L| + 2 := by
  have hfloor := Int.floor_mono hlo
  have hpos : 0 ≤ ⌊hi⌋ + 1 - ⌊lo⌋ := by omega
  rw [Int.card_Icc, ← Int.cast_natCast, Int.toNat_of_nonneg hpos]
  push_cast
  have h1 := Int.floor_le hi
  have h2 := Int.lt_floor_add_one lo
  have h3 := le_abs_self L
  linarith only [h1, h2, hL, h3]

/-- Sum a measurable term with a uniform mean bound over a bounded family of integer windows. -/
theorem sum_bound (π : RoadPair P g n) (S : Finset (RoadCopy Λ)) (lo hi : RoadCopy Λ → ℝ)
    (m : ℕ) (L E T : ℝ) (hE : 0 ≤ E) (hT : 0 ≤ T) (hS : S.card ≤ m)
    (hlo : ∀ c ∈ S, lo c ≤ hi c ∧ hi c - lo c ≤ L)
    (H : RoadCopy Λ → ℤ → World π.U Λ → ℝ≥0∞)
    (hHm : ∀ c i, Measurable (H c i))
    (hH : ∀ c i, ∫⁻ x, H c i x ∂(worldLaw P π.U Λ) ≤ ENNReal.ofReal (E * T)) :
    ∫⁻ x, ∑ c ∈ S, ∑ i ∈ Finset.Icc ⌊lo c⌋ ⌊hi c⌋, H c i x ∂(worldLaw P π.U Λ) ≤
      ENNReal.ofReal (((m : ℝ) * (|L| + 2) * E) * T) := by
  classical
  rw [lintegral_finsetSum _ (fun c _ => Finset.measurable_sum _ fun i _ => hHm c i)]
  calc ∑ c ∈ S, ∫⁻ x, ∑ i ∈ Finset.Icc ⌊lo c⌋ ⌊hi c⌋, H c i x ∂(worldLaw P π.U Λ)
      ≤ ∑ c ∈ S, ENNReal.ofReal ((|L| + 2) * (E * T)) := by
        apply Finset.sum_le_sum
        intro c hc
        rw [lintegral_finsetSum _ (fun i _ => hHm c i)]
        calc ∑ i ∈ Finset.Icc ⌊lo c⌋ ⌊hi c⌋, ∫⁻ x, H c i x ∂(worldLaw P π.U Λ)
            ≤ ∑ _i ∈ Finset.Icc ⌊lo c⌋ ⌊hi c⌋, ENNReal.ofReal (E * T) :=
              Finset.sum_le_sum fun i _ => hH c i
          _ = ENNReal.ofReal (((Finset.Icc ⌊lo c⌋ ⌊hi c⌋).card : ℝ) * (E * T)) := by
            rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => mul_nonneg hE hT)]
            simp only [Finset.sum_const, nsmul_eq_mul]
          _ ≤ _ := ENNReal.ofReal_le_ofReal
            (mul_le_mul_of_nonneg_right (card_periods (hlo c hc).1 (hlo c hc).2) (mul_nonneg hE hT))
    _ = ENNReal.ofReal ((S.card : ℝ) * ((|L| + 2) * (E * T))) := by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity)]
      simp only [Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := by
      apply ENNReal.ofReal_le_ofReal
      calc (S.card : ℝ) * ((|L| + 2) * (E * T)) ≤ (m : ℝ) * ((|L| + 2) * (E * T)) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hS) (by positivity)
        _ = _ := by ring

section Inputs
variable (F : Measure ℝ≥0) [IsProbabilityMeasure F]
  (hPF : IsIIDWeights P F) (p : ℝ) (hp : 1 < p)
  (hMoment : ∫⁻ t, (t : ℝ≥0∞) ^ p ∂F < ∞)
  (hAtom : F {weightEssInf F} < (1 / 2 : ℝ≥0∞)) (hμ : IsShapeNorm P μ)

include hPF hp hMoment hAtom hμ

omit hp hMoment hAtom hμ in
/-- Integrate a single summand, including the physical lower deficit. -/
theorem term_bound (π : RoadPair P g n) (a : Plane) (B A R D T : ℝ)
    (hA : 0 ≤ A) (hR : 0 ≤ R) (hD : 0 ≤ D) (hT : 0 ≤ T)
    (ha : ∀ b, |anchorOffset π b| ≤ A * T)
    (hr : ∀ (c : RoadCopy Λ) (i : ℤ) (j : ℕ), j ≤ 100 →
      ∫⁻ x, ENNReal.ofReal |copyForward π c x i j| ∂(worldLaw P π.U Λ) ≤ ENNReal.ofReal (R * T))
    (hk : ∫⁻ x : World π.U Λ, deficit μ n a B x.1 ∂(worldLaw P π.U Λ) ≤ ENNReal.ofReal (D * T))
    (c : RoadCopy Λ) (i : ℤ) :
    ∫⁻ x, (2 * ENNReal.ofReal |markedGauge π c x i| +
      ENNReal.ofReal |markedGauge π c x (i + 1)| +
      2 * ENNReal.ofReal |copyForward π c x i 1| + 2 * deficit μ n a B x.1)
      ∂(worldLaw P π.U Λ) ≤ ENNReal.ofReal ((3 * (A + 2 * R) + 2 * R + 2 * D) * T) := by
  have hg (k : ℤ) := gauge_bound F hPF π c k A R T hA hR hT (ha c.isB)
    (hr c k 100 le_rfl)
  have hm (k : ℤ) := (measurable_abs_real (measurable_gauge F hPF π c k)).ennreal_ofReal
  have hq := (measurable_abs_real (measurable_forward π c i 1)).ennreal_ofReal
  have hkm : Measurable (fun x : World π.U Λ => deficit μ n a B x.1) :=
    (measurable_deficit a B).comp measurable_fst
  have hkm2 : Measurable (fun x : World π.U Λ => 2 * deficit μ n a B x.1) :=
    measurable_const.mul hkm
  have hq2 : Measurable (fun x : World π.U Λ => 2 * ENNReal.ofReal |copyForward π c x i 1|) :=
    measurable_const.mul hq
  rw [lintegral_add_right _ hkm2, lintegral_add_right _ hq2, lintegral_add_right _ (hm (i + 1))]
  simp_rw [lintegral_const_mul' _ _ (by norm_num : (2 : ℝ≥0∞) ≠ ∞)]
  calc 2 * (∫⁻ x, ENNReal.ofReal |markedGauge π c x i| ∂(worldLaw P π.U Λ)) +
      (∫⁻ x, ENNReal.ofReal |markedGauge π c x (i + 1)| ∂(worldLaw P π.U Λ)) +
      2 * (∫⁻ x, ENNReal.ofReal |copyForward π c x i 1| ∂(worldLaw P π.U Λ)) +
      2 * (∫⁻ x : World π.U Λ, deficit μ n a B x.1 ∂(worldLaw P π.U Λ))
      ≤ 2 * ENNReal.ofReal ((A + 2 * R) * T) + ENNReal.ofReal ((A + 2 * R) * T) +
        2 * ENNReal.ofReal (R * T) + 2 * ENNReal.ofReal (D * T) := by
          exact add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (hg i) (by norm_num))
            (hg (i + 1)))
            (mul_le_mul_of_nonneg_left (hr c i 1 (by norm_num)) (by norm_num)))
              (mul_le_mul_of_nonneg_left hk (by norm_num))
    _ = _ := by
      rw [← ENNReal.ofReal_ofNat 2]
      rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
        ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
        ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
      rw [← ENNReal.ofReal_add (by positivity) (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      ring

end Inputs
end AhlbergHoffman.Strict.Improvement.WindowAuxPrimeMeanAux
