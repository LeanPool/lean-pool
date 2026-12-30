/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.ScPair.Defs
public import LeanPool.FPPFluctuations.Lattice.ScTail.Defs
public import LeanPool.FPPFluctuations.Lattice.ScWidth.Defs
import LeanPool.FPPFluctuations.Lattice.ScPair.Symmetry
import LeanPool.FPPFluctuations.Lattice.ScPair.Threshold
import LeanPool.FPPFluctuations.Lattice.ScScale.Envelope
import LeanPool.FPPFluctuations.Lattice.ScScale.Testing
import LeanPool.FPPFluctuations.Lattice.ScWidth.Spec
import LeanPool.FPPFluctuations.Lattice.Symm
import LeanPool.FPPFluctuations.Lattice.ThmD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The rounded lattice pair estimate

Apply the record tail in the trial frame, keeping the physical rounding
error separate before using the width bound.
-/

public section

namespace FPPLattice

open CurvatureVariance MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

private theorem scCell_measure_tail_mono {P : Measure (Config 1)} {a b : Vertex 1}
    {K K' M : ℝ} (hK : K ≤ K') :
    P {ω | K' < |(passageTime ω a b : ℝ) - M|} ≤
      P {ω | K < |(passageTime ω a b : ℝ) - M|} :=
  measure_mono fun _ hω => hK.trans_lt hω

private theorem scCell_origin_tail {F : Measure ℝ≥0} [IsProbabilityMeasure F]
    {P : Measure (Config 1)} [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ)
    (hS : StrictConvex ℝ {x : Pt 1 | μ.val x ≤ 1}) {ρ : ℝ} (hρ : 0 < ρ) (hρ' : ρ ≤ 1 / 2) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ (n : ℕ) (A : ℝ), 1 ≤ n → 1 ≤ A → ScRecordTail P μ ρ n A →
      ∀ (s : ℕ) (k : ℤ), 1 ≤ s → |(k : ℝ)| ≤ 3 * s → ∀ v : ℝ, 1 ≤ v →
        P {ω | D * envelopeB μ ρ ((A * v) * max 1 (((s : ℝ) / n) ^ ((1 - ρ) / 4)))
                  s ((k : ℝ) / s) <
          |(passageTime ω 0 (vtx s k) : ℝ) - s * slopeCost μ ((k : ℝ) / s)|} ≤
          ENNReal.ofReal (Real.exp (-v)) := by
  have hswap := timeConstant_swap F P hP μ hμ
  have hrefl := timeConstant_refl F P hP μ hμ
  obtain ⟨D, hD, hsteep⟩ := scPair_envelope_steep μ hswap hrefl hS hρ hρ'
  refine ⟨D, hD, ?_⟩
  intro n A hn hA hreg s k hs hk v hv
  have hn₀ : 0 < (n : ℝ) := Nat.cast_pos.mpr (zero_lt_one.trans_le hn)
  have hs₁ : 1 ≤ (s : ℝ) := by exact_mod_cast hs
  have hs₀ := zero_lt_one.trans_le hs₁
  have hAv := mul_pos (zero_lt_one.trans_le hA) (zero_lt_one.trans_le hv)
  let t' := (k : ℝ) / s
  let m := max 1 (((s : ℝ) / n) ^ ((1 - ρ) / 4))
  by_cases hk₂ : |(k : ℝ)| ≤ 2 * s
  · have htrial := hreg s hs k hk₂ v hv
    have hpos : 0 < (A * v) * m := mul_pos hAv (zero_lt_one.trans_le (le_max_left _ _))
    have hnonneg : 0 ≤ envelopeB μ ρ ((A * v) * m) s t' :=
      (scaleRA_spec μ hpos hs₀ t').1.le.trans (scaleRA_le_envelopeB μ hρ hpos hs₁ t')
    have hcompare : envelopeB μ ρ ((A * m) * v) s t' ≤
        D * envelopeB μ ρ ((A * v) * m) s t' := by
      rw [mul_right_comm A m v]
      exact le_mul_of_one_le_left hnonneg hD
    exact (scCell_measure_tail_mono hcompare).trans htrial
  · let L := k.natAbs
    have hLcast : (L : ℝ) = |(k : ℝ)| := by
      rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
    have hlong : 2 * (s : ℝ) < L := by rw [hLcast]; exact lt_of_not_ge hk₂
    have hL₁ : 1 ≤ (L : ℝ) := by linarith only [hs₁, hlong]
    have hL : 1 ≤ L := by exact_mod_cast hL₁
    have habs : |t'| = (L : ℝ) / s := by
      dsimp [t']
      rw [abs_div, abs_of_pos hs₀, hLcast]
    have ht'₁ : 1 ≤ |t'| := by
      rw [habs, le_div_iff₀ hs₀, one_mul]
      linarith only [hlong, hs₀]
    have ht'₃ : |t'| ≤ 3 := by
      rwa [habs, div_le_iff₀ hs₀, hLcast]
    have hlength : (s : ℝ) * |t'| = L := by
      rw [habs, mul_comm, div_mul_cancel₀ _ hs₀.ne']
    have hrecip : 1 / |t'| = (s : ℝ) / L := by
      rw [habs, one_div_div]
    have htrialSlope : |((s : ℤ) : ℝ)| ≤ 2 * L := by
      rw [Int.cast_natCast, abs_of_pos hs₀]
      linarith only [hlong, hs₀]
    have htrial := hreg L hL (s : ℤ) htrialSlope v hv
    simp only [Int.cast_natCast] at htrial
    let mL := max 1 (((L : ℝ) / n) ^ ((1 - ρ) / 4))
    have hcompare : envelopeB μ ρ ((A * mL) * v) L ((s : ℝ) / L) ≤
        D * envelopeB μ ρ ((A * v) * m) s t' := by
      rw [mul_right_comm A mL v]
      simpa only [hlength, hrecip] using hsteep n s (A * v) t' hn₀ hs₁ hAv ht'₁ ht'₃
    let K := D * envelopeB μ ρ ((A * v) * m) s t'
    change P {ω | K < |(passageTime ω 0 (vtx s k) : ℝ) - s * slopeCost μ t'|} ≤ _
    rw [scPair_center_swap μ hswap hrefl s k hs hL,
      ← scPair_measure_tail_eq (scPair_identDistrib_swap hP s k)]
    exact (scCell_measure_tail_mono hcompare).trans htrial

/-- Allow a bounded physical rounding error in the transverse coordinate of the pair estimate. -/
theorem sc_rounded_pair_of_atom_lt_half
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hatom : F {minWeight F} < 1 / 2) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ) (ρ : ℝ) (hρ : 0 < ρ)
    (hρ' : ρ < 1 / 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (A x t : ℝ), 1 ≤ n → 1 ≤ A → 1 ≤ x → |t| ≤ 2 →
      ScRecordTail P μ ρ n A →
      let Q := envelopeB μ ρ (A * x) n t
      let w := scWidth μ n t Q
      ∀ (o : Vertex 1) (s : ℕ) (k : ℤ) (y : ℝ), 1 ≤ s → |(k : ℝ)| ≤ 3 * s →
        |(k : ℝ) - t * s - w * y| ≤ 10 → ∀ v : ℝ, 1 ≤ v →
        P {ω | C * max (v / x) ((v / x) ^ 2) *
            (scPairWeight ρ ((s : ℝ) / n) y * Q + A * x * max 1 (((s : ℝ) / n) ^ ((1 - ρ) / 4))) <
          |(passageTime ω o (o + vtx s k) : ℝ) - s * slopeCost μ ((k : ℝ) / s)|} ≤
            ENNReal.ofReal (Real.exp (-v)) := by
  have hS := strictConvex_timeConstant_of_atom_lt_half F hexp hatom P hP μ hμ
  obtain ⟨D, hD, htail⟩ := scCell_origin_tail hP μ hμ hS hρ hρ'.le
  obtain ⟨E, hE, hframe⟩ := scPair_envelope_frame μ hρ hρ'.le
  obtain ⟨J, hJ, hshift⟩ := envelopeB_shift μ hρ hρ'.le
  have hD₀ := zero_lt_one.trans_le hD
  refine ⟨D * J * max E 4, by positivity, ?_⟩
  intro n A x t hn hA hx ht hreg Q w o s k y hs hk hround v hv
  let m := max 1 (((s : ℝ) / n) ^ ((1 - ρ) / 4))
  let t' := (k : ℝ) / s
  let k₀ := t * s + w * y
  let z := A * x
  let W := scPairWeight ρ ((s : ℝ) / n) y
  let b := v / x
  let B := max b (b ^ 2)
  have hn₁ : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hs₁ : 1 ≤ (s : ℝ) := by exact_mod_cast hs
  have hs₀ := zero_lt_one.trans_le hs₁
  have hx₀ := zero_lt_one.trans_le hx
  have hb : 0 < b := div_pos (zero_lt_one.trans_le hv) hx₀
  have hB : 0 ≤ B := (sq_nonneg b).trans (le_max_right _ _)
  have hz : 1 ≤ z := one_le_mul_of_one_le_of_one_le hA hx
  have hz₀ := zero_lt_one.trans_le hz
  have hzm : 0 < z * m := mul_pos hz₀ (zero_lt_one.trans_le (le_max_left _ _))
  have hQ : 0 < Q := (scaleRA_spec μ hz₀ (zero_lt_one.trans_le hn₁) t).1.trans_le
    (scaleRA_le_envelopeB μ hρ hz₀ hn₁ t)
  have hw : 0 < w := (scWidth_spec μ (zero_lt_one.trans_le hn₁) hQ t).1
  have hW : 0 ≤ W := by
    unfold W scPairWeight scTimeFactor
    split <;> positivity
  have hscale : b * (z * m) = (A * v) * m := by
    have hbx : b * x = v := div_mul_cancel₀ _ hx₀.ne'
    calc
      b * (z * m) = A * (b * x) * m := by dsimp [z]; ring
      _ = _ := by rw [hbx]
  have hamp := scPair_envelope_amplitude μ hρ hzm hs₁ hb t'
  rw [hscale] at hamp
  have hframe' : envelopeB μ ρ (z * m) s (k₀ / s) ≤ E * W * Q := by
    have hy : (k₀ - t * s) / w = y := by
      dsimp [k₀]
      rw [add_sub_cancel_left, mul_div_cancel_left₀ _ hw.ne']
    have h := hframe n s z t k₀ hn hs₁ hz ht
    change envelopeB μ ρ (z * m) s (k₀ / s) ≤ E * scPairWeight ρ ((s : ℝ) / n) ((k₀ - t * s) / w) *
      Q at h
    simpa only [hy] using h
  have hdist : (s : ℝ) * |t' - k₀ / s| = |(k : ℝ) - t * s - w * y| := by
    dsimp [t', k₀]
    rw [← sub_div, abs_div, abs_of_pos hs₀, mul_comm, div_mul_cancel₀ _ hs₀.ne']
    congr 1
    ring
  have hroot : Real.sqrt ((s : ℝ) * |t' - k₀ / s|) ≤ 4 := by
    rw [hdist, ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4)]
    exact Real.sqrt_le_sqrt (hround.trans (by norm_num))
  have htrial : envelopeB μ ρ (z * m) s t' ≤ J * (max E 4 * (W * Q + z * m)) := calc
    _ ≤ J * (envelopeB μ ρ (z * m) s (k₀ / s) +
        (z * m) * Real.sqrt ((s : ℝ) * |t' - k₀ / s|)) := hshift _ _ _ _ hzm hs₁
    _ ≤ J * (E * W * Q + (z * m) * 4) :=
      mul_le_mul_of_nonneg_left (add_le_add hframe' (mul_le_mul_of_nonneg_left hroot hzm.le)) hJ.le
    _ ≤ _ := by
      rw [mul_add (max E 4), mul_assoc E W Q, mul_comm (z * m) 4]
      exact mul_le_mul_of_nonneg_left
        (add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) (mul_nonneg hW hQ.le))
          (mul_le_mul_of_nonneg_right (le_max_right _ _) hzm.le)) hJ.le
  have hcompare : D * envelopeB μ ρ ((A * v) * m) s t' ≤
      (D * J * max E 4) * B * (W * Q + z * m) := calc
    _ ≤ D * (B * envelopeB μ ρ (z * m) s t') := mul_le_mul_of_nonneg_left hamp hD₀.le
    _ ≤ D * (B * (J * (max E 4 * (W * Q + z * m)))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left htrial hB) hD₀.le
    _ = _ := by ring
  change P {ω | (D * J * max E 4) * B * (W * Q + z * m) <
    |(passageTime ω o (o + vtx s k) : ℝ) - s * slopeCost μ t'|} ≤ _
  rw [scPair_measure_tail_eq (scPair_identDistrib_translate hP o (vtx s k))]
  exact (scCell_measure_tail_mono hcompare).trans (htail n A hn hA hreg s k hs hk v hv)

end FPPLattice
