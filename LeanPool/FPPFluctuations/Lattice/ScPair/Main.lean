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
# The lattice pair estimate

Equation `pair` of `scales.tex` bounds one centered passage time in a regular
record frame. The bound also applies to a displacement based at any vertex.
-/

public section

namespace FPPLattice

open CurvatureVariance MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

private theorem scPair_measure_tail_mono {P : Measure (Config 1)} {a b : Vertex 1}
    {K K' M : ℝ} (hK : K ≤ K') :
    P {ω | K' < |(passageTime ω a b : ℝ) - M|} ≤
      P {ω | K < |(passageTime ω a b : ℝ) - M|} :=
  measure_mono fun _ hω => hK.trans_lt hω

private theorem scPair_origin_tail {F : Measure ℝ≥0} [IsProbabilityMeasure F]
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
    exact (scPair_measure_tail_mono hcompare).trans htrial
  · let L := k.natAbs
    have hLcast : (L : ℝ) = |(k : ℝ)| := scPair_cast_natAbs k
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
    exact (scPair_measure_tail_mono hcompare).trans htrial

/-- Equation `pair` with the displacement expressed in the coordinates of equation `coords`. -/
theorem scPair_measure_tail_coords (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hatom : F {minWeight F} < 1 / 2) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ) (ρ : ℝ) (hρ : 0 < ρ)
    (hρ' : ρ < 1 / 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (A x t : ℝ), 1 ≤ n → 1 ≤ A → 1 ≤ x → |t| ≤ 2 →
      ScRecordTail P μ ρ n A →
      ∀ (o : Vertex 1) (s : ℕ) (k : ℤ), 1 ≤ s → |(k : ℝ)| ≤ 3 * s → ∀ v : ℝ, 1 ≤ v →
        P {ω | C * max (v / x) ((v / x) ^ 2) *
              scPairWeight ρ ((s : ℝ) / n) (((k : ℝ) - t * s) /
                scWidth μ n t (envelopeB μ ρ (A * x) n t)) *
              envelopeB μ ρ (A * x) n t <
            |(passageTime ω o (o + vtx s k) : ℝ) - s * slopeCost μ ((k : ℝ) / s)|} ≤
          ENNReal.ofReal (Real.exp (-v)) := by
  have hS := strictConvex_timeConstant_of_atom_lt_half F hexp hatom P hP μ hμ
  obtain ⟨D, hD, htail⟩ := scPair_origin_tail hP μ hμ hS hρ hρ'.le
  obtain ⟨E, hE, hframe⟩ := scPair_envelope_frame μ hρ hρ'.le
  have hD₀ := zero_lt_one.trans_le hD
  refine ⟨D * E, mul_pos hD₀ hE, ?_⟩
  intro n A x t hn hA hx ht hreg o s k hs hk v hv
  let m := max 1 (((s : ℝ) / n) ^ ((1 - ρ) / 4))
  let t' := (k : ℝ) / s
  let z := A * x
  let Q := envelopeB μ ρ z n t
  let w := scWidth μ n t Q
  let W := scPairWeight ρ ((s : ℝ) / n) (((k : ℝ) - t * s) / w)
  let b := v / x
  let B := max b (b ^ 2)
  have hs₁ : 1 ≤ (s : ℝ) := by exact_mod_cast hs
  have hx₀ := zero_lt_one.trans_le hx
  have hb : 0 < b := div_pos (zero_lt_one.trans_le hv) hx₀
  have hB : 0 ≤ B := (sq_nonneg b).trans (le_max_right _ _)
  have hz : 1 ≤ z := one_le_mul_of_one_le_of_one_le hA hx
  have hzm : 0 < z * m :=
    mul_pos (zero_lt_one.trans_le hz) (zero_lt_one.trans_le (le_max_left _ _))
  have hscale : b * (z * m) = (A * v) * m := by
    have hbx : b * x = v := div_mul_cancel₀ _ hx₀.ne'
    calc
      b * (z * m) = A * (b * x) * m := by dsimp [z]; ring
      _ = _ := by rw [hbx]
  have hamp := scPair_envelope_amplitude μ hρ hzm hs₁ hb t'
  rw [hscale] at hamp
  have hcompare : D * envelopeB μ ρ ((A * v) * m) s t' ≤ (D * E) * B * W * Q := calc
    D * envelopeB μ ρ ((A * v) * m) s t' ≤ D * (B * envelopeB μ ρ (z * m) s t') :=
      mul_le_mul_of_nonneg_left hamp hD₀.le
    _ ≤ D * (B * (E * W * Q)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (hframe n s z t k hn hs₁ hz ht) hB) hD₀.le
    _ = _ := by ring
  change P {ω | (D * E) * B * W * Q <
    |(passageTime ω o (o + vtx s k) : ℝ) - s * slopeCost μ t'|} ≤ _
  rw [scPair_measure_tail_eq (scPair_identDistrib_translate hP o (vtx s k))]
  exact (scPair_measure_tail_mono hcompare).trans (htail n A hn hA hreg s k hs hk v hv)

/-- Equation `pair` in physical units, for every frame with a regular record tail. -/
theorem sc_pair_of_atom_lt_half (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hatom : F {minWeight F} < 1 / 2) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ) (ρ : ℝ) (hρ : 0 < ρ)
    (hρ' : ρ < 1 / 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (A x t : ℝ), 1 ≤ n → 1 ≤ A → 1 ≤ x → |t| ≤ 2 →
      ScRecordTail P μ ρ n A →
      ∀ (o : Vertex 1) (s : ℕ) (k : ℤ), 1 ≤ s → |(k : ℝ)| ≤ 3 * s → ∀ v : ℝ, 1 ≤ v →
        P {ω | C * max (v / x) ((v / x) ^ 2) *
              (scTimeFactor ρ ((s : ℝ) / n) + max 1 (((s : ℝ) / n) ^ ((1 - ρ) / 4)) *
                Real.sqrt (|(k : ℝ) - t * s| / scWidth μ n t (envelopeB μ ρ (A * x) n t))) *
              envelopeB μ ρ (A * x) n t <
            |(passageTime ω o (o + vtx s k) : ℝ) - s * slopeCost μ ((k : ℝ) / s)|} ≤
          ENNReal.ofReal (Real.exp (-v)) := by
  obtain ⟨C, hC, hpair⟩ := scPair_measure_tail_coords F hexp hatom P hP μ hμ ρ hρ hρ'
  refine ⟨C, hC, ?_⟩
  intro n A x t hn hA hx ht hreg o s k hs hk v hv
  have hn₀ : 0 < (n : ℝ) := Nat.cast_pos.mpr (zero_lt_one.trans_le hn)
  have hn₁ : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hz := mul_pos (zero_lt_one.trans_le hA) (zero_lt_one.trans_le hx)
  have hQ := (scaleRA_spec μ hz hn₀ t).1.trans_le (scaleRA_le_envelopeB μ hρ hz hn₁ t)
  have hw := (scWidth_spec μ hn₀ hQ t).1
  simpa only [scPairWeight, abs_div, abs_of_pos hw] using
    hpair n A x t hn hA hx ht hreg o s k hs hk v hv

end FPPLattice
