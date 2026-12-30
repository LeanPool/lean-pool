/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Found.Useful.Defs
public import LeanPool.FPPFluctuations.Curvature.Upper.Record.Defs
public import LeanPool.FPPFluctuations.Lattice.ScPair.Defs
public import LeanPool.FPPFluctuations.Lattice.ScWidth.Defs
import LeanPool.FPPFluctuations.Curvature.Found.Useful.Symm
import LeanPool.FPPFluctuations.Curvature.Upper.Scales.Bounds
import LeanPool.FPPFluctuations.Curvature.Upper.Scales.Reciprocal
import LeanPool.FPPFluctuations.Lattice.Curv
import LeanPool.FPPFluctuations.Lattice.ScPair.Symmetry
import LeanPool.FPPFluctuations.Lattice.ScScale.Envelope
import LeanPool.FPPFluctuations.Lattice.ScScale.Testing
import LeanPool.FPPFluctuations.Lattice.ScSwap
import LeanPool.FPPFluctuations.Lattice.ScWidth.Spec
import LeanPool.FPPFluctuations.Lattice.Symm
import LeanPool.FPPFluctuations.CurvatureVariance.Infra.FPP.Symmetry
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Model
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Pair estimates in a regular record frame and in all directions (pl:907–918). -/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace FPPCurvature

open CurvatureVariance CurvatureVariance.Infra.FPP FPPLattice

private theorem upperPair_envelope_pos (μ : PtNorm 1) {ρ a s : ℝ} (hρ : 0 < ρ)
    (ha : 0 < a) (hs : 1 ≤ s) (t : ℝ) : 0 < envelopeB μ ρ a s t :=
  (scaleRA_spec μ ha (zero_lt_one.trans_le hs) t).1.trans_le
    (scaleRA_le_envelopeB μ hρ ha hs t)

private theorem upperPair_tail_mono {P : Measure (Config 1)} {a b : Vertex 1}
    {L L' m : ℝ} (hL : L ≤ L') :
    P {ω | L' < |(passageTime ω a b : ℝ) - m|} ≤
      P {ω | L < |(passageTime ω a b : ℝ) - m|} :=
  measure_mono fun _ hω => hL.trans_lt hω

private theorem upperPair_longitudinal (μ : PtNorm 1) {ρ z n s : ℝ} (hρ : 0 < ρ)
    (hρ' : ρ ≤ 1 / 2) (hz : 0 < z) (hn : 1 ≤ n) (hs : 1 ≤ s) (t : ℝ) :
    (max 1 ((s / n) ^ ((1 - ρ) / 4))) ^ 2 * envelopeB μ ρ z s t ≤
      scTimeFactor ρ (s / n) * envelopeB μ ρ z n t := by
  have hn₀ := zero_lt_one.trans_le hn
  have hs₀ := zero_lt_one.trans_le hs
  let r := s / n
  let α := (1 - ρ) / 4
  have hr₀ : 0 < r := div_pos hs₀ hn₀
  have hα : 0 ≤ α := by dsimp [α]; linarith only [hρ']
  change (max 1 (r ^ α)) ^ 2 * envelopeB μ ρ z s t ≤
    scTimeFactor ρ r * envelopeB μ ρ z n t
  by_cases hr : r ≤ 1
  · have hm : r ^ α ≤ 1 := by
      simpa only [Real.one_rpow] using Real.rpow_le_rpow hr₀.le hr hα
    rw [max_eq_left hm, one_pow, one_mul, scTimeFactor, ite_eq_left hr]
    have hns : s ≤ n := by simpa only [one_mul] using (div_le_iff₀ hn₀).1 hr
    have hn_s : 1 ≤ n / s := (le_div_iff₀ hs₀).2 (by simpa only [one_mul] using hns)
    have h := (envelopeB_time μ hρ hρ' hz hs hn_s t).1
    rw [div_mul_cancel₀ _ hs₀.ne'] at h
    have hpow : r ^ ρ * (n / s) ^ ρ = 1 := by
      rw [← Real.mul_rpow hr₀.le (div_nonneg hn₀.le hs₀.le)]
      have hcancel : r * (n / s) = 1 := by dsimp [r]; field_simp
      rw [hcancel, Real.one_rpow]
    have h' := mul_le_mul_of_nonneg_left h (Real.rpow_nonneg hr₀.le ρ)
    rwa [← mul_assoc, hpow, one_mul] at h'
  · have hr₁ : 1 ≤ r := le_of_lt (lt_of_not_ge hr)
    have hm : 1 ≤ r ^ α := by
      simpa only [Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_le hr₁ hα
    rw [max_eq_right hm, scTimeFactor, ite_eq_right hr]
    have h := (envelopeB_time μ hρ hρ' hz hn hr₁ t).2
    have hrs : r * n = s := div_mul_cancel₀ _ hn₀.ne'
    rw [hrs] at h
    have hexponent : (r ^ α) ^ 2 * Real.sqrt r = r ^ (1 - ρ / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast _ 2, ← Real.rpow_mul hr₀.le,
        ← Real.rpow_add hr₀]
      congr 1
      dsimp [α]
      norm_num
      ring
    calc
      (r ^ α) ^ 2 * envelopeB μ ρ z s t ≤ (r ^ α) ^ 2 * (Real.sqrt r * envelopeB μ ρ z n t) :=
        mul_le_mul_of_nonneg_left h (sq_nonneg _)
      _ = _ := by rw [← mul_assoc, hexponent]

private theorem upperPair_width_sqrt {z Q w d : ℝ} (hz : 0 ≤ z) (hQ : 0 ≤ Q)
    (hw : 0 < w) (hd : 0 ≤ d) (hwidth : z ^ 2 * w ≤ Q ^ 2) :
    z * Real.sqrt d ≤ Q * Real.sqrt (d / w) := by
  have hroot := Real.sqrt_le_sqrt hwidth
  rw [Real.sqrt_mul (sq_nonneg z), Real.sqrt_sq hz, Real.sqrt_sq hQ] at hroot
  have hsqrtw : 0 < Real.sqrt w := Real.sqrt_pos.2 hw
  rw [Real.sqrt_div hd, ← mul_div_assoc, le_div_iff₀ hsqrtw]
  calc
    z * Real.sqrt d * Real.sqrt w = (z * Real.sqrt w) * Real.sqrt d := by ring
    _ ≤ Q * Real.sqrt d := mul_le_mul_of_nonneg_right hroot (Real.sqrt_nonneg _)

/-- The trial envelope at the frame amplitude is bounded by the pair threshold in frame units. -/
private theorem upperPair_envelope_frame (μ : PtNorm 1) {ρ : ℝ} (hρ : 0 < ρ) (hρ' : ρ ≤ 1 / 2) :
    ∃ E : ℝ, 0 < E ∧ ∀ (n : ℕ) (s z t k : ℝ), 1 ≤ n → 1 ≤ s → 1 ≤ z →
      z ^ 2 * scWidth μ n t (envelopeB μ ρ z n t) ≤ envelopeB μ ρ z n t ^ 2 →
      envelopeB μ ρ (z * max 1 ((s / n) ^ ((1 - ρ) / 4))) s (k / s) ≤
        E * scPairWeight ρ (s / n) ((k - t * s) / scWidth μ n t (envelopeB μ ρ z n t)) *
          envelopeB μ ρ z n t := by
  obtain ⟨E, hE, hshift⟩ := envelopeB_shift μ hρ hρ'
  refine ⟨E, hE, ?_⟩
  intro n s z t k hn hs hz hwidth
  have hn₁ : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hs₀ := zero_lt_one.trans_le hs
  have hz₀ := zero_lt_one.trans_le hz
  let r := s / (n : ℝ)
  let m := max 1 (r ^ ((1 - ρ) / 4))
  let Q := envelopeB μ ρ z n t
  let w := scWidth μ n t Q
  have hm : 1 ≤ m := le_max_left _ _
  have hm₀ := zero_lt_one.trans_le hm
  have hQ : 0 < Q := upperPair_envelope_pos μ hρ hz₀ hn₁ t
  have hw₀ : 0 < w := (scWidth_spec μ (zero_lt_one.trans_le hn₁) hQ t).1
  have htime : m ^ 2 * envelopeB μ ρ z s t ≤ scTimeFactor ρ r * Q :=
    upperPair_longitudinal μ hρ hρ' hz₀ hn₁ hs t
  have hshiftDist : s * |k / s - t| = |k - t * s| := by
    rw [← abs_of_pos hs₀, ← abs_mul, abs_of_pos hs₀]
    congr 1
    field_simp
  have htransverse : z * Real.sqrt |k - t * s| ≤ Q * Real.sqrt (|k - t * s| / w) :=
    upperPair_width_sqrt hz₀.le hQ.le hw₀ (abs_nonneg _) hwidth
  have hbase : envelopeB μ ρ (z * m) s t ≤ scTimeFactor ρ r * Q := by
    rw [mul_comm z m]
    exact (envelopeB_amplitude μ hρ hz₀ hs hm t).2.trans htime
  change envelopeB μ ρ (z * m) s (k / s) ≤ E * scPairWeight ρ r ((k - t * s) / w) * Q
  calc
    envelopeB μ ρ (z * m) s (k / s) ≤
        E * (envelopeB μ ρ (z * m) s t + (z * m) * Real.sqrt (s * |k / s - t|)) :=
      hshift t (k / s) (z * m) s (mul_pos hz₀ hm₀) hs
    _ ≤ E * (scTimeFactor ρ r * Q + m * (Q * Real.sqrt (|k - t * s| / w))) := by
      rw [hshiftDist, show z * m * Real.sqrt |k - t * s| =
        m * (z * Real.sqrt |k - t * s|) by ring]
      exact mul_le_mul_of_nonneg_left
        (add_le_add hbase (mul_le_mul_of_nonneg_left htransverse hm₀.le)) hE.le
    _ = _ := by
      rw [scPairWeight, abs_div, abs_of_pos hw₀]
      ring

private theorem upperPair_record_factor_le {α L s n H : ℝ} (hα : 0 ≤ α) (hα' : α ≤ 1)
    (hH : 1 ≤ H) (hL : 0 ≤ L) (hLs : L ≤ H * s) (hs : 0 ≤ s) (hn : 0 < n) :
    max 1 ((L / n) ^ α) ≤ H * max 1 ((s / n) ^ α) := by
  apply max_le
  · exact hH.trans (le_mul_of_one_le_right (zero_le_one.trans hH) (le_max_left _ _))
  · calc
      (L / n) ^ α ≤ (H * (s / n)) ^ α :=
        Real.rpow_le_rpow (div_nonneg hL hn.le)
          (by rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right hLs hn.le) hα
      _ = H ^ α * (s / n) ^ α :=
        Real.mul_rpow (zero_le_one.trans hH) (div_nonneg hs hn.le)
      _ ≤ H * max 1 ((s / n) ^ α) :=
        mul_le_mul (by simpa only [Real.rpow_one] using
          Real.rpow_le_rpow_of_exponent_le hH hα') (le_max_right _ _)
          (Real.rpow_nonneg (div_nonneg hs hn.le) _) (zero_le_one.trans hH)

private theorem upperPair_envelope_steep (μ : PtNorm 1)
    (hswap : ∀ a b : ℝ, μ.val (pt2 a b) = μ.val (pt2 b a))
    (hrefl : ∀ a b : ℝ, μ.val (pt2 a b) = μ.val (pt2 a (-b)))
    {ρ H : ℝ} (hρ : 0 < ρ) (hρ' : ρ ≤ 1 / 2) (hH : 1 ≤ H) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ (n s Z u : ℝ), 0 < n → 1 ≤ s → 0 < Z → 1 ≤ |u| → |u| ≤ H →
      envelopeB μ ρ (Z * max 1 ((s * |u| / n) ^ ((1 - ρ) / 4))) (s * |u|) (1 / |u|) ≤
        B * envelopeB μ ρ (Z * max 1 ((s / n) ^ ((1 - ρ) / 4))) s u := by
  obtain ⟨C, hC, hrecip⟩ := envelopeB_reciprocal μ hswap hrefl hρ H
  have hH₀ := zero_lt_one.trans_le hH
  have hroot : 1 ≤ Real.sqrt H := by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hH
  refine ⟨H ^ 2 * Real.sqrt H * C,
    one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hH) hroot) hC, ?_⟩
  intro n s Z u hn hs hZ hu huH
  let L := s * |u|
  let α := (1 - ρ) / 4
  let A := Z * max 1 ((s / n) ^ α)
  let A' := Z * max 1 ((L / n) ^ α)
  have hs₀ := zero_le_one.trans hs
  have hL : 1 ≤ L := hs.trans (le_mul_of_one_le_right hs₀ hu)
  have hA : 0 < A := mul_pos hZ (zero_lt_one.trans_le (le_max_left _ _))
  have hA' : 0 < A' := mul_pos hZ (zero_lt_one.trans_le (le_max_left _ _))
  have hmono : A' ≤ H * A := by
    change Z * _ ≤ H * (Z * _)
    rw [mul_left_comm H Z]
    apply mul_le_mul_of_nonneg_left _ hZ.le
    apply upperPair_record_factor_le _ _ hH (zero_le_one.trans hL) _ hs₀ hn
    · dsimp [α]; linarith only [hρ']
    · dsimp [α]; linarith only [hρ]
    · rw [mul_comm H]; exact mul_le_mul_of_nonneg_left huH hs₀
  have htime := (envelopeB_time μ hρ hρ' hA hs hu (1 / |u|)).2
  rw [mul_comm |u| s] at htime
  have hrec : envelopeB μ ρ A s (1 / |u|) ≤ C * envelopeB μ ρ A s u := by
    have h := (hrecip u ((div_le_one hH₀).2 hH |>.trans hu) huH A s hA hs).2.2.2
    rcases abs_choice u with hsign | hsign
    · rwa [hsign]
    · rw [hsign, div_neg, scSwap_envelopeB_neg μ hrefl]
      exact h
  change envelopeB μ ρ A' L (1 / |u|) ≤ _
  calc
    envelopeB μ ρ A' L (1 / |u|) ≤ envelopeB μ ρ (H * A) L (1 / |u|) :=
      envelopeB_mono_amplitude μ hρ hA' hmono hL _
    _ ≤ H ^ 2 * envelopeB μ ρ A L (1 / |u|) := (envelopeB_amplitude μ hρ hA hL hH _).2
    _ ≤ H ^ 2 * (Real.sqrt |u| * envelopeB μ ρ A s (1 / |u|)) :=
      mul_le_mul_of_nonneg_left htime (sq_nonneg _)
    _ ≤ H ^ 2 * (Real.sqrt H * envelopeB μ ρ A s (1 / |u|)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt huH)
        (upperPair_envelope_pos μ hρ hA hs _).le) (sq_nonneg _)
    _ ≤ H ^ 2 * (Real.sqrt H * (C * envelopeB μ ρ A s u)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hrec (Real.sqrt_nonneg _)) (sq_nonneg _)
    _ = _ := by ring

/-- (u:pair), (u:factor) (pl:910–917), at lattice sites: displacement `(s, k)` from `o`, physical
slope `|k/s| ≤ K`. Constants after `K` and the profile constant `D`. -/
theorem measure_pair_error_gt_le (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hF : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F) (μ : PtNorm 1)
    (hμ : IsTimeConstant P μ) (ρ : ℝ) (hρ : 0 < ρ) (hρ' : ρ < 1 / 2) (K D : ℝ) (hD : 0 < D) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (Z x t : ℝ), 1 ≤ n → 1 ≤ Z → 1 ≤ x → |t| ≤ 1 →
      UpperTailProfile P μ ρ D x (fun s => Z * max 1 (((s : ℝ) / n) ^ ((1 - ρ) / 4))) →
      Z ^ 2 * scWidth μ n t (envelopeB μ ρ Z n t) ≤ envelopeB μ ρ Z n t ^ 2 →
      ∀ (o : Vertex 1) (s : ℕ) (k : ℤ), 1 ≤ s → |(k : ℝ)| ≤ K * s → ∀ v : ℝ, 1 ≤ v →
        P {ω | C * max (v / x) ((v / x) ^ 2) *
              scPairWeight ρ ((s : ℝ) / n)
                (((k : ℝ) - t * s) / scWidth μ n t (envelopeB μ ρ Z n t)) *
              envelopeB μ ρ Z n t <
            |(passageTime ω o (o + vtx s k) : ℝ) - s * slopeCost μ ((k : ℝ) / s)|} ≤
          ENNReal.ofReal (Real.exp (-v)) := by
  have hswap := timeConstant_swap F P hP μ hμ
  have hrefl := timeConstant_refl F P hP μ hμ
  obtain ⟨B, hB, hsteep⟩ :=
    upperPair_envelope_steep μ hswap hrefl hρ hρ'.le (le_max_left 1 K)
  obtain ⟨E, hE, hframe⟩ := upperPair_envelope_frame μ hρ hρ'.le
  have hB₀ := zero_lt_one.trans_le hB
  refine ⟨D * B * E, mul_pos (mul_pos hD hB₀) hE, ?_⟩
  intro n Z x t hn hZ _ _ hreg hwidth o s k hs hk v hv
  let A (l : ℕ) := Z * max 1 (((l : ℝ) / n) ^ ((1 - ρ) / 4))
  let u := (k : ℝ) / s
  let Q := envelopeB μ ρ Z n t
  let W := scPairWeight ρ ((s : ℝ) / n) (((k : ℝ) - t * s) / scWidth μ n t Q)
  let ψ := max (v / x) ((v / x) ^ 2)
  have hDψ : 0 ≤ D * ψ := mul_nonneg hD.le ((sq_nonneg _).trans (le_max_right _ _))
  have hs₁ : 1 ≤ (s : ℝ) := by exact_mod_cast hs
  have hs₀ := zero_lt_one.trans_le hs₁
  have hZ₀ := zero_lt_one.trans_le hZ
  have hA : 0 < A s := mul_pos hZ₀ (zero_lt_one.trans_le (le_max_left _ _))
  have hbound : D * ψ * (B * envelopeB μ ρ (A s) s u) ≤ D * B * E * ψ * W * Q := calc
    _ ≤ D * ψ * (B * (E * W * Q)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (hframe n s Z t k hn hs₁ hZ hwidth) hB₀.le) hDψ
    _ = _ := by ring
  rw [scPair_measure_tail_eq (scPair_identDistrib_translate hP o (vtx s k))]
  refine (upperPair_tail_mono hbound).trans ?_
  by_cases hshallow : |(k : ℝ)| ≤ s
  · have hcompare := le_mul_of_one_le_left (upperPair_envelope_pos μ hρ hA hs₁ u).le hB
    exact (upperPair_tail_mono (mul_le_mul_of_nonneg_left hcompare hDψ)).trans
      (hreg s hs k hshallow v hv)
  · let L := k.natAbs
    have hLcast : (L : ℝ) = |(k : ℝ)| := scPair_cast_natAbs k
    have hlong : (s : ℝ) ≤ L := by rw [hLcast]; exact le_of_lt (lt_of_not_ge hshallow)
    have hL₁ := hs₁.trans hlong
    have hL : 1 ≤ L := by exact_mod_cast hL₁
    have habs : |u| = (L : ℝ) / s := by
      dsimp [u]
      rw [abs_div, abs_of_pos hs₀, hLcast]
    have hu : 1 ≤ |u| := by rw [habs]; exact (le_div_iff₀ hs₀).2 (by simpa only [one_mul])
    have huH : |u| ≤ max 1 K := by
      rw [habs, div_le_iff₀ hs₀, hLcast]
      exact hk.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hs₀.le)
    have hlength : (s : ℝ) * |u| = L := by rw [habs, mul_comm, div_mul_cancel₀ _ hs₀.ne']
    have hrecip : 1 / |u| = (s : ℝ) / L := by rw [habs, one_div_div]
    have hns : 0 < (n : ℝ) := Nat.cast_pos.mpr (zero_lt_one.trans_le hn)
    have hcompare : envelopeB μ ρ (A L) L ((s : ℝ) / L) ≤ B * envelopeB μ ρ (A s) s u := by
      simpa only [hlength, hrecip] using hsteep n s Z u hns hs₁ hZ₀ hu huH
    have htrialSlope : |((s : ℤ) : ℝ)| ≤ L := by
      rwa [Int.cast_natCast, abs_of_pos hs₀]
    have htrial := hreg L hL (s : ℤ) htrialSlope v hv
    simp only [Int.cast_natCast] at htrial
    change P {ω | D * ψ * (B * envelopeB μ ρ (A s) s u) <
      |(passageTime ω 0 (vtx s k) : ℝ) - s * slopeCost μ ((k : ℝ) / s)|} ≤ _
    rw [scPair_center_swap μ hswap hrefl s k hs hL,
      ← scPair_measure_tail_eq (scPair_identDistrib_swap hP s k)]
    exact (upperPair_tail_mono (mul_le_mul_of_nonneg_left hcompare hDψ)).trans htrial

/-- Swap the coordinates and choose the first coordinate's sign to make it nonnegative. -/
private theorem upperPair_identDistrib_swap {F : Measure ℝ≥0} [IsProbabilityMeasure F]
    {P : Measure (Config 1)} (hP : IsIIDWeights P F) (s k : ℤ) :
    IdentDistrib (fun ω => passageTime ω 0 (vtx k.natAbs s))
      (fun ω => passageTime ω 0 (vtx s k)) P P := by
  let σ : Equiv.Perm (Option (Fin 1)) := Equiv.swap none (some 0)
  let ε (i : Option (Fin 1)) : ℤ := i.elim (if 0 ≤ k then 1 else -1) (fun _ => 1)
  have hε (i : Option (Fin 1)) : ε i = 1 ∨ ε i = -1 := by
    cases i with
    | none =>
      by_cases hk : 0 ≤ k
      · exact Or.inl (ite_eq_left hk)
      · exact Or.inr (ite_eq_right hk)
    | some _ => exact Or.inl rfl
  let Φ := signedPermIso (σ := σ) hε
  have hzero : Φ 0 = 0 := signedPerm_zero σ ε
  have hv : Φ (vtx s k) = vtx k.natAbs s := by
    apply vertexCoord_injective
    funext i
    change vertexCoord (signedPerm σ ε (vtx s k)) i = _
    rw [vertexCoord_signedPerm]
    dsimp only
    cases i with
    | none =>
      rw [show σ none = some 0 from Equiv.swap_apply_left _ _]
      change (if 0 ≤ k then 1 else -1) * k = (k.natAbs : ℤ)
      rw [Int.natCast_natAbs]
      by_cases hk : 0 ≤ k
      · rw [ite_eq_left hk, one_mul, abs_of_nonneg hk]
      · rw [ite_eq_right hk, neg_one_mul, abs_of_nonpos (le_of_not_ge hk)]
    | some i =>
      have hi : i = 0 := Subsingleton.elim _ _
      subst i
      rw [show σ (some 0) = none from Equiv.swap_apply_right _ _]
      change 1 * s = s
      rw [one_mul]
  have hmp := IsIIDWeights.measurePreserving_transport hP Φ
  have hlaw : IdentDistrib (transport Φ) id P P :=
    ⟨hmp.measurable.aemeasurable, measurable_id.aemeasurable, hmp.map_eq.trans Measure.map_id.symm⟩
  have h := hlaw.comp (measurable_passageTime 0 (vtx s k))
  have hcomp : (fun ω => passageTime ω 0 (vtx s k)) ∘ transport Φ =
      fun ω => passageTime ω 0 (vtx k.natAbs s) := by
    funext ω
    rw [Function.comp_apply, passageTime_transport, hzero, hv]
  simpa only [hcomp, Function.comp_id] using h

private theorem upperPair_point_vtx (a b : ℤ) : point (vtx a b) = pt2 a b := by
  apply ptCoord_injective
  funext i
  cases i <;> rfl

/-- Choose a positive first coordinate equal to the max-norm, preserving the passage-time
law and its center. One signed swap suffices when the second coordinate is larger. -/
private theorem upperPair_normalize {F : Measure ℝ≥0} [IsProbabilityMeasure F]
    {P : Measure (Config 1)} [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) (z : Vertex 1) (hz : z ≠ 0) :
    ∃ (s : ℕ) (k : ℤ), 1 ≤ s ∧ |(k : ℝ)| ≤ s ∧
      (s : ℝ) = max |(z.1 : ℝ)| |(z.2 0 : ℝ)| ∧
      IdentDistrib (fun ω => passageTime ω 0 (vtx s k)) (fun ω => passageTime ω 0 z) P P ∧
      μ.val (point z) = s * slopeCost μ ((k : ℝ) / s) := by
  let a := z.1
  let b := z.2 0
  have hzv : z = vtx a b := by
    apply Prod.ext
    · rfl
    · funext j
      rw [show j = 0 from Subsingleton.elim _ _]
      rfl
  have hnz : 0 < max |(a : ℝ)| |(b : ℝ)| := by
    rcases eq_or_ne a 0 with ha | ha
    · have hb : b ≠ 0 := by
        intro hb
        apply hz
        rw [hzv, ha, hb]
        rfl
      exact (abs_pos.mpr (Int.cast_ne_zero.mpr hb)).trans_le (le_max_right _ _)
    · exact (abs_pos.mpr (Int.cast_ne_zero.mpr ha)).trans_le (le_max_left _ _)
  have hswap := timeConstant_swap F P hP μ hμ
  by_cases hab : |(a : ℝ)| ≤ |(b : ℝ)|
  · have hs : 1 ≤ b.natAbs := by
      have hb : 0 < (b.natAbs : ℝ) := by rwa [max_eq_right hab, ← scPair_cast_natAbs] at hnz
      exact Nat.cast_pos.mp hb
    refine ⟨b.natAbs, a, hs, ?_, ?_, ?_, ?_⟩
    · rwa [scPair_cast_natAbs]
    · rw [scPair_cast_natAbs, max_eq_right hab]
    · rw [hzv]
      exact upperPair_identDistrib_swap hP a b
    · rw [← norm_point_vtx_eq_mul_slopeCost μ b.natAbs hs a, hzv, upperPair_point_vtx,
        upperPair_point_vtx, Int.cast_natCast, scPair_cast_natAbs, hswap (a : ℝ)]
      rcases abs_choice (b : ℝ) with hb | hb
      · rw [hb]
      · rw [hb, timeConstant_pt2_neg_left F P hP μ hμ]
  · have hab' := le_of_lt (lt_of_not_ge hab)
    have hs : 1 ≤ a.natAbs := by
      have ha : 0 < (a.natAbs : ℝ) := by rwa [max_eq_left hab', ← scPair_cast_natAbs] at hnz
      exact Nat.cast_pos.mp ha
    refine ⟨a.natAbs, (b.natAbs : ℤ), hs, ?_, ?_, ?_, ?_⟩
    · rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _), scPair_cast_natAbs,
    scPair_cast_natAbs]
      exact hab'
    · rw [scPair_cast_natAbs, max_eq_left hab']
    · rw [hzv]
      exact (scPair_identDistrib_swap hP b.natAbs a).trans (upperPair_identDistrib_swap hP a b)
    · rw [← norm_point_vtx_eq_mul_slopeCost μ a.natAbs hs (b.natAbs : ℤ), hzv,
        upperPair_point_vtx, upperPair_point_vtx, Int.cast_natCast, Int.cast_natCast,
        scPair_cast_natAbs, scPair_cast_natAbs]
      exact timeConstant_pt2_abs F P hP μ hμ a b

private theorem upperPair_rough_growth {ρ n s Z M : ℝ} (hρ : 0 < ρ) (hρ' : ρ < 1 / 2)
    (hn : 0 < n) (hs : 0 ≤ s) (hZ : 0 ≤ Z) (hM : 1 ≤ M) (hsM : s ≤ M * n) :
    let A := Z * max 1 ((s / n) ^ ((1 - ρ) / 4))
    A ^ 2 * s ^ ρ + A * Real.sqrt s ≤ M ^ (1 - ρ / 2) * (Z ^ 2 * n ^ ρ + Z * Real.sqrt n) := by
  let α := (1 - ρ) / 4
  let γ := 1 - ρ / 2
  let A := Z * max 1 ((s / n) ^ α)
  change A ^ 2 * s ^ ρ + A * Real.sqrt s ≤ M ^ γ * (Z ^ 2 * n ^ ρ + Z * Real.sqrt n)
  have hα : 0 ≤ α := by dsimp [α]; linarith only [hρ']
  have hM₀ := zero_lt_one.trans_le hM
  have hA : 0 ≤ A := mul_nonneg hZ (zero_le_one.trans (le_max_left _ _))
  have hAM : A ≤ Z * M ^ α :=
    mul_le_mul_of_nonneg_left (max_le
      (by simpa only [Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_le hM hα)
      (Real.rpow_le_rpow (div_nonneg hs hn.le) ((div_le_iff₀ hn).2 hsM) hα)) hZ
  have hpower : s ^ ρ ≤ M ^ ρ * n ^ ρ := by
    rw [← Real.mul_rpow hM₀.le hn.le]
    exact Real.rpow_le_rpow hs hsM hρ.le
  have hsqrt : Real.sqrt s ≤ M ^ (1 / 2 : ℝ) * Real.sqrt n := by
    rw [← Real.sqrt_eq_rpow, ← Real.sqrt_mul hM₀.le]
    exact Real.sqrt_le_sqrt hsM
  have hpow₁ : (M ^ α) ^ 2 * M ^ ρ ≤ M ^ γ := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hM₀.le, ← Real.rpow_add hM₀]
    apply Real.rpow_le_rpow_of_exponent_le hM
    dsimp [α, γ]
    linarith only [hρ']
  have hpow₂ : M ^ α * M ^ (1 / 2 : ℝ) ≤ M ^ γ := by
    rw [← Real.rpow_add hM₀]
    apply Real.rpow_le_rpow_of_exponent_le hM
    dsimp [α, γ]
    linarith only [hρ']
  have hfirst : A ^ 2 * s ^ ρ ≤ M ^ γ * (Z ^ 2 * n ^ ρ) := calc
    _ ≤ (Z * M ^ α) ^ 2 * (M ^ ρ * n ^ ρ) :=
      mul_le_mul (pow_le_pow_left₀ hA hAM _) hpower (Real.rpow_nonneg hs _) (sq_nonneg _)
    _ = ((M ^ α) ^ 2 * M ^ ρ) * (Z ^ 2 * n ^ ρ) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hpow₁ (mul_nonneg (sq_nonneg _) (Real.rpow_nonneg hn.le _))
  have hsecond : A * Real.sqrt s ≤ M ^ γ * (Z * Real.sqrt n) := calc
    _ ≤ (Z * M ^ α) * (M ^ (1 / 2 : ℝ) * Real.sqrt n) :=
      mul_le_mul hAM hsqrt (Real.sqrt_nonneg _) (mul_nonneg hZ (Real.rpow_nonneg hM₀.le _))
    _ = (M ^ α * M ^ (1 / 2 : ℝ)) * (Z * Real.sqrt n) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hpow₂ (mul_nonneg hZ (Real.sqrt_nonneg _))
  rw [mul_add]
  exact add_le_add hfirst hsecond

/-- (u:pair), all-direction clause (pl:917–918): if `w ≥ c_w n`, errors at all displacements of
max-norm at most `M n` are at most `C M^γ Ψ(v/x) Q`, `γ = 1 − ρ/2`. -/
theorem measure_pair_error_gt_le_all (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hF : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F) (μ : PtNorm 1)
    (hμ : IsTimeConstant P μ) (ρ : ℝ) (hρ : 0 < ρ) (hρ' : ρ < 1 / 2) (D cw : ℝ) (hD : 0 < D)
    (hcw : 0 < cw) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (Z x t M : ℝ), 1 ≤ n → 1 ≤ Z → 1 ≤ x → |t| ≤ 1 → 1 ≤ M →
      UpperTailProfile P μ ρ D x (fun s => Z * max 1 (((s : ℝ) / n) ^ ((1 - ρ) / 4))) →
      Z ^ 2 * scWidth μ n t (envelopeB μ ρ Z n t) ≤ envelopeB μ ρ Z n t ^ 2 →
      cw * n ≤ scWidth μ n t (envelopeB μ ρ Z n t) →
      ∀ (o z : Vertex 1), z ≠ 0 → |(z.1 : ℝ)| ≤ M * n → |(z.2 0 : ℝ)| ≤ M * n → ∀ v : ℝ, 1 ≤ v →
        P {ω | C * M ^ (1 - ρ / 2) * max (v / x) ((v / x) ^ 2) * envelopeB μ ρ Z n t <
            |(passageTime ω o (o + z) : ℝ) - μ.val (point z)|} ≤
          ENNReal.ofReal (Real.exp (-v)) := by
  obtain ⟨c, E, hc, hE, hbounds⟩ := envelopeB_bounds_of_abs_le μ hρ hρ' 1
  let B := c⁻¹ + (Real.sqrt cw)⁻¹
  have hcw₀ := Real.sqrt_pos.2 hcw
  have hB : 0 < B := add_pos (inv_pos.mpr hc) (inv_pos.mpr hcw₀)
  refine ⟨D * E * B, mul_pos (mul_pos hD hE) hB, ?_⟩
  intro n Z x t M hn hZ _ ht hM hreg hwidth hw o z hz hz₁ hz₂ v hv
  obtain ⟨s, k, hs, hk, hsmax, hlaw, hcenter⟩ := upperPair_normalize hP μ hμ z hz
  have hsM : (s : ℝ) ≤ M * n := hsmax.trans_le (max_le hz₁ hz₂)
  have hn₁ : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hs₁ : 1 ≤ (s : ℝ) := by exact_mod_cast hs
  have hs₀ := zero_lt_one.trans_le hs₁
  have hZ₀ := zero_le_one.trans hZ
  let Q := envelopeB μ ρ Z n t
  let A := Z * max 1 (((s : ℝ) / n) ^ ((1 - ρ) / 4))
  let u := (k : ℝ) / s
  let ψ := max (v / x) ((v / x) ^ 2)
  have hψ : 0 ≤ ψ := (sq_nonneg _).trans (le_max_right _ _)
  have hA : 1 ≤ A := one_le_mul_of_one_le_of_one_le hZ (le_max_left _ _)
  have hu : |u| ≤ 1 := by
    change |(k : ℝ) / s| ≤ 1
    rwa [abs_div, abs_of_pos hs₀, div_le_one hs₀]
  have hQ : 0 < Q := upperPair_envelope_pos μ hρ (zero_lt_one.trans_le hZ) hn₁ t
  have hlower : c * (Z ^ 2 * (n : ℝ) ^ ρ) ≤ Q := by
    simpa only [mul_assoc] using (hbounds t ht Z n hZ hn₁).1
  have hlower' : Real.sqrt cw * (Z * Real.sqrt n) ≤ Q := by
    have h := Real.sqrt_le_sqrt ((mul_le_mul_of_nonneg_left hw (sq_nonneg Z)).trans hwidth)
    rw [Real.sqrt_mul (sq_nonneg Z), Real.sqrt_sq hZ₀, Real.sqrt_mul hcw.le,
      Real.sqrt_sq hQ.le] at h
    convert h using 1; ring
  have hsum : Z ^ 2 * (n : ℝ) ^ ρ + Z * Real.sqrt n ≤ B * Q := by
    have h₁ := mul_le_mul_of_nonneg_left hlower (inv_nonneg.mpr hc.le)
    have h₂ := mul_le_mul_of_nonneg_left hlower' (inv_nonneg.mpr hcw₀.le)
    rw [← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul] at h₁
    rw [← mul_assoc, inv_mul_cancel₀ hcw₀.ne', one_mul] at h₂
    exact (add_le_add h₁ h₂).trans_eq (add_mul _ _ _).symm
  have hcompare : D * ψ * envelopeB μ ρ A s u ≤
      D * E * B * M ^ (1 - ρ / 2) * ψ * Q := calc
    _ ≤ D * ψ * (E * (A ^ 2 * (s : ℝ) ^ ρ + A * Real.sqrt s)) :=
      mul_le_mul_of_nonneg_left (hbounds u hu A s hA hs₁).2.1 (mul_nonneg hD.le hψ)
    _ ≤ D * ψ * (E * (M ^ (1 - ρ / 2) * (B * Q))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        ((upperPair_rough_growth hρ hρ' (zero_lt_one.trans_le hn₁) hs₀.le hZ₀ hM hsM).trans
          (mul_le_mul_of_nonneg_left hsum (Real.rpow_nonneg (zero_le_one.trans hM) _))) hE.le)
        (mul_nonneg hD.le hψ)
    _ = _ := by ring
  rw [scPair_measure_tail_eq (scPair_identDistrib_translate hP o z), hcenter,
    ← scPair_measure_tail_eq hlaw]
  exact (upperPair_tail_mono hcompare).trans (hreg s hs k hk v hv)

end FPPCurvature
