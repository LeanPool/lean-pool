/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.ScPair.Defs
public import LeanPool.FPPFluctuations.Lattice.ScWidth.Defs
public import LeanPool.FPPFluctuations.Curvature.Upper.Record.Defs
import LeanPool.FPPFluctuations.Curvature.Found.Useful.Symm
import LeanPool.FPPFluctuations.Curvature.Upper.Scales.Reciprocal
import LeanPool.FPPFluctuations.Lattice.ScPair.Symmetry
import LeanPool.FPPFluctuations.Lattice.ScPair.Threshold
import LeanPool.FPPFluctuations.Lattice.ScScale.Envelope
import LeanPool.FPPFluctuations.Lattice.ScScale.Testing
import LeanPool.FPPFluctuations.Lattice.ScSwap
import LeanPool.FPPFluctuations.Lattice.ScWidth.Spec
import LeanPool.FPPFluctuations.Lattice.Symm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Pair weights for rounded dyadic steps and rounded anchor chords (pl:916, 932, 945). -/

public section

namespace FPPCurvature

open FPPLattice CurvatureVariance MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

private theorem upperCell_rpow_double {r e s : ℝ} (hr : 0 < r) (hs : 0 ≤ s)
    (hs' : s ≤ 2 * r) (he : 0 ≤ e) (he' : e ≤ 1) : s ^ e ≤ 2 * r ^ e := calc
  _ ≤ (2 * r) ^ e := Real.rpow_le_rpow hs hs' he
  _ = 2 ^ e * r ^ e := Real.mul_rpow (by norm_num) hr.le
  _ ≤ _ := mul_le_mul_of_nonneg_right
    (by simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) he')
    (Real.rpow_nonneg hr.le _)

theorem upperCell_pair_compare {ρ r s y : ℝ} (hρ : 0 < ρ) (hρ' : ρ < 1 / 2)
    (hr : 0 < r) (hs : 0 < s) (hs' : s ≤ 2 * r) :
    scPairWeight ρ s y ≤ 2 * scPairWeight ρ r y := by
  have htime : scTimeFactor ρ s ≤ 2 * scTimeFactor ρ r := by
    unfold scTimeFactor
    split_ifs with hs₁ hr₁ hr₁
    · exact upperCell_rpow_double hr hs.le hs' hρ.le (by linarith only [hρ'])
    · exact (upperCell_rpow_double hr hs.le hs' hρ.le (by linarith only [hρ'])).trans
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (le_of_not_ge hr₁)
          (by linarith only [hρ'])) (by norm_num))
    · exact (upperCell_rpow_double hr hs.le hs' (by linarith only [hρ']) (by linarith only
      [hρ])).trans
        (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_ge hr hr₁ (by linarith only [hρ'])) (by norm_num))
    · exact upperCell_rpow_double hr hs.le hs' (by linarith only [hρ']) (by linarith only [hρ])
  have hm : max 1 (s ^ ((1 - ρ) / 4)) ≤ 2 * max 1 (r ^ ((1 - ρ) / 4)) := by
    apply max_le
    · linarith only [le_max_left (1 : ℝ) (r ^ ((1 - ρ) / 4))]
    · exact (upperCell_rpow_double hr hs.le hs' (by linarith only [hρ']) (by linarith only
      [hρ])).trans
        (mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num))
  unfold scPairWeight
  linarith only [htime, mul_le_mul_of_nonneg_right hm (Real.sqrt_nonneg |y|)]

theorem upperCell_rounding_factor {ρ n s z c Q : ℝ} (hρ : 0 < ρ) (hρ' : ρ < 1 / 2)
    (hn : 0 < n) (hs : 1 ≤ s) (hz : 1 ≤ z) (hc : 0 < c) (hQ : c * z ^ 2 * n ^ ρ ≤ Q) :
    z * max 1 ((s / n) ^ ((1 - ρ) / 4)) ≤ c⁻¹ * scTimeFactor ρ (s / n) * Q := by
  let r := s / n
  let α := (1 - ρ) / 4
  have hr : 0 < r := div_pos (zero_lt_one.trans_le hs) hn
  have hpow : r ^ ρ * max 1 (r ^ α) ≤ scTimeFactor ρ r := by
    unfold scTimeFactor
    split_ifs with h
    · rw [max_eq_left (Real.rpow_le_one hr.le h (by dsimp [α]; linarith only [hρ'])), mul_one]
    · have h' : 1 ≤ r := le_of_not_ge h
      rw [max_eq_right (Real.one_le_rpow h' (by dsimp [α]; linarith only [hρ'])),
        ← Real.rpow_add hr]
      exact Real.rpow_le_rpow_of_exponent_le h' (by dsimp [α]; linarith only [hρ'])
  have hmul : 1 ≤ n ^ ρ * r ^ ρ := by
    rw [← Real.mul_rpow hn.le hr.le, show n * r = s by dsimp [r]; field_simp]
    exact Real.one_le_rpow hs hρ.le
  have hQ' : z ≤ r ^ ρ * (c⁻¹ * Q) := calc
    z ≤ z ^ 2 := by nlinarith only [hz, mul_nonneg (sub_nonneg.mpr hz) (show 0 ≤ z by linarith)]
    _ ≤ z ^ 2 * (n ^ ρ * r ^ ρ) := le_mul_of_one_le_right (sq_nonneg _) hmul
    _ = r ^ ρ * (c⁻¹ * (c * z ^ 2 * n ^ ρ)) := by field_simp
    _ ≤ _ := by gcongr
  have hQpos : 0 < Q := (by positivity : 0 < c * z ^ 2 * n ^ ρ).trans_le hQ
  calc
    z * max 1 (r ^ α) ≤ (r ^ ρ * (c⁻¹ * Q)) * max 1 (r ^ α) :=
      mul_le_mul_of_nonneg_right hQ' (le_trans zero_le_one (le_max_left _ _))
    _ = c⁻¹ * Q * (r ^ ρ * max 1 (r ^ α)) := by ring
    _ ≤ c⁻¹ * Q * scTimeFactor ρ r := mul_le_mul_of_nonneg_left hpow (by positivity)
    _ = _ := by ring


private theorem upperCell_envelope_pos (μ : PtNorm 1) {ρ a s : ℝ} (hρ : 0 < ρ)
    (ha : 0 < a) (hs : 1 ≤ s) (t : ℝ) : 0 < envelopeB μ ρ a s t :=
  (scaleRA_spec μ ha (zero_lt_one.trans_le hs) t).1.trans_le
    (scaleRA_le_envelopeB μ hρ ha hs t)

private theorem upperCell_tail_mono {P : Measure (Config 1)} {a b : Vertex 1}
    {L L' m : ℝ} (hL : L ≤ L') :
    P {ω | L' < |(passageTime ω a b : ℝ) - m|} ≤
      P {ω | L < |(passageTime ω a b : ℝ) - m|} :=
  measure_mono fun _ hω => hL.trans_lt hω

private theorem upperCell_record_factor_le {α L s n H : ℝ} (hα : 0 ≤ α) (hα' : α ≤ 1)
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

private theorem upperCell_envelope_steep (μ : PtNorm 1)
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
    apply upperCell_record_factor_le _ _ hH (zero_le_one.trans hL) _ hs₀ hn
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
        (upperCell_envelope_pos μ hρ hA hs _).le) (sq_nonneg _)
    _ ≤ H ^ 2 * (Real.sqrt H * (C * envelopeB μ ρ A s u)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hrec (Real.sqrt_nonneg _)) (sq_nonneg _)
    _ = _ := by ring


private theorem upperCell_origin_tail {F : Measure ℝ≥0} [IsProbabilityMeasure F]
    {P : Measure (Config 1)} [IsProbabilityMeasure P] (hP : IsIIDWeights P F) (μ : PtNorm 1)
    (hμ : IsTimeConstant P μ) {ρ D K : ℝ} (hρ : 0 < ρ) (hρ' : ρ < 1 / 2) (hD : 0 < D) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ (n : ℕ) (Z x : ℝ), 1 ≤ n → 1 ≤ Z →
      UpperTailProfile P μ ρ D x (fun s => Z * max 1 (((s : ℝ) / n) ^ ((1 - ρ) / 4))) →
      ∀ (s : ℕ) (k : ℤ), 1 ≤ s → |(k : ℝ)| ≤ K * s → ∀ v : ℝ, 1 ≤ v →
        P {ω | D * max (v / x) ((v / x) ^ 2) *
            (B * envelopeB μ ρ (Z * max 1 (((s : ℝ) / n) ^ ((1 - ρ) / 4))) s ((k : ℝ) / s)) <
            |(passageTime ω 0 (vtx s k) : ℝ) - s * slopeCost μ ((k : ℝ) / s)|} ≤
          ENNReal.ofReal (Real.exp (-v)) := by
  have hswap := timeConstant_swap F P hP μ hμ
  have hrefl := timeConstant_refl F P hP μ hμ
  obtain ⟨B, hB, hsteep⟩ :=
    upperCell_envelope_steep μ hswap hrefl hρ hρ'.le (le_max_left 1 K)
  refine ⟨B, hB, ?_⟩
  intro n Z x hn hZ hreg s k hs hk v hv
  have hs₁ : 1 ≤ (s : ℝ) := by exact_mod_cast hs
  have hs₀ := zero_lt_one.trans_le hs₁
  have hZ₀ := zero_lt_one.trans_le hZ
  let A (l : ℕ) := Z * max 1 (((l : ℝ) / n) ^ ((1 - ρ) / 4))
  let u := (k : ℝ) / s
  let ψ := max (v / x) ((v / x) ^ 2)
  have hDψ : 0 ≤ D * ψ := mul_nonneg hD.le ((sq_nonneg _).trans (le_max_right _ _))
  have hA : 0 < A s := mul_pos hZ₀ (zero_lt_one.trans_le (le_max_left _ _))
  by_cases hshallow : |(k : ℝ)| ≤ s
  · have hcompare := le_mul_of_one_le_left (upperCell_envelope_pos μ hρ hA hs₁ u).le hB
    exact (upperCell_tail_mono (mul_le_mul_of_nonneg_left hcompare hDψ)).trans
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
    exact (upperCell_tail_mono (mul_le_mul_of_nonneg_left hcompare hDψ)).trans htrial


/-- Pair estimate in real chart coordinates with bounded physical rounding error. -/
theorem measure_upperCell_rounded_pair_gt_le
    (F : Measure ℝ≥0) [IsProbabilityMeasure F] (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ) {ρ D K : ℝ}
    (hρ : 0 < ρ) (hρ' : ρ < 1 / 2) (hD : 0 < D) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (Z x t : ℝ), 1 ≤ n → 1 ≤ Z → |t| ≤ 1 →
      UpperTailProfile P μ ρ D x (fun s => Z * max 1 (((s : ℝ) / n) ^ ((1 - ρ) / 4))) →
      let Q := envelopeB μ ρ Z n t
      let w := scWidth μ n t Q
      ∀ (o : Vertex 1) (s : ℕ) (k : ℤ) (y : ℝ), 1 ≤ s → |(k : ℝ)| ≤ K * s →
        |(k : ℝ) - t * s - w * y| ≤ 3 → ∀ v : ℝ, 1 ≤ v →
        P {ω | C * max (v / x) ((v / x) ^ 2) *
            (scPairWeight ρ ((s : ℝ) / n) y * Q + Z * max 1 (((s : ℝ) / n) ^ ((1 - ρ) / 4))) <
          |(passageTime ω o (o + vtx s k) : ℝ) - s * slopeCost μ ((k : ℝ) / s)|} ≤
            ENNReal.ofReal (Real.exp (-v)) := by
  obtain ⟨B, hB, htail⟩ := upperCell_origin_tail (K := K) hP μ hμ hρ hρ' hD
  obtain ⟨E, hE, hframe⟩ := scPair_envelope_frame μ hρ hρ'.le
  obtain ⟨J, hJ, hshift⟩ := envelopeB_shift μ hρ hρ'.le
  have hB₀ := zero_lt_one.trans_le hB
  refine ⟨D * B * J * max E 4, by positivity, ?_⟩
  intro n Z x t hn hz ht hreg Q w o s k y hs hk hround v hv
  let m := max 1 (((s : ℝ) / n) ^ ((1 - ρ) / 4))
  let t' := (k : ℝ) / s
  let k₀ := t * s + w * y
  let z := Z
  let W := scPairWeight ρ ((s : ℝ) / n) y
  let ψ := max (v / x) ((v / x) ^ 2)
  have hn₁ : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hs₁ : 1 ≤ (s : ℝ) := by exact_mod_cast hs
  have hs₀ := zero_lt_one.trans_le hs₁
  have hψ : 0 ≤ ψ := (sq_nonneg _).trans (le_max_right _ _)
  have hz₀ := zero_lt_one.trans_le hz
  have hzm : 0 < z * m := mul_pos hz₀ (zero_lt_one.trans_le (le_max_left _ _))
  have hQ : 0 < Q := upperCell_envelope_pos μ hρ hz₀ hn₁ t
  have hw : 0 < w := (scWidth_spec μ (zero_lt_one.trans_le hn₁) hQ t).1
  have hW : 0 ≤ W := by
    unfold W scPairWeight scTimeFactor
    split <;> positivity
  have hframe' : envelopeB μ ρ (z * m) s (k₀ / s) ≤ E * W * Q := by
    have hy : (k₀ - t * s) / w = y := by
      dsimp [k₀]
      rw [add_sub_cancel_left, mul_div_cancel_left₀ _ hw.ne']
    have h := hframe n s Z t k₀ hn hs₁ hz (ht.trans (by norm_num))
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
  have hcompare : D * ψ * (B * envelopeB μ ρ (Z * m) s t') ≤
      (D * B * J * max E 4) * ψ * (W * Q + Z * m) := calc
    _ ≤ D * ψ * (B * (J * (max E 4 * (W * Q + z * m)))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left htrial hB₀.le) (mul_nonneg hD.le hψ)
    _ = _ := by dsimp only [z]; ring
  change P {ω | (D * B * J * max E 4) * ψ * (W * Q + Z * m) <
    |(passageTime ω o (o + vtx s k) : ℝ) - s * slopeCost μ t'|} ≤ _
  rw [scPair_measure_tail_eq (scPair_identDistrib_translate hP o (vtx s k))]
  exact (upperCell_tail_mono hcompare).trans (htail n Z x hn hz hreg s k hs hk v hv)

end FPPCurvature
