/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Arr.Defs
import LeanPool.FPPFluctuations.Tube.Geometry
import LeanPool.FPPFluctuations.IsotropicVariance.Paper.Proofs.Profiles.TreeGeometry

/-! # Euclidean corrections in the prelimit fields

These identities and uniform estimates give the deterministic chord contribution
in the proof of Lemma `arr` (growth.tex, l.280–282 and referee item R2-2).
-/

@[expose] public section

noncomputable section

open IsotropicVariance IsotropicVariance.Paper
open FPPFluctuations.Strip FPPFluctuations.Tube

namespace FPPFluctuations.Arr

/-- `φ_κ(t, b) = b² / ((t² + κ b²)^{1/2} + t)`: the corrected Euclidean cost of a connection of
scaled length `t` and scaled transverse displacement `b`, with `κ = A/L` (R2-2 display). -/
def phiCorr (κ t b : ℝ) : ℝ := b ^ 2 / (Real.sqrt (t ^ 2 + κ * b ^ 2) + t)

/-- `A⁻¹(|(uL, xW) − (vL, yW)| − (v − u)L)`. -/
def eucCorr (L A u v x y : ℝ) : ℝ :=
  (dist (pt (u * L) (x * arrW L A)) (pt (v * L) (y * arrW L A)) - (v - u) * L) / A

private theorem le_chord_sqrt {t k : ℝ} (hk : 0 ≤ k) :
    t ≤ Real.sqrt (t ^ 2 + k) := by
  calc
    t ≤ |t| := le_abs_self t
    _ = Real.sqrt (t ^ 2) := (Real.sqrt_sq_eq_abs t).symm
    _ ≤ Real.sqrt (t ^ 2 + k) := Real.sqrt_le_sqrt (le_add_of_nonneg_right hk)

private theorem sub_eq_sq_sub_div_add {s t : ℝ} (h : 0 < s + t) :
    s - t = (s ^ 2 - t ^ 2) / (s + t) := by
  apply (eq_div_iff h.ne').2
  ring

private theorem chord_sqrt_sub {κ t b : ℝ} (hκ : 0 ≤ κ) (ht : 0 < t) :
    Real.sqrt (t ^ 2 + κ * b ^ 2) - t = κ * phiCorr κ t b := by
  have hk : 0 ≤ κ * b ^ 2 := mul_nonneg hκ (sq_nonneg b)
  rw [sub_eq_sq_sub_div_add (add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) ht),
    Real.sq_sqrt (add_nonneg (sq_nonneg t) hk), add_sub_cancel_left, phiCorr, mul_div_assoc]

private theorem dist_pt_eq_chord_sqrt (u v x y : ℝ) :
    dist (pt u x) (pt v y) = Real.sqrt ((v - u) ^ 2 + (y - x) ^ 2) := by
  rw [dist_comm, dist_eq_norm, ← Real.sqrt_sq (norm_nonneg (pt v y - pt u x)),
    Proofs.Profiles.norm_sq_eq_lon_tr, Pt.lon_sub, tube_lon_pt, tube_lon_pt,
    tube_norm_tr, sq_abs, tube_trv_sub, tube_trv_pt, tube_trv_pt]

theorem eucCorr_eq_phiCorr {L A : ℝ} (hL : 0 < L) (hA : 0 < A) {u v : ℝ} (huv : u < v) (x y : ℝ) :
    eucCorr L A u v x y = phiCorr (A / L) (v - u) (y - x) := by
  have hW : arrW L A ^ 2 = L * A := Real.sq_sqrt (mul_nonneg hL.le hA.le)
  have hκ : 0 ≤ A / L := div_nonneg hA.le hL.le
  have hrad :
      (v * L - u * L) ^ 2 + (y * arrW L A - x * arrW L A) ^ 2 =
        L ^ 2 * ((v - u) ^ 2 + A / L * (y - x) ^ 2) := by
    rw [← sub_mul, ← sub_mul, mul_pow, mul_pow, hW]
    field_simp [hL.ne']
  rw [eucCorr, dist_pt_eq_chord_sqrt, hrad, Real.sqrt_mul (sq_nonneg L), Real.sqrt_sq hL.le,
    mul_comm (v - u) L, ← mul_sub, chord_sqrt_sub hκ (sub_pos.mpr huv)]
  have hscale : L * (A / L) = A := by
    rw [mul_comm, div_mul_cancel₀ _ hL.ne']
  rw [← mul_assoc, hscale, mul_comm, mul_div_cancel_right₀ _ hA.ne']

theorem phiCorr_zero (t b : ℝ) (ht : 0 < t) : phiCorr 0 t b = kin t 0 b := by
  rw [phiCorr, kin, zero_mul, add_zero, Real.sqrt_sq ht.le, sub_zero, two_mul]

theorem abs_phiCorr_sub_kin_le {κ t b : ℝ} (hκ : 0 ≤ κ) (ht : 0 < t) :
    |phiCorr κ t b - kin t 0 b| ≤ κ * b ^ 4 / t ^ 3 := by
  let S := Real.sqrt (t ^ 2 + κ * b ^ 2)
  have htS : t ≤ S := le_chord_sqrt (mul_nonneg hκ (sq_nonneg b))
  have hden : 0 < S + t := add_pos (ht.trans_le htS) ht
  have htwo : 0 < 2 * t := by positivity
  have hrat := chord_sqrt_sub (b := b) hκ ht
  change S - t = κ * (b ^ 2 / (S + t)) at hrat
  have hdiff : kin t 0 b - phiCorr κ t b = κ * b ^ 4 / ((2 * t) * (S + t) ^ 2) := by
    rw [kin, sub_zero]
    change b ^ 2 / (2 * t) - b ^ 2 / (S + t) = _
    calc
      _ = b ^ 2 * (S - t) / ((2 * t) * (S + t)) := by
        field_simp [htwo.ne', hden.ne']
        ring
      _ = _ := by
        rw [hrat]
        field_simp [hden.ne', htwo.ne']
  have hnum : 0 ≤ κ * b ^ 4 := mul_nonneg hκ (by positivity)
  have htden : t ≤ S + t := le_add_of_nonneg_left (ht.trans_le htS).le
  have hcube : t ^ 3 ≤ (2 * t) * (S + t) ^ 2 := by
    calc
      t ^ 3 = t * t ^ 2 := by ring
      _ ≤ (2 * t) * (S + t) ^ 2 :=
        mul_le_mul (by linarith only [ht]) (pow_le_pow_left₀ ht.le htden 2) (sq_nonneg _) htwo.le
  rw [← abs_sub_comm, hdiff, abs_of_nonneg (div_nonneg hnum (by positivity))]
  exact div_le_div_of_nonneg_left hnum (pow_pos ht 3) hcube

private theorem abs_sq_sub_sq_le {H b b' : ℝ} (hb : |b| ≤ H) (hb' : |b'| ≤ H) :
    |b ^ 2 - b' ^ 2| ≤ 2 * H * |b - b'| := by
  rw [show b ^ 2 - b' ^ 2 = (b + b') * (b - b') by ring, abs_mul]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  calc
    |b + b'| ≤ |b| + |b'| := abs_add_le _ _
    _ ≤ 2 * H := by linarith only [hb, hb']

-- The two square roots share the same longitudinal term.
private theorem phiCorr_sub_transverse {κ t b b' : ℝ} (hκ : 0 ≤ κ) (ht : 0 < t) :
    phiCorr κ t b - phiCorr κ t b' =
      (b ^ 2 - b' ^ 2) / (Real.sqrt (t ^ 2 + κ * b ^ 2) + Real.sqrt (t ^ 2 + κ * b' ^ 2)) := by
  rcases hκ.eq_or_lt with hzero | hpos
  · subst κ
    rw [phiCorr_zero t b ht, phiCorr_zero t b' ht]
    simp only [kin, sub_zero, zero_mul, add_zero, Real.sqrt_sq ht.le, ← two_mul, ← sub_div]
  let S := Real.sqrt (t ^ 2 + κ * b ^ 2)
  let S' := Real.sqrt (t ^ 2 + κ * b' ^ 2)
  have hk : 0 ≤ κ * b ^ 2 := mul_nonneg hpos.le (sq_nonneg b)
  have hk' : 0 ≤ κ * b' ^ 2 := mul_nonneg hpos.le (sq_nonneg b')
  have hsum : 0 < S + S' :=
    add_pos (ht.trans_le (le_chord_sqrt hk)) (ht.trans_le (le_chord_sqrt hk'))
  change phiCorr κ t b - phiCorr κ t b' = (b ^ 2 - b' ^ 2) / (S + S')
  apply mul_left_cancel₀ hpos.ne'
  rw [mul_sub, ← chord_sqrt_sub hpos.le ht, ← chord_sqrt_sub hpos.le ht, ← mul_div_assoc]
  change (S - t) - (S' - t) = κ * (b ^ 2 - b' ^ 2) / (S + S')
  rw [show S - t - (S' - t) = S - S' by ring, sub_eq_sq_sub_div_add hsum]
  have hS : S ^ 2 = t ^ 2 + κ * b ^ 2 := Real.sq_sqrt (add_nonneg (sq_nonneg t) hk)
  have hS' : S' ^ 2 = t ^ 2 + κ * b' ^ 2 := Real.sq_sqrt (add_nonneg (sq_nonneg t) hk')
  rw [hS, hS']
  congr 1
  ring

private theorem abs_phiCorr_sub_transverse_le {κ τ H t b b' : ℝ} (hκ : 0 ≤ κ)
    (hτ : 0 < τ) (ht : τ ≤ t) (hb : |b| ≤ H) (hb' : |b'| ≤ H) :
    |phiCorr κ t b - phiCorr κ t b'| ≤ 2 * H / τ * |b - b'| := by
  have hS : τ ≤ Real.sqrt (t ^ 2 + κ * b ^ 2) :=
    ht.trans (le_chord_sqrt (mul_nonneg hκ (sq_nonneg b)))
  have hden : τ ≤ Real.sqrt (t ^ 2 + κ * b ^ 2) + Real.sqrt (t ^ 2 + κ * b' ^ 2) :=
    hS.trans (le_add_of_nonneg_right (Real.sqrt_nonneg _))
  rw [phiCorr_sub_transverse hκ (hτ.trans_le ht), abs_div, abs_of_pos (hτ.trans_le hden)]
  calc
    _ ≤ |b ^ 2 - b' ^ 2| / τ := div_le_div_of_nonneg_left (abs_nonneg _) hτ hden
    _ ≤ 2 * H * |b - b'| / τ :=
      div_le_div_of_nonneg_right (abs_sq_sub_sq_le hb hb') hτ.le
    _ = _ := by ring

-- With the transverse term held fixed, the square root changes by at most the time increment.
private theorem abs_chord_sqrt_sub_le {t t' k : ℝ} (ht : 0 < t) (ht' : 0 < t') (hk : 0 ≤ k) :
    |Real.sqrt (t ^ 2 + k) - Real.sqrt (t' ^ 2 + k)| ≤ |t - t'| := by
  let S := Real.sqrt (t ^ 2 + k)
  let S' := Real.sqrt (t' ^ 2 + k)
  have hden : t + t' ≤ S + S' := add_le_add (le_chord_sqrt hk) (le_chord_sqrt hk)
  have hpos := (add_pos ht ht').trans_le hden
  change |S - S'| ≤ _
  rw [sub_eq_sq_sub_div_add hpos, abs_div, abs_of_pos hpos]
  have hS : S ^ 2 = t ^ 2 + k := Real.sq_sqrt (add_nonneg (sq_nonneg t) hk)
  have hS' : S' ^ 2 = t' ^ 2 + k := Real.sq_sqrt (add_nonneg (sq_nonneg t') hk)
  rw [hS, hS', add_sub_add_right_eq_sub,
    show t ^ 2 - t' ^ 2 = (t + t') * (t - t') by ring, abs_mul, abs_of_pos (add_pos ht ht')]
  apply (div_le_iff₀ hpos).2
  rw [mul_comm (t + t')]
  exact mul_le_mul_of_nonneg_left hden (abs_nonneg _)

private theorem abs_phiCorr_sub_longitudinal_le {κ τ H t t' b : ℝ} (hκ : 0 ≤ κ)
    (hτ : 0 < τ) (ht : τ ≤ t) (ht' : τ ≤ t') (hb : |b| ≤ H) :
    |phiCorr κ t b - phiCorr κ t' b| ≤ 2 * H ^ 2 / τ ^ 2 * |t - t'| := by
  let S := Real.sqrt (t ^ 2 + κ * b ^ 2)
  let S' := Real.sqrt (t' ^ 2 + κ * b ^ 2)
  have hden : τ ≤ S + t := ht.trans (le_add_of_nonneg_left (Real.sqrt_nonneg _))
  have hden' : τ ≤ S' + t' := ht'.trans (le_add_of_nonneg_left (Real.sqrt_nonneg _))
  have hpos := hτ.trans_le hden
  have hpos' := hτ.trans_le hden'
  have hprod : τ ^ 2 ≤ (S + t) * (S' + t') := by
    simpa only [pow_two] using mul_le_mul hden hden' hτ.le hpos.le
  have hS := abs_chord_sqrt_sub_le (hτ.trans_le ht) (hτ.trans_le ht')
    (mul_nonneg hκ (sq_nonneg b))
  change |S - S'| ≤ |t - t'| at hS
  have hdelta : |(S' + t') - (S + t)| ≤ 2 * |t - t'| := by
    rw [show S' + t' - (S + t) = (S' - S) + (t' - t) by ring]
    calc
      _ ≤ |S' - S| + |t' - t| := abs_add_le _ _
      _ = |S - S'| + |t - t'| := by rw [abs_sub_comm S' S, abs_sub_comm t' t]
      _ ≤ _ := by linarith only [hS]
  have hb2 : b ^ 2 ≤ H ^ 2 := by
    rw [← sq_abs b]
    exact pow_le_pow_left₀ (abs_nonneg _) hb 2
  change |b ^ 2 / (S + t) - b ^ 2 / (S' + t')| ≤ _
  rw [show b ^ 2 / (S + t) - b ^ 2 / (S' + t') =
      b ^ 2 * ((S' + t') - (S + t)) / ((S + t) * (S' + t')) by
        field_simp [hpos.ne', hpos'.ne'],
    abs_div, abs_mul, abs_of_nonneg (sq_nonneg b), abs_of_pos (mul_pos hpos hpos')]
  calc
    _ ≤ b ^ 2 * |(S' + t') - (S + t)| / τ ^ 2 :=
      div_le_div_of_nonneg_left (mul_nonneg (sq_nonneg b) (abs_nonneg _)) (sq_pos_of_pos hτ) hprod
    _ ≤ H ^ 2 * (2 * |t - t'|) / τ ^ 2 :=
      div_le_div_of_nonneg_right (mul_le_mul hb2 hdelta (abs_nonneg _) (sq_nonneg _)) (sq_nonneg _)
    _ = _ := by ring

/-- R2-2: at scaled length at least `τ` and displacement at most `H`, the corrected cost moves by at
most `C_H/τ` per unit transverse change and `C_H/τ²` per unit longitudinal change. -/
theorem abs_phiCorr_sub_le {κ τ H t t' b b' : ℝ} (hκ : 0 ≤ κ) (hτ : 0 < τ) (ht : τ ≤ t)
    (ht' : τ ≤ t') (hb : |b| ≤ H) (hb' : |b'| ≤ H) :
    |phiCorr κ t b - phiCorr κ t' b'| ≤ 2 * H / τ * |b - b'| + 2 * H ^ 2 / τ ^ 2 * |t - t'| :=
  (abs_sub_le (phiCorr κ t b) (phiCorr κ t b') (phiCorr κ t' b')).trans <|
    add_le_add (abs_phiCorr_sub_transverse_le hκ hτ ht hb hb')
      (abs_phiCorr_sub_longitudinal_le hκ hτ ht ht' hb')

end FPPFluctuations.Arr
