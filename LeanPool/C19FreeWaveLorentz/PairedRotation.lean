/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

module

public import LeanPool.C19FreeWaveLorentz.PairedLimit
public import LeanPool.C19FreeWaveLorentz.FreeWaveDispersion

/-! # A common C19 calibration for matter and light

Two momenta of the same norm are compared along an axis and a face diagonal.
The five phases below are fixed by their dispersion laws on the low branch.
The clock is the massive zero mode. The two matter phases are the massive
free branch, without a claim about a localized nonlinear particle.
-/

@[expose] public section

namespace LeanLorentz

open LeanEinstein.V37Substrate

noncomputable section

/-- Transport symbol on the axis at squared momentum 2v². -/
def axisSymbol (v : ℝ) := LeanDirac.c19TransportSymbol (axialMomentum (Real.sqrt 2 * v))

/-- Transport symbol on the face diagonal at the same squared momentum. -/
def faceSymbol (v : ℝ) := LeanDirac.c19TransportSymbol ![v, v, 0]

/-- The rest term and both symbols come from the same native branches. -/
abbrev RotationPair (dt v : ℝ) := PairedPhases dt (chi0 ^ 2) (axisSymbol v) (faceSymbol v)

/-- Both preparations are in the admitted cube once their common length is small. -/
theorem rotation_pair_band (v : ℝ) (hs : 2 * v ^ 2 ≤ 1 / 4) :
    (∀ j, |axialMomentum (Real.sqrt 2 * v) j| ≤ 1 / 2) ∧
    (∀ j, |(![v, v, 0] : LeanDirac.LatticeMomentum) j| ≤ 1 / 2) := by
  have hv : |v| ≤ 1 / 2 := by nlinarith [sq_abs v]
  have hw : |Real.sqrt 2 * v| ≤ 1 / 2 := by
    have h : |Real.sqrt 2 * v| ^ 2 = 2 * v ^ 2 := by
      rw [sq_abs, mul_pow, Real.sq_sqrt (by norm_num)]
    nlinarith
  constructor <;> intro j <;> fin_cases j <;> first
    | exact hw
    | exact hv
    | exact (show |(0 : ℝ)| ≤ 1 / 2 by norm_num)

/-- A two-sided enclosure of the raw gap with the same leading coefficient
on both sides. In particular the two spatial symbols are genuinely distinct. -/
theorem rotation_pair_symbols (v : ℝ) (h0 : 0 < 2 * v ^ 2) (hs : 2 * v ^ 2 ≤ 1 / 4) :
    let s := 2 * v ^ 2
    0 ≤ axisSymbol v ∧ axisSymbol v < faceSymbol v ∧ faceSymbol v ≤ 3 ∧
    s ^ 3 / 60 - s ^ 4 / 560 ≤ faceSymbol v - axisSymbol v ∧
    faceSymbol v - axisSymbol v ≤ s ^ 3 / 60 + s ^ 4 / 560 := by
  obtain ⟨ha, hf⟩ := rotation_pair_band v hs
  have he := (c19_sixth_moment_axis_face v).1
  have hn : momentumNormSq ![v, v, 0] = 2 * v ^ 2 := by
    norm_num [momentumNormSq, Matrix.cons_val_two]
    ring
  have hl := c19_axis_face_direction_gap v (1 / 2) (by norm_num) (by norm_num) ha hf
  have hu := c19_transport_equal_wavelength_sharp _ _ (1 / 2) (by norm_num) hf ha
    (by norm_num) he.symm
  dsimp only at hl
  rw [he, hn] at hl
  rw [hn] at hu
  have hpos : 0 < (2 * v ^ 2) ^ 3 / 60 - (2 * v ^ 2) ^ 4 / 560 := by
    have hp := mul_pos (pow_pos h0 3) (show 0 < 1 / 60 - (2 * v ^ 2) / 560 by linarith)
    linarith only [hp]
  have hq := transport_le_quadratic ![v, v, 0]
  rw [hn] at hq
  exact ⟨LeanDirac.c19_transport_symbol_nonnegative _, sub_pos.mp (hpos.trans_le hl),
    hq.trans (by linarith), hl, (le_abs_self _).trans hu⟩

/-- The five-phase experiment has a solution at every admitted positive
step and every admitted nonzero wavelength parameter. -/
theorem rotation_pair_exists (dt v : ℝ) (hd : 0 < dt) (ht : dt ≤ 1 / 40)
    (h0 : 0 < 2 * v ^ 2) (hs : 2 * v ^ 2 ≤ 1 / 4) :
    Nonempty (RotationPair dt v) := by
  obtain ⟨hx, hxy, hy, _⟩ := rotation_pair_symbols v h0 hs
  apply PairedPhases.exists_of_band hd ht (sq_nonneg _) hx hxy.le
  norm_num [chi0]
  linarith

/-- A common law with free light and matter offsets still incurs a positive
error. Its optimal error scales as the squared step times the sixth power of
the common wave number, measured against the native rest clock. -/
theorem rotation_pair_calibration (dt v : ℝ) (p : RotationPair dt v)
    (hd : 0 < dt) (h0 : 0 < 2 * v ^ 2) (hs : 2 * v ^ 2 ≤ 1 / 4) :
    let ε := (p.matterGap - p.lightGap) / 4
    0 < p.lightGap ∧ p.lightGap < p.matterGap ∧
    27 * dt ^ 2 * p.nativeGap / 4 ≤ ε ∧ ε ≤ 364 * dt ^ 2 * p.nativeGap / 4 ∧
    ∀ e, (∃ L R f g, p.Fits L R f g e) ↔ ε ≤ e := by
  obtain ⟨hx, hxy, hy, _⟩ := rotation_pair_symbols v h0 hs
  have hmass : faceSymbol v < chi0 ^ 2 / 12 := by unfold chi0; linarith
  obtain ⟨hp, hlo, hlt, _⟩ := p.ordered_gaps hd hx hxy hmass
  obtain ⟨_, hl, hu, he⟩ := p.common_calibration_floor hd hx hxy hmass
  refine ⟨hp.trans_le hlo, hlt, le_trans ?_ hl, le_trans hu ?_, he⟩
  · apply div_le_div_of_nonneg_right _ (by norm_num)
    apply mul_le_mul_of_nonneg_right _ hp.le
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg dt)
    unfold chi0
    linarith
  · apply div_le_div_of_nonneg_right _ (by norm_num)
    apply mul_le_mul_of_nonneg_right _ hp.le
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg dt)
    unfold chi0
    linarith

end

end LeanLorentz
