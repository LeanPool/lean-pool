/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/
module

public import LeanPool.HalflineCapacityBounds.C112HermiteWeights
public import Mathlib.RingTheory.RootsOfUnity.Complex
public import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Tactic

/-! The exact index rescaling in Appendix A.1 and its unweighted quadratic form. -/

@[expose] public section

namespace C112

noncomputable section

/-- Half the full oscillator index for the even entries, with block parameter
0, 1, 2 representing the offset −1, 0, 1. Use only where
`hermiteEvenPhysical` holds. -/
def hermiteEvenIndex (s : Fin 3) (j : ℕ) : ℕ := 3 * j + s.val - 1

/-- Half the full oscillator index, after subtracting one, for the odd entries. -/
def hermiteOddIndex (s : Fin 3) (t : ℕ) : ℕ := 3 * t + s.val

/-- The even-index truncation removes exactly one artificial entry. -/
def hermiteEvenPhysical (s : Fin 3) (j : ℕ) : Prop := 1 ≤ 3 * j + s.val

theorem hermiteEvenPhysical_iff (s : Fin 3) (j : ℕ) :
    hermiteEvenPhysical s j ↔ ¬(s = 0 ∧ j = 0) := by
  have hs : s = 0 ↔ s.val = 0 := by
    constructor
    · rintro rfl
      rfl
    · intro h
      exact Fin.ext h
  rw [hermiteEvenPhysical, hs]
  omega

/-- The odd index at zero in the exceptional block is physical. Its full
oscillator index is one. -/
theorem hermiteOddIndex_zero : hermiteOddIndex 0 0 = 0 := rfl

/-- The entry in (A.3), using the real oscillator amplitudes. -/
def hermiteKernel (j t : ℕ) : ℝ :=
  hermiteEvenAmplitude j * hermiteOddAmplitude t /
    (2 * ((t : ℝ) - (j : ℝ) + 1 / 2))

private theorem selected_parity (s : Fin 3) (j t : ℕ) (h : hermiteEvenPhysical s j) :
    (-1 : ℝ) ^ hermiteEvenIndex s j * (-1) ^ hermiteOddIndex s t = -((-1) ^ j * (-1) ^ t) := by
  have hsum : hermiteEvenIndex s j + hermiteOddIndex s t =
      (j + t) + 1 + 2 * (j + t + s.val - 1) := by
    unfold hermiteEvenIndex hermiteOddIndex
    unfold hermiteEvenPhysical at h
    omega
  rw [← pow_add, ← pow_add, hsum, pow_add, pow_add, pow_mul]
  norm_num

private theorem selected_amplitudes (s : Fin 3) (j t : ℕ) (h : hermiteEvenPhysical s j) :
    hermiteEvenAmplitude (hermiteEvenIndex s j) * hermiteOddAmplitude (hermiteOddIndex s t) =
      -(hermiteEvenWeight s j * hermiteEvenAmplitude j *
        hermiteOddAmplitude t * hermiteOddWeight s t) := by
  let j' := hermiteEvenIndex s j
  let t' := hermiteOddIndex s t
  have hj : Real.sqrt (centralWeight j) ≠ 0 := (Real.sqrt_pos.2 (centralWeight_pos j)).ne'
  have ht : Real.sqrt (centralWeight t) ≠ 0 := (Real.sqrt_pos.2 (centralWeight_pos t)).ne'
  have ht' : Real.sqrt (4 * (t : ℝ) + 2) ≠ 0 := by positivity
  have h3 : Real.sqrt (Real.sqrt 3) ≠ 0 := by positivity
  have hjph : ¬(s = 0 ∧ j = 0) := (hermiteEvenPhysical_iff s j).mp h
  have ha : hermiteEvenWeight s j =
      Real.sqrt (Real.sqrt 3) * (Real.sqrt (centralWeight j') / Real.sqrt (centralWeight j)) := by
    simp only [hermiteEvenWeight, hjph, ite_false, j', hermiteEvenIndex,
      Real.sqrt_div (centralWeight_pos _).le]
  have hb : hermiteOddWeight s t =
      (Real.sqrt (Real.sqrt 3))⁻¹ *
        ((Real.sqrt (4 * (t' : ℝ) + 2) / Real.sqrt (4 * (t : ℝ) + 2)) *
          (Real.sqrt (centralWeight t') / Real.sqrt (centralWeight t))) := by
    simp only [hermiteOddWeight, t', hermiteOddIndex,
      Real.sqrt_mul (show 0 ≤ (4 * ((3 * t + s.val : ℕ) : ℝ) + 2) / (4 * (t : ℝ) + 2) by
        positivity),
      Real.sqrt_div (show 0 ≤ 4 * ((3 * t + s.val : ℕ) : ℝ) + 2 by positivity),
      Real.sqrt_div (centralWeight_pos _).le]
  change hermiteEvenAmplitude j' * hermiteOddAmplitude t' = _
  have hsign : (-1 : ℝ) ^ j' * (-1) ^ t' = -((-1) ^ j * (-1) ^ t) := selected_parity s j t h
  rw [ha, hb]
  unfold hermiteOddAmplitude hermiteEvenAmplitude
  linear_combination (norm := (field_simp; ring)) hsign *
    ((Real.sqrt (Real.sqrt Real.pi))⁻¹) ^ 2 *
    Real.sqrt (centralWeight j') * Real.sqrt (4 * (t' : ℝ) + 2) * Real.sqrt (centralWeight t')

private theorem selected_denominator (s : Fin 3) (j t : ℕ) (h : hermiteEvenPhysical s j) :
    2 * ((hermiteOddIndex s t : ℝ) - (hermiteEvenIndex s j : ℝ) + 1 / 2) =
      (2 * ((t : ℝ) - (j : ℝ) + 1 / 2)) * 3 := by
  unfold hermiteEvenIndex hermiteOddIndex
  have h' : 1 ≤ 3 * j + s.val := h
  push_cast [Nat.cast_sub h']
  ring

/-- The exact (A.5) entry rescaling. The parity signs contribute a minus
sign and the half-integer denominator is tripled. -/
theorem hermiteSelectedEntry (s : Fin 3) (j t : ℕ) (h : hermiteEvenPhysical s j) :
    hermiteKernel (hermiteEvenIndex s j) (hermiteOddIndex s t) =
      -(hermiteEvenWeight s j * hermiteKernel j t * hermiteOddWeight s t) / 3 := by
  unfold hermiteKernel
  rw [selected_amplitudes s j t h, selected_denominator s j t h, ← div_div]
  ring

/-- The root of unity for one angular step (2π/3). -/
def hermiteThirdRoot : ℂ := Complex.exp (2 * (Real.pi : ℂ) * Complex.I / 3)

private theorem hermiteThirdRoot_primitive : IsPrimitiveRoot hermiteThirdRoot 3 :=
  Complex.isPrimitiveRoot_exp 3 (by decide)

/-- The average phase factor for matrix entries in the full oscillator basis. -/
def hermiteThreeAngleFactor (m n : ℕ) : ℂ :=
  (1 + hermiteThirdRoot ^ ((n : ℤ) - (m : ℤ)) +
    (hermiteThirdRoot ^ ((n : ℤ) - (m : ℤ))) ^ 2) / 3

/-- Averaging the three rotations retains exactly matching oscillator residues. -/
theorem hermiteThreeAngleResidues (m n : ℕ) :
    hermiteThreeAngleFactor m n = if m % 3 = n % 3 then 1 else 0 := by
  let z : ℂ := hermiteThirdRoot ^ ((n : ℤ) - (m : ℤ))
  change (1 + z + z ^ 2) / 3 = _
  have hz : z = 1 ↔ m % 3 = n % 3 := by
    dsimp only [z]
    rw [hermiteThirdRoot_primitive.zpow_eq_one_iff_dvd]
    omega
  by_cases h : m % 3 = n % 3
  · simp [h, hz.mpr h]
    norm_num
  have hz1 := mt hz.mp h
  have hz3 : z ^ 3 = 1 := by
    change (hermiteThirdRoot ^ ((n : ℤ) - (m : ℤ))) ^ (3 : ℤ) = 1
    rw [← zpow_mul, hermiteThirdRoot_primitive.zpow_eq_one_iff_dvd]
    exact ⟨(n : ℤ) - (m : ℤ), by ring⟩
  have hfactor : (z - 1) * (1 + z + z ^ 2) = 0 := by linear_combination hz3
  have hsum := (mul_eq_zero.mp hfactor).resolve_left (sub_ne_zero.mpr hz1)
  simp [h, hsum]

/-- The same-residue even and odd oscillator entries are exactly the three
families in (A.5), including the physical odd index zero. -/
theorem hermiteSameResidue_iff (j t : ℕ) :
    (2 * j) % 3 = (2 * t + 1) % 3 ↔
      ∃ (s : Fin 3) (j' t' : ℕ), hermiteEvenPhysical s j' ∧
        hermiteEvenIndex s j' = j ∧ hermiteOddIndex s t' = t := by
  constructor
  · intro h
    let s : Fin 3 := ⟨(j + 1) % 3, Nat.mod_lt _ (by decide)⟩
    refine ⟨s, (j + 1) / 3, t / 3, ?_⟩
    simp only [s, hermiteEvenPhysical, hermiteEvenIndex, hermiteOddIndex]
    omega
  · rintro ⟨s, j', t', hph, hj, ht⟩
    unfold hermiteEvenPhysical at hph
    unfold hermiteEvenIndex at hj
    unfold hermiteOddIndex at ht
    omega

/-- The even/odd entry of the rotated sign sum in (A.2), using the
unrotated sign entry (A.3). Each half-line projection contributes one-half
of the corresponding sign entry. -/
def hermiteThreeAngleEntry (j t : ℕ) : ℂ :=
  (3 / 2 : ℂ) * hermiteThreeAngleFactor (2 * j) (2 * t + 1) * (hermiteKernel j t : ℂ)

theorem hermiteThreeAngleEntry_off_residue (j t : ℕ) (h : (2 * j) % 3 ≠ (2 * t + 1) % 3) :
    hermiteThreeAngleEntry j t = 0 := by
  simp [hermiteThreeAngleEntry, hermiteThreeAngleResidues, h]

/-- The corrected off-diagonal entry of the physical-indexed block (A.5). -/
theorem hermiteThreeAngleEntry_selected
    (s : Fin 3) (j t : ℕ) (h : hermiteEvenPhysical s j) :
    hermiteThreeAngleEntry (hermiteEvenIndex s j) (hermiteOddIndex s t) =
      -((hermiteEvenWeight s j : ℂ) * (hermiteKernel j t : ℂ) *
        (hermiteOddWeight s t : ℂ)) / 2 := by
  have hr := (hermiteSameResidue_iff (hermiteEvenIndex s j) (hermiteOddIndex s t)).mpr
    ⟨s, j, t, h, rfl, rfl⟩
  have he := congrArg (fun v : ℝ => (v : ℂ)) (hermiteSelectedEntry s j t h)
  change (hermiteKernel (hermiteEvenIndex s j) (hermiteOddIndex s t) : ℂ) =
    _ at he
  push_cast at he
  simp only [hermiteThreeAngleEntry, hermiteThreeAngleResidues, hr, ite_true, mul_one, he]
  ring

open scoped InnerProductSpace

/-- The unweighted reference block in Appendix A.2 is nonpositive for any
off-diagonal contraction, in particular the compression (P_sU) when
both maps have operator norm at most one. -/
theorem hermiteUnweightedBlock_nonpositive
    {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (S : F →L[ℂ] E) (hS : ‖S‖ ≤ 1) (x : E) (y : F) :
    -(‖x‖ ^ 2 + ‖y‖ ^ 2 + 2 * (⟪x, S y⟫_ℂ).re) / 2 ≤ 0 := by
  have hy : ‖S y‖ ≤ ‖y‖ := calc
    _ ≤ ‖S‖ * ‖y‖ := S.le_opNorm y
    _ ≤ ‖y‖ := by simpa using mul_le_mul_of_nonneg_right hS (norm_nonneg y)
  have habs : |(⟪x, S y⟫_ℂ).re| ≤ ‖x‖ * ‖y‖ := calc
    _ ≤ ‖⟪x, S y⟫_ℂ‖ := Complex.abs_re_le_norm _
    _ ≤ ‖x‖ * ‖S y‖ := norm_inner_le_norm _ _
    _ ≤ ‖x‖ * ‖y‖ := mul_le_mul_of_nonneg_left hy (norm_nonneg x)
  have lower := (abs_le.mp habs).1
  nlinarith only [lower, sq_nonneg (‖x‖ - ‖y‖)]

end

end C112

end
