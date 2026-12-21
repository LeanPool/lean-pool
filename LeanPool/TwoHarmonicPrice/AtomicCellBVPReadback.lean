/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.TwoHarmonicPrice.AtomicCellUniqueness

/-! # Arbitrary free-ODE branches read back to the literal C201 atomic response -/

@[expose] public section

noncomputable section

open Set

namespace C201.AppendixB.Cell

/-- The physical free ODE and b=2m'u/ell give the normalized derivative equation. -/
theorem freeMode_secondDerivative_eq {m ell u : ℝ} {p f₂ : ℂ} (hm : m ≠ 0)
    (h : (m : ℂ) * f₂ + (drift m ell u : ℂ) * p = 0) : f₂ = -((2 * u / ell : ℝ) : ℂ) * p := by
  have hmC : (m : ℂ) ≠ 0 := by exact_mod_cast hm
  have hb : (drift m ell u : ℂ) = (m : ℂ) * ((2 * u / ell : ℝ) : ℂ) := by
    dsimp [drift]
    push_cast
    ring
  rw [hb] at h
  apply mul_left_cancel₀ hmC
  linear_combination h

theorem rightDerivative_hasDerivAt (n : ℕ) (ell u : ℝ) (z : ℂ) (y : ℝ) :
    HasDerivAt (rightDerivative n ell u z)
      (-((2 * u / ell : ℝ) : ℂ) * rightDerivative n ell u z y) y := by
  by_cases hu : u = 0
  · subst u
    simpa [rightDerivative] using hasDerivAt_const y ((phase n ell - 1) * z / (ell : ℂ))
  · simpa only [rightDerivative, ite_eq_right hu] using
      expInterpolantSlope_hasDerivAt (2 * u / ell) (rightAmplitude n ell u z) y

theorem leftDerivative_hasDerivAt (n : ℕ) (ell u : ℝ) (z : ℂ) (y : ℝ) :
    HasDerivAt (leftDerivative n ell u z)
      (-((2 * u / ell : ℝ) : ℂ) * leftDerivative n ell u z y) y := by
  by_cases hu : u = 0
  · subst u
    simpa [leftDerivative] using hasDerivAt_const y ((1 - (phase n ell)⁻¹) * z / (ell : ℂ))
  · simpa only [leftDerivative, ite_eq_right hu] using
      expInterpolantSlope_hasDerivAt (2 * u / ell) (leftAmplitude n ell u z) y

/--
Every actual free right-branch solution with the literal two boundary values is the explicit
profile.
-/
theorem arbitrary_rightProfile (n : ℕ) {ell u : ℝ} (hell : 0 < ell) (hu : 0 ≤ u) {F P : ℝ → ℂ}
    {z : ℂ} (hF : ∀ t ∈ Icc 0 ell, HasDerivWithinAt F (P t) (Icc 0 ell) t)
    (hP : ∀ t ∈ Icc 0 ell, HasDerivWithinAt P (-((2 * u / ell : ℝ) : ℂ) * P t) (Icc 0 ell) t)
    (hF0 : F 0 = z) (hFell : F ell = phase n ell * z) :
    ∀ t ∈ Icc 0 ell, F t = rightProfile n ell u z t ∧ P t = rightDerivative n ell u z t := by
  have hexp : 2 * u / ell ≠ 0 → Complex.exp (((-(2 * u / ell) * ell : ℝ) : ℂ)) ≠ 1 := by
    intro hne
    by_cases hu0 : u = 0
    · simp [hu0] at hne
    · have hup : 0 < u := lt_of_le_of_ne hu (Ne.symm hu0)
      have he : -(2 * u / ell) * ell = -2 * u := by field_simp
      rw [he, ← Complex.ofReal_exp]
      exact_mod_cast (ne_of_lt (Real.exp_lt_one_iff.mpr (by linarith : -2 * u < 0)))
  apply
    freeODE_boundary_unique (r := ell) (lam := 2 * u / ell) (by constructor <;> linarith)
      (by constructor <;> linarith) hell.ne' hexp hF hP
      (fun t _ => (rightProfile_hasDerivAt n ell u z t).hasDerivWithinAt)
      (fun t _ => (rightDerivative_hasDerivAt n ell u z t).hasDerivWithinAt)
  · simpa only [rightProfile_zero] using hF0
  · rw [hFell, (profiles_twisted_endpoints n hell hu z).1]

/--
Every actual free left-branch solution is the explicit profile, including u=0 and resonances.
-/
theorem arbitrary_leftProfile (n : ℕ) {ell u : ℝ} (hell : 0 < ell) (hu : 0 ≤ u) {F P : ℝ → ℂ}
    {z : ℂ} (hF : ∀ t ∈ Icc (-ell) 0, HasDerivWithinAt F (P t) (Icc (-ell) 0) t)
    (hP :
      ∀ t ∈ Icc (-ell) 0,
        HasDerivWithinAt P (-((2 * u / ell : ℝ) : ℂ) * P t) (Icc (-ell) 0) t)
    (hF0 : F 0 = z) (hFell : F (-ell) = (phase n ell)⁻¹ * z) :
    ∀ t ∈ Icc (-ell) 0, F t = leftProfile n ell u z t ∧ P t = leftDerivative n ell u z t := by
  have hexp : 2 * u / ell ≠ 0 → Complex.exp (((-(2 * u / ell) * (-ell) : ℝ) : ℂ)) ≠ 1 := by
    intro hne
    by_cases hu0 : u = 0
    · simp [hu0] at hne
    · have hup : 0 < u := lt_of_le_of_ne hu (Ne.symm hu0)
      have he : -(2 * u / ell) * (-ell) = 2 * u := by field_simp
      rw [he, ← Complex.ofReal_exp]
      exact_mod_cast (ne_of_gt (Real.one_lt_exp_iff.mpr (by linarith : 0 < 2 * u)))
  apply
    freeODE_boundary_unique (r := -ell) (lam := 2 * u / ell) (by constructor <;> linarith)
      (by constructor <;> linarith) (neg_ne_zero.mpr hell.ne') hexp hF hP
      (fun t _ => (leftProfile_hasDerivAt n ell u z t).hasDerivWithinAt)
      (fun t _ => (leftDerivative_hasDerivAt n ell u z t).hasDerivWithinAt)
  · simpa only [leftProfile_zero] using hF0
  · rw [hFell, (profiles_twisted_endpoints n hell hu z).2]

/--
The response follows for arbitrary actual free-ODE branches with the literal twist and jump.
-/
theorem arbitrary_atomic_response (n : ℕ) {m ell u : ℝ} (hm : 0 < m) (hell : 0 < ell)
    (hu : 0 ≤ u) {Fp Pp Fm Pm : ℝ → ℂ} {z : ℂ}
    (hFp : ∀ t ∈ Icc 0 ell, HasDerivWithinAt Fp (Pp t) (Icc 0 ell) t)
    (hPp :
      ∀ t ∈ Icc 0 ell, HasDerivWithinAt Pp (-((2 * u / ell : ℝ) : ℂ) * Pp t) (Icc 0 ell) t)
    (hFm : ∀ t ∈ Icc (-ell) 0, HasDerivWithinAt Fm (Pm t) (Icc (-ell) 0) t)
    (hPm :
      ∀ t ∈ Icc (-ell) 0,
        HasDerivWithinAt Pm (-((2 * u / ell : ℝ) : ℂ) * Pm t) (Icc (-ell) 0) t)
    (hFp0 : Fp 0 = z) (hFm0 : Fm 0 = z) (hFpell : Fp ell = phase n ell * z)
    (hFmell : Fm (-ell) = (phase n ell)⁻¹ * z)
    (hjump : -((m : ℂ) * Pp 0 - (m : ℂ) * Pm 0) + (ell : ℂ) * z = ell) :
    z = atomicResponse n m ell u := by
  have hplus := arbitrary_rightProfile n hell hu hFp hPp hFp0 hFpell
  have hminus := arbitrary_leftProfile n hell hu hFm hPm hFm0 hFmell
  have hp := (hplus 0 (by constructor <;> linarith)).2
  have hn := (hminus 0 (by constructor <;> linarith)).2
  apply (atomic_jump_iff_response n hm hell hu z).mp
  unfold rightMomentum leftMomentum
  rw [← hp, ← hn]
  exact hjump

end C201.AppendixB.Cell
