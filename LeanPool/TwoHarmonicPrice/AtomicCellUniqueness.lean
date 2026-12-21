/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.TwoHarmonicPrice.AtomicCellLimits
public import Mathlib.Analysis.Calculus.Deriv.Prod

/-! # Uniqueness for arbitrary free-ODE functions in the atomic twisted cell -/

@[expose] public section

noncomputable section

open Set

namespace C201.AppendixB.Cell

/-- Zero initial state forces zero on either side of the origin; time is rescaled to [0,1]. -/
theorem linearODE_zero_on_interval {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : E →L[ℝ] E) {D : ℝ → E} {a b : ℝ} (h0 : 0 ∈ Icc a b)
    (hD : ∀ t ∈ Icc a b, HasDerivWithinAt D (A (D t)) (Icc a b) t) (hD0 : D 0 = 0) :
    ∀ y ∈ Icc a b, D y = 0 := by
  intro y hy
  let F : ℝ → E := fun s => D (s * y)
  have hseg : ∀ s ∈ Icc (0 : ℝ) 1, s * y ∈ Icc a b := by
    intro s hs
    have hm := (convex_Icc a b) h0 hy (sub_nonneg.mpr hs.2) hs.1 (by ring : 1 - s + s = 1)
    simpa only [smul_eq_mul, mul_zero, zero_add] using hm
  have hF : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt F ((y • A) (F s)) (Icc (0 : ℝ) 1) s := by
    intro s hs
    have hd :=
      (hD (s * y) (hseg s hs)).scomp s (((hasDerivAt_id s).mul_const y).hasDerivWithinAt) hseg
    simpa only [F, Function.comp_def, id_eq, one_mul, smul_apply] using hd
  have hz :=
    eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right (K := ‖y • A‖)
      (show ContinuousOn F (Icc (0 : ℝ) 1) from fun s hs => (hF s hs).continuousWithinAt)
      (fun s hs =>
        (hF s (Ico_subset_Icc_self hs)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem hs))
      (show F 0 = 0 by simpa only [F, zero_mul] using hD0)
      (fun s _ => (y • A).le_opNorm (F s)) 1 (by constructor <;> norm_num)
  simpa only [F, one_mul] using hz

/-- Sends the free ODE state `(f, p)` to `(p, -λ * p)` by a real linear map. -/
def freeMap (lam : ℝ) : (ℂ × ℂ) →L[ℝ] (ℂ × ℂ) :=
  (ContinuousLinearMap.snd ℝ ℂ ℂ).prod ((-lam) • ContinuousLinearMap.snd ℝ ℂ ℂ)

@[simp]
theorem freeMap_apply (lam : ℝ) (v : ℂ × ℂ) : freeMap lam v = (v.2, -(lam : ℂ) * v.2) := by
  simp [freeMap, Complex.real_smul]

/-- Native constant-coefficient IVP uniqueness, without a chosen solution formula. -/
theorem freeODE_initial_unique {lam a b : ℝ} {f p g q : ℝ → ℂ} (h0 : 0 ∈ Icc a b)
    (hf : ∀ t ∈ Icc a b, HasDerivWithinAt f (p t) (Icc a b) t)
    (hp : ∀ t ∈ Icc a b, HasDerivWithinAt p (-(lam : ℂ) * p t) (Icc a b) t)
    (hg : ∀ t ∈ Icc a b, HasDerivWithinAt g (q t) (Icc a b) t)
    (hq : ∀ t ∈ Icc a b, HasDerivWithinAt q (-(lam : ℂ) * q t) (Icc a b) t) (hfi : f 0 = g 0)
    (hpi : p 0 = q 0) : ∀ t ∈ Icc a b, f t = g t ∧ p t = q t := by
  let D : ℝ → ℂ × ℂ := fun t => (f t - g t, p t - q t)
  have hD : ∀ t ∈ Icc a b, HasDerivWithinAt D (freeMap lam (D t)) (Icc a b) t := by
    intro t ht
    have hd := ((hf t ht).sub (hg t ht)).prodMk ((hp t ht).sub (hq t ht))
    convert! hd using 1
    rw [freeMap_apply]
    dsimp [D]
    apply Prod.ext
    · rfl
    · ring
  have hz :=
    linearODE_zero_on_interval (freeMap lam) h0 hD (show D 0 = 0 by simp [D, hfi, hpi])
  intro t ht
  have hh := hz t ht
  change (f t - g t, p t - q t) = (0, 0) at hh
  exact ⟨sub_eq_zero.mp (congrArg Prod.fst hh), sub_eq_zero.mp (congrArg Prod.snd hh)⟩

/-- Two zero values force the arbitrary free solution to vanish, including zero drift. -/
theorem freeODE_zero_of_two_values {lam a b r : ℝ} {f p : ℝ → ℂ} (h0 : 0 ∈ Icc a b)
    (hr : r ∈ Icc a b) (hr0 : r ≠ 0) (hexp : lam ≠ 0 → Complex.exp (((-lam * r : ℝ) : ℂ)) ≠ 1)
    (hf : ∀ t ∈ Icc a b, HasDerivWithinAt f (p t) (Icc a b) t)
    (hp : ∀ t ∈ Icc a b, HasDerivWithinAt p (-(lam : ℂ) * p t) (Icc a b) t) (hf0 : f 0 = 0)
    (hfr : f r = 0) : ∀ t ∈ Icc a b, f t = 0 ∧ p t = 0 := by
  have hrC : (r : ℂ) ≠ 0 := by exact_mod_cast hr0
  by_cases hl : lam = 0
  · subst lam
    have hs :=
      freeODE_initial_unique h0 hf hp
        (fun t _ => (linearInterpolant_hasDerivAt (p 0) 0 t).hasDerivWithinAt)
        (fun t _ => by simpa using (hasDerivAt_const t (p 0)).hasDerivWithinAt (s := Icc a b))
        (by simpa [linearInterpolant] using hf0) (by rfl)
    have hpr : p 0 * (r : ℂ) = 0 := by
      have hh := (hs r hr).1
      rw [hfr] at hh
      simpa only [linearInterpolant, zero_add] using hh.symm
    have hp0 : p 0 = 0 := (mul_eq_zero.mp hpr).resolve_right hrC
    intro t ht
    simpa [linearInterpolant, hp0] using hs t ht
  · have hlC : (lam : ℂ) ≠ 0 := by exact_mod_cast hl
    let c : ℂ := p 0 / (lam : ℂ)
    have hs :=
      freeODE_initial_unique h0 hf hp
        (fun t _ => (expInterpolant_hasDerivAt lam c 0 t).hasDerivWithinAt)
        (fun t _ => (expInterpolantSlope_hasDerivAt lam c t).hasDerivWithinAt)
        (by simpa [expInterpolant] using hf0) (by simp [expInterpolantSlope, c, hlC])
    have hcr : c * (1 - Complex.exp (((-lam * r : ℝ) : ℂ))) = 0 := by
      have hh := (hs r hr).1
      rw [hfr] at hh
      simpa only [expInterpolant, zero_add] using hh.symm
    have hc : c = 0 :=
      (mul_eq_zero.mp hcr).resolve_right (sub_ne_zero.mpr (Ne.symm (hexp hl)))
    intro t ht
    simpa [expInterpolant, expInterpolantSlope, hc] using hs t ht

/--
Arbitrary free functions with the same two endpoint values coincide, as do their derivatives.
-/
theorem freeODE_boundary_unique {lam a b r : ℝ} {f p g q : ℝ → ℂ} (h0 : 0 ∈ Icc a b)
    (hr : r ∈ Icc a b) (hr0 : r ≠ 0) (hexp : lam ≠ 0 → Complex.exp (((-lam * r : ℝ) : ℂ)) ≠ 1)
    (hf : ∀ t ∈ Icc a b, HasDerivWithinAt f (p t) (Icc a b) t)
    (hp : ∀ t ∈ Icc a b, HasDerivWithinAt p (-(lam : ℂ) * p t) (Icc a b) t)
    (hg : ∀ t ∈ Icc a b, HasDerivWithinAt g (q t) (Icc a b) t)
    (hq : ∀ t ∈ Icc a b, HasDerivWithinAt q (-(lam : ℂ) * q t) (Icc a b) t) (hf0 : f 0 = g 0)
    (hfr : f r = g r) : ∀ t ∈ Icc a b, f t = g t ∧ p t = q t := by
  have hh :=
    freeODE_zero_of_two_values h0 hr hr0 hexp (fun t ht => (hf t ht).sub (hg t ht)) (p :=
      fun t => p t - q t) (f := fun t => f t - g t)
      (fun t ht => by convert! (hp t ht).sub (hq t ht) using 1; ring) (by simp [hf0])
      (by simp [hfr])
  intro t ht
  exact ⟨sub_eq_zero.mp (hh t ht).1, sub_eq_zero.mp (hh t ht).2⟩

end C201.AppendixB.Cell
