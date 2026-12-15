/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Target

/-! # Nonvanishing determinants under an injective plane map -/

@[expose] public section

noncomputable section
namespace Hilbert16

/-- An injective linear map preserves nonvanishing planar determinants.
Source: elementary two-dimensional linear algebra, used in manuscript §2.4.
DAG: G11_PlaneDetInjective. -/
theorem planeDet_ne_zero_of_injective
    (L : (ℝ × ℝ) →L[ℝ] Hilbert16Target.Plane) (hL : Function.Injective L)
    (a b : ℝ × ℝ) (hab : a.1 * b.2 - a.2 * b.1 ≠ 0) :
    L a 0 * L b 1 - L a 1 * L b 0 ≠ 0 := by
  have hind (r t : ℝ) (h : r • L a + t • L b = 0) : r = 0 ∧ t = 0 := by
    have hz : r • a + t • b = 0 := hL (by simpa using h)
    have h1 := congrArg Prod.fst hz
    have h2 := congrArg Prod.snd hz
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul, Prod.fst_zero, Prod.snd_zero] at h1 h2
    have hr : r * (a.1 * b.2 - a.2 * b.1) = 0 := by
      linear_combination b.2 * h1 - b.1 * h2
    have ht : t * (a.1 * b.2 - a.2 * b.1) = 0 := by
      linear_combination a.1 * h2 - a.2 * h1
    exact ⟨(mul_eq_zero.mp hr).resolve_right hab, (mul_eq_zero.mp ht).resolve_right hab⟩
  intro h
  have h1 := hind (L b 1) (-L a 1) (by
    ext j
    fin_cases j <;> simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    · change L b 1 * L a 0 + -L a 1 * L b 0 = 0
      nlinarith [h]
    · change L b 1 * L a 1 + -L a 1 * L b 1 = 0
      ring)
  have h0 := hind (L b 0) (-L a 0) (by
    ext j
    fin_cases j <;> simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    · change L b 0 * L a 0 + -L a 0 * L b 0 = 0
      ring
    · change L b 0 * L a 1 + -L a 0 * L b 1 = 0
      nlinarith [h])
  have ha : L a = 0 := by
    ext j
    fin_cases j <;> simp_all
  have ha0 : a = 0 := hL (by simpa using ha)
  simp [ha0] at hab

end Hilbert16
