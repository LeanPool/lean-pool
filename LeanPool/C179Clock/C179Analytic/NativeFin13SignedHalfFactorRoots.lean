/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.C179Clock.C179Fold.Model
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Native Fin13 Signed Half Factor Roots

Support for the physical clock synchronization theorem. -/

@[expose] public section
namespace C179Analytic

open Set MeasureTheory Matrix UpperHalfPlane
open scoped MatrixGroups UpperHalfPlane

theorem native_B1_fin13_half_factor_private_roots
    (Γ : Subgroup PGL(2, ℝ)) (u v : ℍ) (k : Fin 13 → Γ) :
    let p : Fin 13 → ℍ := fun i => (k i)⁻¹ • u
    (∀ i, v.re ≠ (p i).re) →
    (∀ i j, v.re ≠ ((p i).re + (p j).re) / 2) →
    Function.Injective p →
    let site : Fin 13 ⊕ Fin 13 → ℍ := Sum.elim p p
    let center : Fin 13 ⊕ Fin 13 → ℝ :=
      Sum.elim (fun i => -(p i).im) (fun i => (p i).im)
    let gap : Fin 13 ⊕ Fin 13 → ℝ := fun j => |v.re - (site j).re|
    let hi : Fin 13 ⊕ Fin 13 → ℂ := fun j => ⟨center j, gap j⟩
    let lo : Fin 13 ⊕ Fin 13 → ℂ := fun j => ⟨center j, -gap j⟩
    let weight : Fin 13 ⊕ Fin 13 → ℂ := fun j =>
      (((4 * (site j).im : ℝ) : ℂ))⁻¹
    (∀ j, weight j ≠ 0) ∧ (∀ j, hi j ≠ 0) ∧
      Function.Injective hi ∧ (∀ i j, hi i ≠ lo j) := by
  intro p hAbscissa hMid hp site center gap hi lo weight
  have hGap (j : Fin 13 ⊕ Fin 13) : 0 < gap j := by
    cases j with
    | inl i => exact abs_pos.mpr (sub_ne_zero.mpr (hAbscissa i))
    | inr i => exact abs_pos.mpr (sub_ne_zero.mpr (hAbscissa i))
  have recover (i j : Fin 13)
      (hIm : (p i).im = (p j).im)
      (hGapEq : |v.re - (p i).re| = |v.re - (p j).re|) : i = j := by
    apply hp
    apply UpperHalfPlane.ext_re_im _ hIm
    rcases abs_eq_abs.mp hGapEq with hSame | hOpp
    · linarith
    · exact (hMid i j (by linarith)).elim
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro j
    change (((4 * (site j).im : ℝ) : ℂ))⁻¹ ≠ 0
    exact inv_ne_zero (Complex.ofReal_ne_zero.mpr
      (mul_ne_zero (by norm_num) (site j).im_ne_zero))
  · intro j h
    have hm := congrArg Complex.im h
    change gap j = 0 at hm
    exact (hGap j).ne' hm
  · intro a b h
    have hr := congrArg Complex.re h
    have hm := congrArg Complex.im h
    cases a with
    | inl i =>
      cases b with
      | inl j =>
        change -(p i).im = -(p j).im at hr
        change |v.re - (p i).re| = |v.re - (p j).re| at hm
        exact congrArg Sum.inl (recover i j (by linarith) hm)
      | inr j =>
        change -(p i).im = (p j).im at hr
        linarith [(p i).im_pos, (p j).im_pos]
    | inr i =>
      cases b with
      | inl j =>
        change (p i).im = -(p j).im at hr
        linarith [(p i).im_pos, (p j).im_pos]
      | inr j =>
        change (p i).im = (p j).im at hr
        change |v.re - (p i).re| = |v.re - (p j).re| at hm
        exact congrArg Sum.inr (recover i j hr hm)
  · intro i j h
    have hm := congrArg Complex.im h
    change gap i = -gap j at hm
    linarith [hGap i, hGap j]

end C179Analytic
