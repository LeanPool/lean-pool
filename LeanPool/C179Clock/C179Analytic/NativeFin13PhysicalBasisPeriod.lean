/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C179Clock.C179Analytic.NativeFin13BasisPeriod
public import LeanPool.C179Clock.C179Analytic.NativeFin13PhysicalInitialValues

/-! # Native Fin13 Physical Basis Period

Support for the physical clock synchronization theorem. -/

open Complex Matrix Set
open scoped MatrixGroups UpperHalfPlane unitInterval

namespace C179Analytic

/-- A single native basis vector period, now starting at the actual prescribed
principal square-root and principal native log values at physical height v.im.
This is a value binding, not a statement about analytic germs. -/
public theorem native_B1_fin13_physical_basis_period
    (Γ : Subgroup PGL(2, ℝ)) (u v : ℍ) (k : Fin 13 → Γ) (i : Fin 13)
    (ha : ∀ j, v.re ≠ ((k j)⁻¹ • u).re)
    (hm : ∀ j l, v.re ≠ (((k j)⁻¹ • u).re + ((k l)⁻¹ • u).re) / 2)
    (hp : Function.Injective (fun j => (k j)⁻¹ • u)) :
    let p : Fin 13 → ℍ := fun j => (k j)⁻¹ • u
    let site : Fin 13 ⊕ Fin 13 → ℍ := Sum.elim p p
    let center : Fin 13 ⊕ Fin 13 → ℝ := Sum.elim (fun j => -(p j).im) (fun j => (p j).im)
    let hi : Fin 13 ⊕ Fin 13 → ℂ := fun j => ⟨center j, |v.re - (site j).re|⟩
    let lo : Fin 13 ⊕ Fin 13 → ℂ := fun j => ⟨center j, -|v.re - (site j).re|⟩
    let F : Set ℂ := insert 0 (range hi ∪ range lo)
    let H (j : Fin 13) (z : ℂ) := b1NativeHeightCosh v.re (p j) z
    let R (j : Fin 13) (z : ℂ) := H j z ^ 2 - 1
    let t₀ : ℂ := (v.im : ℂ)
    let s (j : Fin 13) := (H j t₀ ^ 2 - 1) ^ (1/2 : ℂ)
    let ℓ (j : Fin 13) := b1NativeHeightLog v.re (p j) t₀
    ∃ P : Path t₀ t₀, (∀ t : I, P t ∉ F) ∧ ∃ W L : Fin 13 → C(I, ℂ),
      (∀ j, W j 0 = s j ∧ W j 0 = exp (ℓ j) - H j t₀ ∧ W j 1 = s j ∧ L j 0 = ℓ j ∧
        L j 1 - L j 0 = if j = i then 4 * (Real.pi : ℂ) * Complex.I else 0) ∧
      ∀ j (t : I), W j t ≠ 0 ∧ W j t ^ 2 = R j (P t) ∧ exp (L j t) = H j (P t) + W j t := by
  intro p site center hi lo F H R t₀ s ℓ
  have hInit := native_B1_fin13_physical_initial_values Γ u v k ha
  change (∀ j, s j ^ 2 = H j t₀ ^ 2 - 1) ∧
    (∀ j, exp (ℓ j) = H j t₀ + s j) ∧ (∀ j, s j = exp (ℓ j) - H j t₀) at hInit
  obtain ⟨P, hP, W, L, hEnds, hState⟩ :=
    native_B1_fin13_basis_period Γ u v k i ha hm hp s ℓ hInit.1 hInit.2.1
  refine ⟨P, hP, W, L, ?_, hState⟩
  intro j
  exact ⟨(hEnds j).1, (hEnds j).1.trans (hInit.2.2 j), (hEnds j).2⟩

end C179Analytic
