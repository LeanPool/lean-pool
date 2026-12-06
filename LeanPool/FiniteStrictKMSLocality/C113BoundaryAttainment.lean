/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.FiniteStrictKMSLocality.C113BoundaryComplex
public import LeanPool.FiniteStrictKMSLocality.C113BoundaryFixedForm

/-! Boundary interpolation yields a self-reversed Majorana combination. -/

@[expose] public section

namespace C113

open Polynomial
open scoped Polynomial

/-- The interpolation and fixed-space arguments produce a compatible all-mode
boundary vector once the boundary polynomial and inverse thermal mode laws
have been identified. -/
theorem exists_all_mode_boundary_vector {V ι : Type*} [AddCommGroup V] [Module ℂ V]
    [Module ℝ V] [IsScalarTower ℝ ℂ V] [Fintype ι] {q : ℕ}
    (hq : 2 ≤ q) (hcard : Fintype.card ι + 1 ≤ 2 * q)
    (node : ι → ℝ) (hnode : Function.Injective node)
    (U : Submodule ℂ V) (modes : V ≃ₗ[ℂ] (ι → ℂ))
    (first : ι → ℂ) (hfirst : ∀ i, first i ≠ 0) (poly : ℂ[X] → V)
    (hpoly : ∀ p ∈ degreeLT ℂ q, poly p ∈ U ∧
      ∀ i, modes (poly p) i = first i * p.eval (node i : ℂ))
    (Rinv : V →ₗ[ℂ] V)
    (hRinv : ∀ x i, modes (Rinv x) i = (Real.exp (-(node i)) : ℂ) * modes x i)
    (J : V →ₗ[ℝ] V) (hJ : Function.Involutive J)
    (hJI : ∀ x, J (Complex.I • x) = -Complex.I • J x)
    (conjugate : V → V) (hconjugate : ∀ x ∈ U, conjugate x ∈ U)
    (hconjRinv : ∀ x, J x = conjugate (Rinv x))
    (hRinvJ : ∀ x, Rinv (J x) = conjugate x) :
    ∃ x ∈ U, Rinv x ∈ U ∧ J x = x ∧ ∀ i, modes x i ≠ 0 := by
  let W : Submodule ℂ V := U ⊓ U.comap Rinv
  let m (i : ι) : V →ₗ[ℂ] ℂ := (LinearMap.proj i).comp modes.toLinearMap
  have hW (x : V) : x ∈ W ↔ x ∈ U ∧ Rinv x ∈ U := Iff.rfl
  have hpres (x : V) (hx : x ∈ W) : J x ∈ W := by
    obtain ⟨hx, hrx⟩ := (hW x).mp hx
    exact (hW _).mpr ⟨hconjRinv x ▸ hconjugate _ hrx, hRinvJ x ▸ hconjugate _ hx⟩
  have hwitness (j : ι) : ∃ x ∈ W, m j x ≠ 0 := by
    obtain ⟨f, g, hf, hg, he, hfj⟩ :=
      boundaryInterpolation_noMissing_complex hq hcard node hnode j
    obtain ⟨hfu, hfm⟩ := hpoly f hf
    obtain ⟨hgu, hgm⟩ := hpoly g hg
    have hfg : Rinv (poly f) = poly g := modes.injective (funext fun i => by
      rw [hRinv, hfm, hgm, ← he]
      ring)
    refine ⟨poly f, (hW _).mpr ⟨hfu, hfg ▸ hgu⟩, ?_⟩
    change modes (poly f) j ≠ 0
    simpa [hfm, hfj] using hfirst j
  obtain ⟨x, hx, hfix, hn⟩ := exists_fixed_all_modes W J hJ hJI hpres m hwitness
  exact ⟨x, (hW _).mp hx |>.1, (hW _).mp hx |>.2, hfix, hn⟩

end C113
