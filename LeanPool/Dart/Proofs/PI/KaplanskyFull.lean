/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.PI.PICentralSimple
public import LeanPool.Dart.Proofs.RingTheorems.T18
public import Mathlib.RingTheory.SimpleRing.Field

/-! # Kaplansky's theorem, full form

**Theorem (Kaplansky 1948, Theorem 1).** A (left) primitive ring `R` satisfying a polynomial
identity is a central simple algebra, *finite-dimensional over its centre*; if the identity is
multilinear of degree `d` (always available by `exists_multilinear`) then
`dim_{Z(R)} R ≤ (d/2)²` (`kaplansky_full`).

`T100015` (`Kaplansky.P4_of_P74_of_P51`) already gives `R` simple Artinian, `R ≅ Mₘ(E)` with
`E` a division ring. What is added here:

* `finiteDimensional_of_isSimpleRing`: a simple `F`-central PI algebra is finite-dimensional over
  `F`. By Wedderburn–Artin `A ≅ₐ[F] Mₘ(E)`; `E` is again `F`-central
  (`TauCeti.isCentral_of_isCentral_matrix`) and PI (scalar matrices `E ↪ Mₘ(E)`), hence
  finite-dimensional over `F` by the division-ring case `finiteDimensional_of_P51`.
* the sharp bound from `four_mul_finrank_le` (splitting + staircase).
* the centre of a simple ring is a field (`isField_center`, Mathlib) over which `R` is central.

Citation: Irving Kaplansky, *Rings with a polynomial identity*, Bull. Amer. Math. Soc. **54**
(1948), 575–580, Theorem 1, p. 577. The bound `(d/2)²` is in Lam, *A First Course in Noncommutative
Rings*, 2nd ed., GTM 131 (and Rowen, *Ring Theory* II, §6.1).
-/

@[expose] public section

universe u

namespace DartLean

namespace PICentralSimple

open P51 TauCeti



/-- `P51` pulls back along injective ring homomorphisms. -/
theorem P51_of_injective {R S : Type*} [Ring R] [Ring S] (φ : R →+* S)
    (hφ : Function.Injective φ) (h : P51 S) : P51 R := by
  obtain ⟨n, P, hc, hid⟩ := h
  refine ⟨n, P, hc, fun r => hφ ?_⟩
  rw [evalPI_map φ, map_zero]
  exact hid _

/-- **A simple PI algebra is finite-dimensional over its centre.** -/
theorem finiteDimensional_of_isSimpleRing (F : Type u) {A : Type u} [Field F] [Ring A]
    [Algebra F A] [Algebra.IsCentral F A] [IsSimpleRing A] (h : P51 A) :
    FiniteDimensional F A := by
  classical
  have hArt : IsArtinianRing A :=
    (Kaplansky.P4_of_P74_of_P51 (T18 (R := A) ‹IsSimpleRing A›).1 h).2
  obtain ⟨n, hn, E, _, _, ⟨e⟩⟩ := IsSimpleRing.exists_algEquiv_matrix_divisionRing F A
  have : Algebra.IsCentral F (Matrix (Fin n) (Fin n) E) := Algebra.IsCentral.of_algEquiv _ _ _ e
  have : Algebra.IsCentral F E := Algebra.IsCentral.of_matrix F E (Fin n)
  have hE : P51 E := by
    refine P51_of_injective ((e.symm.toRingEquiv.toRingHom).comp (Matrix.scalar (Fin n)))
      (e.symm.injective.comp fun a b hab => Matrix.scalar_inj.mp hab) h
  have : FiniteDimensional F E := finiteDimensional_of_P51 F hE
  exact Module.Finite.equiv e.symm.toLinearEquiv

/-- The centre of a ring is central over itself (as an algebra via `Subring.center R → R`). -/
theorem isCentral_center (R : Type*) [Ring R] : Algebra.IsCentral (Subring.center R) R where
  out x hx := ⟨⟨x, Subring.mem_center_iff.mpr (Subalgebra.mem_center_iff.mp hx)⟩, rfl⟩

/-- **Kaplansky's theorem** (full form). A left primitive PI ring `R` is simple, its centre `Z` is a
field, `R` is finite-dimensional over `Z`, and for every multilinear identity of degree `d` with
coefficient `1` at `x₀⋯x_{d-1}`, `4 · dim_Z R ≤ d²`. -/
theorem kaplansky_full {R : Type u} [Ring R] (h74 : P74.left R) (h51 : P51 R) :
    IsSimpleRing R ∧ IsField (Subring.center R) ∧ Module.Finite (Subring.center R) R ∧
      ∀ (d : ℕ) (f : FreeIntAlgebra d), IsMultilinear f → f.coeff (stdWord d) = 1 →
        (∀ r : Fin d → R, evalPI r f = 0) → 4 * Module.finrank (Subring.center R) R ≤ d ^ 2 := by
  have hsimple : IsSimpleRing R := (Kaplansky.P4_of_P74_of_P51 h74 h51).1
  have hfield := IsSimpleRing.isField_center R
  let _ : Field (Subring.center R) := hfield.toField
  have := isCentral_center R
  have hfin : FiniteDimensional (Subring.center R) R :=
    finiteDimensional_of_isSimpleRing (Subring.center R) h51
  exact ⟨hsimple, hfield, hfin, fun d f hf h1 hid =>
    four_mul_finrank_le (Subring.center R) hf h1 hid⟩

/-- **Kaplansky's theorem, right-handed or left-handed primitivity.** -/
theorem kaplansky_finite_center {R : Type u} [Ring R] (h74 : P74.left R ∨ P74.right R)
    (h51 : P51 R) : IsSimpleRing R ∧ Module.Finite (Subring.center R) R := by
  have hsimple : IsSimpleRing R := (T100015 ⟨h74, h51⟩).1
  let _ : Field (Subring.center R) := (IsSimpleRing.isField_center R).toField
  have := isCentral_center R
  exact ⟨hsimple, finiteDimensional_of_isSimpleRing (Subring.center R) h51⟩

end PICentralSimple

end DartLean
