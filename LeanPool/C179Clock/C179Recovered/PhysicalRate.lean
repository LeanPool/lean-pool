/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C179Clock.C179Recovered.RadicalCell
public import LeanPool.C179Clock.C179Recovered.FractionalRate
public import Mathlib.RingTheory.RootsOfUnity.Complex
public import Mathlib.LinearAlgebra.Dimension.Constructions

/-! Transfer the paired determinant to actual real exponential cells. The shift
is chosen only after the certificate, and need not be in a number/function
field. A narrower Lorentz factorization is then impossible. -/

@[expose] public section

namespace A62U5.RoundTwo
open Matrix Polynomial
variable {K I : Type*} [Field K] [Fintype I] [DecidableEq I]

private theorem pos_quot_ne {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (hne : x ≠ y) :
    x*y⁻¹ ≠ y*x⁻¹ := by
  intro h
  field_simp [hx.ne',hy.ne'] at h
  apply mul_ne_zero (sub_ne_zero.mpr hne) (ne_of_gt (add_pos hx hy))
  linear_combination h

theorem exp_paired_det (U : Matrix (I ⊕ I) I K) (a : Matrix (I ⊕ I) I ℝ)
    (ι : K →+* ℂ) {z : K} (R : Rotates U z) {lam : ℝ} (hl : 0 < lam)
    (hval : ∀ t k, ι (U t k) = ((Real.exp (lam * a t k) : ℝ) : ℂ))
    (hd : ∀ k, a (.inl k) k ≠ a (.inr k) k) :
    (fromCols (fun t k => Real.exp (lam*a t k))
      (fun t k => (Real.exp (lam*a t k))⁻¹)).det ≠ 0 := by
  let E : Matrix (I ⊕ I) I ℝ := fun t k => Real.exp (lam*a t k)
  let PU := fromCols U (fun t k => (U t k)⁻¹)
  let PE := fromCols E (fun t k => (E t k)⁻¹)
  have sep (k : I) : U (.inl k) k * (U (.inr k) k)⁻¹ ≠ U (.inr k) k * (U (.inl k) k)⁻¹ := by
    intro h
    have hc := congrArg ι h
    simp only [map_mul, map_inv₀, hval, ← Complex.ofReal_inv, ← Complex.ofReal_mul,
      Complex.ofReal_inj] at hc
    exact pos_quot_ne (Real.exp_pos _) (Real.exp_pos _)
      (fun hn => hd k (mul_left_cancel₀ hl.ne' (Real.exp_injective hn))) hc
  have hdet : PU.det ≠ 0 := paired_det_ne_zero U R sep
  have hm : ι.mapMatrix PU = Complex.ofRealHom.mapMatrix PE := by
    ext t c
    cases c with
    | inl k => exact hval t k
    | inr k => change ι ((U t k)⁻¹) = Complex.ofRealHom ((E t k)⁻¹)
               rw [map_inv₀,map_inv₀]; exact congrArg Inv.inv (hval t k)
  intro hz
  apply hdet
  apply ι.injective
  rw [map_zero, ι.map_det, hm, ← Complex.ofRealHom.map_det, show PE.det = 0 from hz, map_zero]

omit [DecidableEq I] in
/-- If the cosh matrix fits a guest factorization with fewer latent coordinates
than columns, the rank claim is contradictory. A polynomial test, weak numeric
rank estimate, or membership of the offset in K is not assumed. -/
theorem rotated_no_cosh_factorization {H : Type*} [Fintype H]
    (hcard : Fintype.card H < Fintype.card I)
    (U : Matrix (I ⊕ I) I K) (a : Matrix (I ⊕ I) I ℝ)
    (ι : K →+* ℂ) {z : K} (R : Rotates U z) {lam : ℝ} (hl : 0 < lam)
    (hval : ∀ t k, ι (U t k) = ((Real.exp (lam * a t k) : ℝ) : ℂ))
    (hd : ∀ k, a (.inl k) k ≠ a (.inr k) k)
    (h : ℝ) (A : Matrix (I ⊕ I) H ℝ) (B : Matrix H I ℝ) :
    A*B ≠ (fun t k => Real.cosh (lam*a t k+h)) := by
  classical
  let E : Matrix (I ⊕ I) I ℝ := fun t k => Real.exp (lam*a t k)
  let V : Matrix (I ⊕ I) I ℝ := fun t k => (E t k)⁻¹
  have full : (fromCols E V).det ≠ 0 := exp_paired_det U a ι R hl hval hd
  intro fit
  have eqn : A*B = (Real.exp h/2) • E + (Real.exp (-h)/2) • V := by
    rw [fit]
    ext t k
    change Real.cosh (lam*a t k+h) = Real.exp h/2 * Real.exp (lam*a t k)
      + Real.exp (-h)/2 * (Real.exp (lam*a t k))⁻¹
    rw [Real.cosh_eq, neg_add, Real.exp_add, Real.exp_add, Real.exp_neg (lam*a t k)]
    ring
  have ker (v : I → ℝ) (hzero : B *ᵥ v = 0) : v = 0 := by
    apply A62U5.Verify.expShift_trivial_kernel E V full h v
    rw [← eqn, ← mulVec_mulVec, hzero, mulVec_zero]
  have inj : Function.Injective B.mulVecLin := by
    intro v w hvw
    apply sub_eq_zero.mp
    exact ker _ (by change B.mulVecLin (v-w) = 0; rw [map_sub, hvw, sub_self])
  have bound := LinearMap.finrank_le_finrank_of_injective (f := B.mulVecLin) inj
  rw [Module.finrank_pi, Module.finrank_pi] at bound
  exact (not_le.mpr hcard) bound

omit [DecidableEq I] in
/-- Actual reduced rational rate m/q with arbitrary bias. Base hypotheses are
irreducibility of target-cell binomials over the respective complementary
fields; they are not concluded from generic hyperbolic geometry in this file. -/
theorem radical_no_guest {H : Type*} [Fintype H]
    (hcard : Fintype.card H < Fintype.card I)
    {q m : ℕ} (hq : 1 < q) (hm : 0 < m) (cop : m.Coprime q)
    (W : Matrix (I ⊕ I) I K) {z : K} (prim : IsPrimitiveRoot z q)
    (D : ∀ i, CellField W z q i) (irr : ∀ i, Irreducible (X ^ q - C (D i).radicand))
    (a : Matrix (I ⊕ I) I ℝ) (ι : K →+* ℂ)
    (hval : ∀ t k, ι (W t k) = ((Real.exp (a t k / q) : ℝ) : ℂ))
    (hd : ∀ k, a (.inl k) k ≠ a (.inr k) k)
    (h : ℝ) (A : Matrix (I ⊕ I) H ℝ) (B : Matrix H I ℝ) :
    A*B ≠ (fun t k => Real.cosh (((m : ℝ)/q)*a t k+h)) := by
  classical
  apply rotated_no_cosh_factorization hcard _ a ι
    (rotates_of_irreducible_cells W hq cop prim D irr) (by positivity) _ hd h A B
  intro t k
  simp only [map_pow, hval, ← Complex.ofReal_pow, Complex.ofReal_inj, ← Real.exp_natCast_mul]
  congr 1
  ring

end A62U5.RoundTwo
