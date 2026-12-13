/-
Copyright (c) 2026 Carlo Perassi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carlo Perassi
-/
module

public import LeanPool.SharpSymmetryBounds.RotationSupport
public import LeanPool.SharpSymmetryBounds.GeometricRotation
public import LeanPool.MoebiusSymmetry.M1Aux

/-!
# Frozen statements, milestone M1 (Lemmas 1 to 3 of the note)

Frozen on 2026-12-11 (commit 5ae5593). The statements (names, hypotheses,
conclusions, definitions) are unchanged since; only the proof bodies were filled
in, the same day. Rule 5 of `ONBOARDING_PROMPT.md`: a frozen statement that turns
out false is dropped and reported, never silently edited.

Polynomial model, shared with `curve-symmetry-lean`:
`BPoly = MvPolynomial (Fin 2) ℂ`, with `X 0` the affine coordinate `X` on the
first factor of `P¹ × P¹` and `X 1` the coordinate `Y` on the second.
The bidegree is `(degreeOf 0 P, degreeOf 1 P)`.
`exponent a b` is the exponent of the monomial `X ^ a * Y ^ b`.
`rotate ζ P` is `P(ζ X, ζ⁻¹ Y)` (action of `z ↦ ζ z`).
`conjugateSwap P` is `P† = ∑ conj(p_ij) X^j Y^i`.

The geometric step "the map preserves `C`, hence the transformed polynomial is
`μ P`" is a hypothesis here, as in the M1 description of the onboarding prompt.
-/

@[expose] public section

namespace MoebiusSymmetry

open MvPolynomial
open CurveSymmetry (BPoly rotate exponent conjugateSwap)

/-- Standing hypotheses of Section 1 of the note, in the algebraic form M1 uses:
`P` has bidegree `(n, n)` with `n ≥ 2`, is irreducible, and has symmetric support. -/
structure Standing (n : ℕ) (P : BPoly) : Prop where
  two_le : 2 ≤ n
  degreeOf_X : P.degreeOf 0 = n
  degreeOf_Y : P.degreeOf 1 = n
  irreducible : Irreducible P
  support_symm : ∀ a b : ℕ, P.coeff (exponent a b) ≠ 0 → P.coeff (exponent b a) ≠ 0

/-- `P(a Y, ā X)`: the action of the anti-Möbius map `z ↦ a z̄` on `P¹ × P¹`. -/
noncomputable def antiSwap (a : ℂ) : BPoly →+* BPoly :=
  eval₂Hom C (fun i => if i = 0 then C a * X 1 else C (star a) * X 0)

/-- `A(XY)` for a one-variable polynomial `A`. -/
noncomputable def ofXY (A : Polynomial ℂ) : BPoly :=
  Polynomial.aeval ((X 0 : BPoly) * X 1) A

/-- Section 1: `P† = λ P` forces symmetric support. -/
theorem support_symm_of_dagger {P : BPoly} {lam : ℂ}
    (hdag : conjugateSwap P = C lam * P) (a b : ℕ)
    (hab : P.coeff (exponent a b) ≠ 0) : P.coeff (exponent b a) ≠ 0 := by
  have h := congrArg (fun Q : BPoly => Q.coeff (exponent b a)) hdag
  simp only [CurveSymmetry.coeff_conjugateSwap, coeff_C_mul] at h
  intro h0
  rw [h0, mul_zero, star_eq_zero] at h
  exact hab h

/-- Lemma 1 (`supp`). If `P(ζX, ζ⁻¹Y) = μ P` with `ζ` a primitive `N`-th root of
unity, then `i - j ≡ c (mod N)` on the support of `P`, and `2c ≡ 0 (mod N)`. -/
theorem lemma1_supp {n N : ℕ} {P : BPoly} (hP : Standing n P) (hN : 0 < N)
    {ζ μ : ℂ} (hζ : IsPrimitiveRoot ζ N) (hrot : rotate ζ P = C μ * P) :
    ∃ c : ZMod N, (∀ s ∈ P.support, ((s 0 : ZMod N) - (s 1 : ZMod N)) = c) ∧
      2 * c = 0 := by
  obtain ⟨s₀, hs₀⟩ := M1.support_nonempty hP.irreducible.ne_zero
  refine ⟨(s₀ 0 : ZMod N) - (s₀ 1 : ZMod N), fun s hs => ?_, ?_⟩
  · have h := (ZMod.intCast_eq_intCast_iff_dvd_sub ((s₀ 0 : ℤ) - s₀ 1) ((s 0 : ℤ) - s 1) N).mpr
      (M1.weight_dvd hζ hN hrot hs hs₀)
    push_cast at h
    exact h.symm
  · have hd := M1.weight_dvd hζ hN hrot (M1.swap_mem hP.support_symm hs₀) hs₀
    simp only [CurveSymmetry.exponent_zero, CurveSymmetry.exponent_one] at hd
    have h := (ZMod.intCast_eq_intCast_iff_dvd_sub ((s₀ 0 : ℤ) - s₀ 1) ((s₀ 1 : ℤ) - s₀ 0) N).mpr
      hd
    push_cast at h
    linear_combination h

/-- Lemma 2 (`long`). If moreover `N > n`, then `N` is even, `N ≤ 2n - 2`, and with
`m = N / 2`, `P = X^m A(XY) + Y^m B(XY)` with `deg A, deg B ≤ n - m`. -/
theorem lemma2_long {n N : ℕ} {P : BPoly} (hP : Standing n P)
    {ζ μ : ℂ} (hζ : IsPrimitiveRoot ζ N) (hrot : rotate ζ P = C μ * P)
    (hNn : n < N) :
    Even N ∧ N ≤ 2 * n - 2 ∧
      ∃ A B : Polynomial ℂ, A.natDegree ≤ n - N / 2 ∧ B.natDegree ≤ n - N / 2 ∧
        P = X 0 ^ (N / 2) * ofXY A + X 1 ^ (N / 2) * ofXY B := by
  obtain ⟨hev, hsupp⟩ := M1.long_core hP.two_le hP.degreeOf_X hP.degreeOf_Y hP.irreducible
    hP.support_symm hζ hrot hNn
  have hm : 0 < N / 2 := by have := hP.two_le; omega
  have hform := M1.form_of_support hm hP.degreeOf_X hP.degreeOf_Y hsupp
  have hA := M1.partA_natDegree (N / 2) hP.degreeOf_X
  have hB := M1.partB_natDegree (N / 2) hP.degreeOf_Y
  refine ⟨Nat.even_iff.mpr hev, ?_, _, _, hA, hB, hform⟩
  by_contra hlt
  have h0 : n - N / 2 = 0 := by omega
  rw [h0] at hA hB
  have hm2 : 2 ≤ N / 2 := by have := hP.two_le; omega
  rw [hform] at hP
  exact M1.not_irreducible_const_form hm2 hA hB hP.irreducible

/-- Lemma 3 (`norefl`). In the situation of Lemma 2, `P(aY, āX) = κ P` is
impossible when `|a| = 1`: the map `z ↦ a z̄` does not preserve the curve. -/
theorem lemma3_norefl {n N : ℕ} {P : BPoly} (hP : Standing n P)
    {ζ μ : ℂ} (hζ : IsPrimitiveRoot ζ N) (hrot : rotate ζ P = C μ * P)
    (hNn : n < N) {a : ℂ} (ha : ‖a‖ = 1) (κ : ℂ) :
    antiSwap a P ≠ C κ * P := by
  intro hκ
  obtain ⟨hev, -, A, B, -, -, hform⟩ := lemma2_long hP hζ hrot hNn
  have hm2 : 2 ≤ N / 2 := by have := hP.two_le; obtain ⟨k, hk⟩ := hev; omega
  simp only [ofXY] at hform
  have hX : antiSwap a (X 0) = C a * X 1 := by simp [antiSwap]
  have hY : antiSwap a (X 1) = C (star a) * X 0 := by simp [antiSwap]
  have hfix := M1.swap_fixes_xy (antiSwap a) ha (fun c => by simp [antiSwap]) hX hY
  have himg : antiSwap a P =
      X 0 ^ (N / 2) * Polynomial.aeval ((X 0 : BPoly) * X 1) (Polynomial.C (star a ^ (N / 2)) * B) +
      X 1 ^ (N / 2) * Polynomial.aeval ((X 0 : BPoly) * X 1) (Polynomial.C (a ^ (N / 2)) * A) := by
    conv_lhs => rw [hform]
    rw [map_add, map_mul, map_mul, map_pow, map_pow, hfix, hfix, hX, hY]
    simp only [map_mul, Polynomial.aeval_C, algebraMap_eq, map_pow]
    ring
  have hrhs : C κ * P =
      X 0 ^ (N / 2) * Polynomial.aeval ((X 0 : BPoly) * X 1) (Polynomial.C κ * A) +
      X 1 ^ (N / 2) * Polynomial.aeval ((X 0 : BPoly) * X 1) (Polynomial.C κ * B) := by
    rw [hform]
    simp only [map_mul, Polynomial.aeval_C, algebraMap_eq]
    ring
  rw [himg, hrhs] at hκ
  obtain ⟨h1, -⟩ := M1.form_unique (by omega) hκ
  have hB : B = Polynomial.C (κ * a ^ (N / 2)) * A := by
    have haa : a ^ (N / 2) * star a ^ (N / 2) = 1 := by
      rw [← mul_pow, M1.mul_star_of_norm_one ha, one_pow]
    have := congrArg (fun Q => Polynomial.C (a ^ (N / 2)) * Q) h1
    simp only [← mul_assoc, ← map_mul, haa, map_one, one_mul] at this
    rw [this, map_mul, map_mul]
    ring
  rw [hB] at hform
  rw [hform] at hP
  exact M1.not_irreducible_proportional hm2 A _ hP.irreducible

end MoebiusSymmetry
