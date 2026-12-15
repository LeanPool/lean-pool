/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperty
public import Mathlib.Algebra.Ring.Idempotent
public import Mathlib.Algebra.Group.Units.Opposite
import Mathlib.Tactic.NoncommRing
public import Mathlib.LinearAlgebra.Matrix.Notation

/-! # Database of Ring Theory property 000053 -/

@[expose] public section

namespace DartLean

namespace P53

open MulOpposite

variable {R S : Type*} [Ring R] [Ring S]

/-- Šter's Definition 2.1(i) (= *Corner rings*, Definition 2.3): `a` is *weakly clean* if
`a - e - u ∈ (1 - e)Ra` for some idempotent `e` and some unit `u`. The membership is spelled out
as `∃ r, a - e - u = (1 - e) * r * a`. -/
def WeaklyClean (a : R) : Prop :=
  ∃ e u r : R, IsIdempotentElem e ∧ IsUnit u ∧ a - e - u = (1 - e) * r * a

/-- `a` is a *clean* element: a sum of an idempotent and a unit. -/
def IsCleanElem (a : R) : Prop :=
  ∃ e u : R, IsIdempotentElem e ∧ IsUnit u ∧ a = e + u

/-- Šter's Definition 2.1(iii): the matrix `!![a, 0; 0, 0]` is a clean element of `M₂(R)`. -/
def CleanDiag (a : R) : Prop :=
  IsCleanElem (!![a, 0; 0, 0] : Matrix (Fin 2) (Fin 2) R)

/-- Expansion of a `2 × 2` matrix product entry; used throughout below. -/
theorem mul_apply_two (Y Z : Matrix (Fin 2) (Fin 2) R) (i j : Fin 2) :
    (Y * Z) i j = Y i 0 * Z 0 j + Y i 1 * Z 1 j := by
  rw [Matrix.mul_apply, Fin.sum_univ_two]

/-- Being weakly clean transports along a ring isomorphism. -/
theorem WeaklyClean.map (φ : R ≃+* S) {a : R} (h : WeaklyClean a) : WeaklyClean (φ a) := by
  obtain ⟨e, u, r, he, hu, ha⟩ := h
  exact ⟨φ e, φ u, φ r, by simpa [IsIdempotentElem] using congrArg φ he,
    hu.map (φ : R →+* S), by simpa using congrArg φ ha⟩

/-- Šter, *Corner rings of a clean ring need not be clean*, Lemma 2.1: `a` is clean if and only if
`u * a = e * u + 1` for some idempotent `e` and unit `u`. Both directions are the substitution
`e ↦ u⁻¹eu`, `u ↦ u⁻¹`. -/
theorem isCleanElem_iff {a : R} :
    IsCleanElem a ↔ ∃ (e : R) (u : Rˣ), IsIdempotentElem e ∧ (u : R) * a = e * u + 1 := by
  have hconj : ∀ (e : R) (u : Rˣ), IsIdempotentElem e → IsIdempotentElem ((↑u⁻¹ : R) * e * u) := by
    intro e u he
    calc (↑u⁻¹ * e * u) * ((↑u⁻¹ : R) * e * u)
        = (↑u⁻¹ : R) * e * ((u : R) * ↑u⁻¹) * e * u := by noncomm_ring
    _ = (↑u⁻¹ : R) * (e * e) * u := by rw [u.mul_inv]; noncomm_ring
    _ = (↑u⁻¹ : R) * e * u := by rw [he.eq]
  constructor
  · rintro ⟨e, u, he, ⟨u₀, rfl⟩, rfl⟩
    refine ⟨(↑u₀⁻¹ : R) * e * u₀, u₀⁻¹, hconj e u₀ he, ?_⟩
    calc (↑u₀⁻¹ : R) * (e + u₀) = ↑u₀⁻¹ * e * ((u₀ : R) * ↑u₀⁻¹) + ↑u₀⁻¹ * u₀ := by
          rw [u₀.mul_inv]; noncomm_ring
    _ = ↑u₀⁻¹ * e * ↑u₀ * ↑u₀⁻¹ + 1 := by rw [u₀.inv_mul]; noncomm_ring
  · rintro ⟨e, u, he, h⟩
    refine ⟨(↑u⁻¹ : R) * e * u, ↑u⁻¹, hconj e u he, u⁻¹.isUnit, ?_⟩
    calc a = (↑u⁻¹ : R) * ((u : R) * a) := by rw [← mul_assoc, u.inv_mul, one_mul]
    _ = (↑u⁻¹ : R) * (e * u + 1) := by rw [h]
    _ = ↑u⁻¹ * e * u + ↑u⁻¹ := by noncomm_ring

/-- Šter [Corner rings], Proposition 2.2, direction (i) ⟹ (iii): from `a - e - u = (1 - e)ra` one
builds an explicit clean decomposition of `diag(a, 0)` in `M₂(R)`.

This is a shortcut around Šter's own construction (which goes through `Lemma 2.1` and a product of
three elementary matrices): with `s := (1 - e)r` and `k := 1 - e - s`, so that `k + s = 1 - e` acts
as the identity on both `k` and `s` from the left, the matrix `E = !![1-k, s; k, 1-s]` is
idempotent, and its complement `U = diag(a,0) - E` is a unit — the elementary matrix
`L = !![1, 1; s-1, s]` row-reduces it to `K = L * U = !![a-1, -1; -u, 0]`, which is visibly
invertible because `u` is. -/
theorem CleanDiag.of_weaklyClean {a : R} (h : WeaklyClean a) : CleanDiag a := by
  obtain ⟨e, u, r, he, ⟨u₀, rfl⟩, heq⟩ := h
  set s : R := (1 - e) * r with hs_def
  have hoes : (1 - e) * s = s := by rw [hs_def, ← mul_assoc, he.one_sub.eq]
  set k : R := 1 - e - s with hk_def
  have hoek : (1 - e) * k = k := by rw [hk_def, mul_sub, he.one_sub.eq, hoes]
  have hksum : k + s = 1 - e := by rw [hk_def]; abel
  have hkk : k * k + s * k = k := by rw [← add_mul, hksum]; exact hoek
  have hkss : k * s + s * s = s := by rw [← add_mul, hksum]; exact hoes
  have hu_val : (u₀ : R) = a - e - s * a := by rw [← heq]; abel
  set E : Matrix (Fin 2) (Fin 2) R := !![1 - k, s; k, 1 - s] with hE_def
  set U : Matrix (Fin 2) (Fin 2) R := !![a - 1 + k, -s; -k, s - 1] with hU_def
  set L : Matrix (Fin 2) (Fin 2) R := !![1, 1; s - 1, s] with hL_def
  set L' : Matrix (Fin 2) (Fin 2) R := !![s, -1; 1 - s, 1] with hL'_def
  set K : Matrix (Fin 2) (Fin 2) R := !![a - 1, -1; -(u₀ : R), 0] with hK_def
  set K' : Matrix (Fin 2) (Fin 2) R :=
    !![0, -(↑u₀⁻¹ : R); -1, -((a - 1) * (↑u₀⁻¹ : R))] with hK'_def
  have hLL' : L * L' = 1 := by
    rw [hL_def, hL'_def, Matrix.one_fin_two]
    ext i j
    fin_cases i <;> fin_cases j
    · simp only [Fin.zero_eta, Fin.isValue, mul_apply_two, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_zero, Matrix.cons_val_fin_one, one_mul, Matrix.cons_val_one,
        add_sub_cancel]
    · simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one, mul_apply_two, Matrix.of_apply,
        Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_fin_one, Matrix.cons_val_one,
        mul_neg, mul_one, neg_add_cancel]
    · simp only [Fin.mk_one, Fin.isValue, Fin.zero_eta, mul_apply_two, Matrix.of_apply,
        Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_fin_one, Matrix.cons_val_one]
      noncomm_ring
    · simp only [Fin.mk_one, Fin.isValue, mul_apply_two, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_zero, Matrix.cons_val_fin_one, Matrix.cons_val_one, mul_neg, mul_one,
        neg_sub, sub_add_cancel]
  have hL'L : L' * L = 1 := by
    rw [hL_def, hL'_def, Matrix.one_fin_two]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [mul_apply_two]
  have hKK' : K * K' = 1 := by
    rw [hK_def, hK'_def, Matrix.one_fin_two]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [mul_apply_two, u₀.mul_inv]
  have hK'K : K' * K = 1 := by
    rw [hK_def, hK'_def, Matrix.one_fin_two]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [mul_apply_two, mul_assoc, u₀.inv_mul]
  have hLU : L * U = K := by
    rw [hL_def, hU_def, hK_def]
    ext i j
    fin_cases i <;> fin_cases j
    · simp only [Fin.zero_eta, Fin.isValue, mul_apply_two, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_zero, Matrix.cons_val_fin_one, one_mul, Matrix.cons_val_one, mul_neg,
        add_neg_cancel_right]
    · simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one, mul_apply_two, Matrix.of_apply,
        Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_fin_one, Matrix.cons_val_one,
        mul_neg, one_mul]
      noncomm_ring
    · simp only [Fin.mk_one, Fin.isValue, Fin.zero_eta, mul_apply_two, Matrix.of_apply,
        Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_fin_one, Matrix.cons_val_one,
        mul_neg]
      rw [hk_def, hu_val]
      noncomm_ring
    · simp only [Fin.mk_one, Fin.isValue, mul_apply_two, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_zero, Matrix.cons_val_fin_one, Matrix.cons_val_one, mul_neg]
      noncomm_ring
  refine ⟨E, U, ?_, ?_, ?_⟩
  · rw [IsIdempotentElem, hE_def]
    ext i j
    fin_cases i <;> fin_cases j
    · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_mul, Nat.succ_eq_add_one, Nat.reduceAdd,
        Matrix.vecMul_cons, Matrix.head_cons, Matrix.smul_cons, smul_eq_mul, Matrix.smul_empty,
        Matrix.tail_cons, Matrix.empty_vecMul, add_zero, Matrix.add_cons, Matrix.empty_add_empty,
        Matrix.empty_mul, Equiv.symm_apply_apply, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_zero, Matrix.cons_val_fin_one]
      calc (1 - k) * (1 - k) + s * k = 1 - k - k + (k * k + s * k) := by noncomm_ring
      _ = 1 - k := by rw [hkk]; abel
    · simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one, Matrix.cons_mul, Nat.succ_eq_add_one,
        Nat.reduceAdd, Matrix.vecMul_cons, Matrix.head_cons, Matrix.smul_cons, smul_eq_mul,
        Matrix.smul_empty, Matrix.tail_cons, Matrix.empty_vecMul, add_zero, Matrix.add_cons,
        Matrix.empty_add_empty, Matrix.empty_mul, Equiv.symm_apply_apply, Matrix.of_apply,
        Matrix.cons_val', Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.cons_val_zero]
      calc (1 - k) * s + s * (1 - s) = s + s - (k * s + s * s) := by noncomm_ring
      _ = s := by rw [hkss]; abel
    · simp only [Fin.mk_one, Fin.isValue, Fin.zero_eta, Matrix.cons_mul, Nat.succ_eq_add_one,
        Nat.reduceAdd, Matrix.vecMul_cons, Matrix.head_cons, Matrix.smul_cons, smul_eq_mul,
        Matrix.smul_empty, Matrix.tail_cons, Matrix.empty_vecMul, add_zero, Matrix.add_cons,
        Matrix.empty_add_empty, Matrix.empty_mul, Equiv.symm_apply_apply, Matrix.of_apply,
        Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_fin_one, Matrix.cons_val_one]
      calc k * (1 - k) + (1 - s) * k = k + k - (k * k + s * k) := by noncomm_ring
      _ = k := by rw [hkk]; abel
    · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_mul, Nat.succ_eq_add_one, Nat.reduceAdd,
        Matrix.vecMul_cons, Matrix.head_cons, Matrix.smul_cons, smul_eq_mul, Matrix.smul_empty,
        Matrix.tail_cons, Matrix.empty_vecMul, add_zero, Matrix.add_cons, Matrix.empty_add_empty,
        Matrix.empty_mul, Equiv.symm_apply_apply, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_one, Matrix.cons_val_fin_one]
      calc k * s + (1 - s) * (1 - s) = 1 - s - s + (k * s + s * s) := by noncomm_ring
      _ = 1 - s := by rw [hkss]; abel
  · rw [← Units.isUnit_units_mul (⟨L, L', hLL', hL'L⟩ : (Matrix (Fin 2) (Fin 2) R)ˣ) U]
    exact hLU ▸ ⟨⟨K, K', hKK', hK'K⟩, rfl⟩
  · rw [hE_def, hU_def]
    ext i j
    fin_cases i <;> fin_cases j <;> simp

/-- Šter [Corner rings], Proposition 2.2, direction (iii) ⟹ (i), transcribed.

By Lemma 2.1 write `U * A = F * U + 1` with `F` idempotent, `U` a unit and `A = diag(a, 0)`.
Multiplying on the left by `1 - F` gives `(1 - F)UA = 1 - F`, so `1 - F` has second column zero,
i.e. `F₁₂ = 0` and `F₂₂ = 1`. Writing `U = !![α, β; γ, δ]` and `f := F₁₁`, `w := F₂₁`, the four
entries of `U * A = F * U + 1` read

  `αa = fα + 1`,  `fβ = 0`,  `γa = wα + γ`,  `wβ + δ + 1 = 0`.

The last two say `!![1, β; 0, 1] * !![1, 0; w, 1] * U = !![α + βγa, 0; γa, -1]`, which after one
more elementary column operation becomes `!![u, 0; 0, -1]` for `u := α + βγa`; being a product of
units, it is a unit, hence so is `u`. Substituting `α = u - βγa` into the first equation and using
`fβ = 0` gives `ua - βγa² = fu + 1`, i.e. `a - u⁻¹fu - u⁻¹ = u⁻¹βγa² = (1 - u⁻¹fu)(u⁻¹βγa)a`. -/
theorem WeaklyClean.of_cleanDiag {a : R} (h : CleanDiag a) : WeaklyClean a := by
  obtain ⟨F, U, hF, hUA⟩ := isCleanElem_iff.mp h
  set A : Matrix (Fin 2) (Fin 2) R := !![a, 0; 0, 0] with hA_def
  -- `1 - F = (1 - F) * U * A` has second column zero
  have hcol : (1 - F) * ((U : Matrix (Fin 2) (Fin 2) R) * A) = 1 - F := by
    rw [hUA]
    calc (1 - F) * (F * (U : Matrix (Fin 2) (Fin 2) R) + 1)
        = ((1 - F) * F) * (U : Matrix (Fin 2) (Fin 2) R) + (1 - F) := by noncomm_ring
    _ = 1 - F := by rw [hF.one_sub_mul_self]; noncomm_ring
  have hFcol : ∀ i, (1 - F) i 1 = 0 := fun i => by
    conv_lhs => rw [← hcol]
    simp [mul_apply_two, hA_def]
  have hF01 : F 0 1 = 0 := by
    have h := hFcol 0
    rwa [Matrix.sub_apply, Matrix.one_apply_ne (by decide), zero_sub, neg_eq_zero] at h
  have hF11 : F 1 1 = 1 := by
    have h := hFcol 1
    rw [Matrix.sub_apply, Matrix.one_apply_eq, sub_eq_zero] at h
    exact h.symm
  -- Šter's `α, β, γ, δ`, and the four scalar equations read off `U * A = F * U + 1`
  set α : R := (U : Matrix (Fin 2) (Fin 2) R) 0 0 with hα_def
  set β : R := (U : Matrix (Fin 2) (Fin 2) R) 0 1 with hβ_def
  set γ : R := (U : Matrix (Fin 2) (Fin 2) R) 1 0 with hγ_def
  set δ : R := (U : Matrix (Fin 2) (Fin 2) R) 1 1 with hδ_def
  set f : R := F 0 0 with hf_def
  set w : R := F 1 0 with hw_def
  have hff : IsIdempotentElem f := by
    have h := congrArg (fun M : Matrix (Fin 2) (Fin 2) R => M 0 0) hF.eq
    simpa [mul_apply_two, hF01, IsIdempotentElem] using h
  have e00 : α * a = f * α + 1 := by
    have h := congrArg (fun M : Matrix (Fin 2) (Fin 2) R => M 0 0) hUA
    simpa [mul_apply_two, hA_def, hF01, Matrix.add_apply, Matrix.one_apply] using h
  have e01 : f * β = 0 := by
    have h := congrArg (fun M : Matrix (Fin 2) (Fin 2) R => M 0 1) hUA
    simpa [mul_apply_two, hA_def, hF01, Matrix.add_apply, Matrix.one_apply, eq_comm] using h
  have e10 : γ * a = w * α + γ := by
    have h := congrArg (fun M : Matrix (Fin 2) (Fin 2) R => M 1 0) hUA
    simpa [mul_apply_two, hA_def, hF11, Matrix.add_apply, Matrix.one_apply] using h
  have e11 : w * β + δ + 1 = 0 := by
    have h := congrArg (fun M : Matrix (Fin 2) (Fin 2) R => M 1 1) hUA
    simpa [mul_apply_two, hA_def, hF11, Matrix.add_apply, Matrix.one_apply, eq_comm] using h
  -- `u = α + βγa` is a unit: `!![1,β;0,1] * !![1,0;w,1] * U * !![1,0;γa,1] = !![u,0;0,-1]`
  have hlow : ∀ c : R, IsUnit (!![1, 0; c, 1] : Matrix (Fin 2) (Fin 2) R) := fun c =>
    ⟨⟨_, !![1, 0; -c, 1], by simp [Matrix.one_fin_two], by simp [Matrix.one_fin_two]⟩, rfl⟩
  have hupp : ∀ c : R, IsUnit (!![1, c; 0, 1] : Matrix (Fin 2) (Fin 2) R) := fun c =>
    ⟨⟨_, !![1, -c; 0, 1], by simp [Matrix.one_fin_two], by simp [Matrix.one_fin_two]⟩, rfl⟩
  set u : R := α + β * (γ * a) with hu_def
  have hQU : (!![1, 0; w, 1] : Matrix (Fin 2) (Fin 2) R) * (U : Matrix (Fin 2) (Fin 2) R)
      = !![α, β; γ * a, -1] := by
    ext i j
    fin_cases i <;> fin_cases j
    · simp only [Fin.zero_eta, Fin.isValue, mul_apply_two, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_zero, Matrix.cons_val_fin_one, ← hα_def, one_mul, Matrix.cons_val_one,
        ← hγ_def, zero_mul, add_zero]
    · simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one, mul_apply_two, Matrix.of_apply,
        Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_fin_one, ← hβ_def, one_mul,
        Matrix.cons_val_one, ← hδ_def, zero_mul, add_zero]
    · simp only [Fin.mk_one, Fin.isValue, Fin.zero_eta, mul_apply_two, Matrix.of_apply,
        Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_fin_one, Matrix.cons_val_one,
        ← hα_def, ← hγ_def, one_mul]
      exact e10.symm
    · simp only [Fin.mk_one, Fin.isValue, mul_apply_two, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_zero, Matrix.cons_val_fin_one, Matrix.cons_val_one, ← hβ_def, ← hδ_def,
        one_mul]
      rw [eq_neg_iff_add_eq_zero]
      exact e11
  have hPQU : (!![1, β; 0, 1] : Matrix (Fin 2) (Fin 2) R) * !![α, β; γ * a, -1]
      = !![u, 0; γ * a, -1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [mul_apply_two, hu_def]
  have hfin : (!![u, 0; γ * a, -1] : Matrix (Fin 2) (Fin 2) R) * !![1, 0; γ * a, 1]
      = !![u, 0; 0, -1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [mul_apply_two]
  have hu : IsUnit u := by
    obtain ⟨M₀, hM₀⟩ : IsUnit (!![u, 0; 0, -1] : Matrix (Fin 2) (Fin 2) R) := by
      rw [← hfin, ← hPQU, ← hQU]
      exact ((hupp β).mul ((hlow w).mul U.isUnit)).mul (hlow (γ * a))
    refine ⟨⟨u, (↑M₀⁻¹ : Matrix (Fin 2) (Fin 2) R) 0 0, ?_, ?_⟩, rfl⟩
    · have h := congrArg (fun N : Matrix (Fin 2) (Fin 2) R => N 0 0) M₀.mul_inv
      rw [mul_apply_two] at h
      simpa [hM₀, Matrix.one_apply] using h
    · have h := congrArg (fun N : Matrix (Fin 2) (Fin 2) R => N 0 0) M₀.inv_mul
      rw [mul_apply_two] at h
      simpa [hM₀, Matrix.one_apply] using h
  -- substitute `α = u - βγa` into `αa = fα + 1`, using `fβ = 0`
  obtain ⟨u₀, hu₀⟩ := hu
  set v : R := (↑u₀⁻¹ : R) with hv_def
  have hvu : v * u = 1 := by rw [hv_def, ← hu₀]; exact u₀.inv_mul
  have huv : u * v = 1 := by rw [hv_def, ← hu₀]; exact u₀.mul_inv
  have hkey : u * a - β * (γ * a) * a = f * u + 1 := by
    calc u * a - β * (γ * a) * a = (u - β * (γ * a)) * a := by noncomm_ring
    _ = α * a := by rw [hu_def]; noncomm_ring
    _ = f * α + 1 := e00
    _ = f * u - f * β * (γ * a) + 1 := by rw [hu_def]; noncomm_ring
    _ = f * u + 1 := by rw [e01]; noncomm_ring
  refine ⟨v * f * u, v, v * (β * (γ * a)), ?_, ⟨u₀⁻¹, hv_def.symm⟩, ?_⟩
  · calc v * f * u * (v * f * u) = v * f * (u * v) * f * u := by noncomm_ring
    _ = v * (f * f) * u := by rw [huv]; noncomm_ring
    _ = v * f * u := by rw [hff.eq]
  · have h1 : a - v * f * u - v = v * (β * (γ * a)) * a := by
      calc a - v * f * u - v = v * u * a - v * (f * u + 1) := by rw [hvu]; noncomm_ring
      _ = v * u * a - v * (u * a - β * (γ * a) * a) := by rw [hkey]
      _ = v * (β * (γ * a)) * a := by noncomm_ring
    rw [h1]
    symm
    calc (1 - v * f * u) * (v * (β * (γ * a))) * a
        = v * (β * (γ * a)) * a - v * f * (u * v) * (β * (γ * a)) * a := by noncomm_ring
    _ = v * (β * (γ * a)) * a - v * (f * β) * (γ * a) * a := by rw [huv]; noncomm_ring
    _ = v * (β * (γ * a)) * a := by rw [e01]; noncomm_ring

/-- Šter's Definition 2.1, equivalence of (i) and (iii) — Proposition 2.2 of *Corner rings*. -/
theorem weaklyClean_iff_cleanDiag {a : R} : WeaklyClean a ↔ CleanDiag a :=
  ⟨CleanDiag.of_weaklyClean, WeaklyClean.of_cleanDiag⟩

/-- Transposition is a ring anti-isomorphism of `M₂(R)`, and it fixes `!![a, 0; 0, 0]`. Hence
Definition 2.1(iii) is manifestly left–right symmetric. This is the whole content of the
symmetry claim: *Corner rings* says only "Note that the above definition is left-right symmetric
after Proposition 2.2" (immediately after Definition 2.3), and *Weakly clean rings* Remark 2.4
says only "This follows from Definition 2.1 (iii)". -/
theorem CleanDiag.op {a : R} (h : CleanDiag a) : CleanDiag (MulOpposite.op a) := by
  obtain ⟨E, U, hE, hU, hEU⟩ := h
  set Θ := (RingEquiv.mopMatrix (m := Fin 2) (α := R)).symm with hΘ
  refine ⟨Θ (MulOpposite.op E), Θ (MulOpposite.op U), ?_, ?_, ?_⟩
  · exact (show IsIdempotentElem (MulOpposite.op E) from by
      rw [IsIdempotentElem, ← MulOpposite.op_mul, hE.eq]).map Θ
  · exact (IsUnit.op hU).map Θ
  · have hd : (!![MulOpposite.op a, 0; 0, 0] : Matrix (Fin 2) (Fin 2) Rᵐᵒᵖ)
        = Θ (MulOpposite.op !![a, 0; 0, 0]) := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [hΘ]
    rw [hd, hEU]; simp

/-- The weakly clean property is left–right symmetric: the note after Definition 2.3 of *Corner
rings*, restated as Remark 2.4 of *Weakly clean rings*. -/
theorem weaklyClean_op_iff {a : R} : WeaklyClean (op a) ↔ WeaklyClean a :=
  ⟨fun h => WeaklyClean.map (RingEquiv.opOp R).symm
      (WeaklyClean.of_cleanDiag (CleanDiag.op (CleanDiag.of_weaklyClean h))),
    fun h => WeaklyClean.of_cleanDiag (CleanDiag.op (CleanDiag.of_weaklyClean h))⟩

end P53

/-- DART's `PROP_000053`, "weakly clean": for every `a : R` there are a unit `u` and an idempotent
`e` with `a - e - u ∈ (1 - e) * R * a`. The membership in the left ideal-ish set `(1-e)Ra` is
spelled out as `∃ r, a - e - u = (1 - e) * r * a`. This is `P53.WeaklyClean`, and it matches
verbatim Definition 2.3 of J. Šter, *Corner rings of a clean ring need not be clean*, Comm. Algebra
40 (2012), 1595–1604 (= Definition 2.1(i) of J. Šter, *Weakly clean rings*, J. Algebra 401 (2014),
1–12).

**Handedness note.** DART records this property as `symmetric = true`, i.e. it asserts that the
above (left-handed) condition is equivalent to its mirror image `a - e - u ∈ a * R * (1 - e)`.
That is Šter's Remark 2.4 (2014), and it is *not* visible in the shape of the formula (unlike, say,
`P52`, where the defining formula uses only `+`). Šter's entire justification is that weak
cleanness is equivalent to Definition 2.1(iii) — `diag(a, 0)` is clean in `M₂(R)` — which is
manifestly transpose-symmetric, because transposition is a ring anti-isomorphism of `M₂(R)` fixing
`diag(a, 0)`. Formalized here as `P53.weaklyClean_iff_cleanDiag` (Proposition 2.2 of *Corner
rings*) plus `P53.CleanDiag.op` (transposition, via `RingEquiv.mopMatrix`), giving
`P53.weaklyClean_op_iff`.

Beware a second, different sense of "symmetric": Šter's Remark 2.4 (2014) also warns that `a`
weakly clean does *not* imply `1 - a` weakly clean, with a counterexample in Remark 4.7(ii) of that
paper. DART's flag is the left–right sense, which is the true one. -/
@[dart_property]
def P53 : SymmetricRingProperty where
  toPred R := ∀ a : R, ∃ e u r : R, IsIdempotentElem e ∧ IsUnit u ∧ a - e - u = (1 - e) * r * a
  well_defined {_R _S} _ _ φ h b :=
    φ.apply_symm_apply b ▸ P53.WeaklyClean.map φ (a := φ.symm b) (h (φ.symm b))
  symmetric {_R} _ h a := P53.weaklyClean_op_iff.mpr (h a.unop)

section

universe v w

/-- The `P53.well_defined` argument, restated heterogeneously (`P53.WeaklyClean.map` is already
universe-heterogeneous, so this is a verbatim copy). -/
theorem P53.transfer {R : Type*} {S : Type*} [Ring R] [Ring S] (φ : R ≃+* S)
    (h : ∀ a : R, ∃ e u r : R, IsIdempotentElem e ∧ IsUnit u ∧ a - e - u = (1 - e) * r * a) :
    ∀ a : S, ∃ e u r : S, IsIdempotentElem e ∧ IsUnit u ∧ a - e - u = (1 - e) * r * a := fun b =>
  φ.apply_symm_apply b ▸ P53.WeaklyClean.map φ (a := φ.symm b) (h (φ.symm b))

/-- `P53` (weakly clean) is invariant under `ULift`. -/
theorem P53.ulift_iff : RingPropertyULifts.{v, w} P53 P53 := fun {R : Type v} [Ring R] =>
  ⟨P53.transfer ULift.ringEquiv, P53.transfer ULift.ringEquiv.symm⟩

end

end DartLean
