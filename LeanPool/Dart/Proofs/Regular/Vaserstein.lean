/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.Regular.StableRange
public import LeanPool.Dart.RingProperties.P42.Def

public import Mathlib.LinearAlgebra.Matrix.Reindex

/-! # Stable range 1 ⟹ stably finite

This file closes DART's `LOG_000135` (`RingTheorems/T135`), *stable range 1 ⟹ stably finite*.

Everything lives in the namespace `DartLean.Vaserstein` so that it cannot collide with the
shared helper modules.

## What is actually needed

The textbook route is Vaserstein's Morita invariance of the stable rank
(`sr(Mₙ(R)) = ⌈(sr(R) − 1)/n⌉ + 1`, L. N. Vaserstein, *Stable rank of rings and dimensionality of
topological spaces*, Funct. Anal. Appl. **5** (1971), Thm. 3), which for `sr(R) = 1` gives
`sr(Mₙ(R)) = 1` and hence, by `isDedekindFiniteMonoid_of_isStableRange1`, Dedekind finiteness of
every `Mₙ(R)`.

That is **more than stable finiteness needs**. Dedekind finiteness of `Mₙ(R)` follows from
`sr(R) = 1` by a direct induction on `n`, which is what this file does. Write a matrix over
`ι ⊕ κ` in `2 × 2` block form. If `A * B = 1` then the `(1,1)` block of the product says
`a * p + r * q = 1`, i.e. the first block column `(p, q)` of `B` is unimodular *over the corner
ring `Matrix ι ι R`*. One application of stable range 1 in `Matrix ι ι R` makes `p + (y * r) * q`
a unit, so two explicit invertible block matrices

```
E = [1 s]     F = [  u⁻¹   0]        (s = y * r,  u = p + s * q)
    [0 1]         [-q u⁻¹  1]
```

turn `B` into `(F * E) * B = [1 w']` — no row-by-row elementary reduction and no induction
                              `[0 D']`
is needed for this step. Replacing `(A, B)` by `(A * (F * E)⁻¹, (F * E) * B)` preserves
`A * B = 1` and `B * A = 1`, and for a `B` of that shape a two-line block computation reduces
`B * A = 1` to `D' * C' = 1`, which is the inductive hypothesis for the smaller index type `κ`.

Taking `ι := Fin 1` (whose matrix ring is `R`) and `κ := Fin n` and transporting along
`Fin (n + 1) ≃ Fin 1 ⊕ Fin n` gives `Mₙ(R)` Dedekind finite for every `n`, i.e.
`IsStablyFiniteRing R`.

## Main results

* `Vaserstein.mul_eq_one_comm_sum` — the block induction step.
* `Vaserstein.isStablyFiniteRing_of_isStableRange1` — `IsStableRange1 R → IsStablyFiniteRing R`.
-/

@[expose] public section

namespace DartLean

namespace Vaserstein



universe u

variable {R : Type u} [Ring R]

open Matrix

/-- The identity matrix over a sum index type, in block form. -/
theorem one_eq_fromBlocks {ι κ : Type*} [DecidableEq ι] [DecidableEq κ] :
    (1 : Matrix (ι ⊕ κ) (ι ⊕ κ) R) = fromBlocks 1 0 0 1 :=
  fromBlocks_one.symm

/-- `1 × 1` matrices over `R` form a ring isomorphic to `R`. -/
def finOneMatrixRingEquiv (R : Type u) [Ring R] : Matrix (Fin 1) (Fin 1) R ≃+* R where
  toFun M := M 0 0
  invFun x := Matrix.of fun _ _ ↦ x
  left_inv M := by ext i j; fin_cases i; fin_cases j; rfl
  right_inv _ := rfl
  map_mul' M N := by simp [Matrix.mul_apply]
  map_add' _ _ := rfl

/-- Dedekind finiteness of a matrix ring only depends on the index type up to equivalence. -/
theorem mul_eq_one_comm_of_equiv {ι ι' : Type*} [Fintype ι] [DecidableEq ι] [Fintype ι']
    [DecidableEq ι'] (e : ι ≃ ι')
    (h : ∀ A B : Matrix ι' ι' R, A * B = 1 → B * A = 1)
    (A B : Matrix ι ι R) (hAB : A * B = 1) : B * A = 1 := by
  set f := Matrix.reindexRingEquiv R e with hf
  have h1 : f A * f B = 1 := by rw [← map_mul, hAB, map_one]
  have h2 : f (B * A) = f 1 := by rw [map_mul, map_one]; exact h _ _ h1
  exact f.injective h2

/-- The induction step, for a `B` whose first block column has already been reduced to `(1, 0)`. -/
theorem mul_eq_one_comm_of_fromBlocks_one {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] (h₂ : ∀ A B : Matrix κ κ R, A * B = 1 → B * A = 1)
    (a : Matrix ι ι R) (r : Matrix ι κ R) (c : Matrix κ ι R) (C : Matrix κ κ R)
    (w : Matrix ι κ R) (D : Matrix κ κ R)
    (h : fromBlocks a r c C * fromBlocks (1 : Matrix ι ι R) w (0 : Matrix κ ι R) D = 1) :
    fromBlocks (1 : Matrix ι ι R) w (0 : Matrix κ ι R) D * fromBlocks a r c C = 1 := by
  rw [fromBlocks_multiply, one_eq_fromBlocks, fromBlocks_inj] at h
  obtain ⟨h11, h12, h21, h22⟩ := h
  simp only [Matrix.mul_one, Matrix.mul_zero, add_zero] at h11 h21
  subst h11
  subst h21
  simp only [Matrix.one_mul, Matrix.zero_mul, zero_add] at h12 h22
  -- `h12 : w + r * D = 0`, `h22 : C * D = 1`
  have hDC : D * C = 1 := h₂ C D h22
  have hw : w = -(r * D) := eq_neg_of_add_eq_zero_left h12
  have hrw : r + w * C = 0 := by
    rw [hw, Matrix.neg_mul, Matrix.mul_assoc, hDC, Matrix.mul_one, add_neg_cancel]
  rw [fromBlocks_multiply, one_eq_fromBlocks, fromBlocks_inj]
  refine ⟨by simp, ?_, by simp, ?_⟩
  · simpa using hrw
  · simpa using hDC

/-- **The block induction step.** If the corner ring `Matrix ι ι R` has stable range 1 and matrix
rings over `κ` are Dedekind finite, then matrix rings over `ι ⊕ κ` are Dedekind finite. -/
theorem mul_eq_one_comm_sum {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] (h₁ : IsStableRange1 (Matrix ι ι R))
    (h₂ : ∀ A B : Matrix κ κ R, A * B = 1 → B * A = 1)
    (A B : Matrix (ι ⊕ κ) (ι ⊕ κ) R) (hAB : A * B = 1) : B * A = 1 := by
  obtain ⟨a, r, c, C, rfl⟩ : ∃ a r c C, A = fromBlocks a r c C :=
    ⟨_, _, _, _, (fromBlocks_toBlocks A).symm⟩
  obtain ⟨p, w, q, D, rfl⟩ : ∃ p w q D, B = fromBlocks p w q D :=
    ⟨_, _, _, _, (fromBlocks_toBlocks B).symm⟩
  -- the first block column of `B` is unimodular over the corner ring `Matrix ι ι R`
  have h11 : a * p + r * q = 1 := by
    have h := hAB
    rw [fromBlocks_multiply, one_eq_fromBlocks, fromBlocks_inj] at h
    exact h.1
  obtain ⟨y, hy⟩ := h₁ p (r * q) a h11
  obtain ⟨s, hs⟩ : ∃ s : Matrix ι κ R, s = y * r := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ u : Matrix ι ι R, u = p + s * q := ⟨_, rfl⟩
  have hUnit : IsUnit u := by rw [hu, hs, Matrix.mul_assoc]; exact hy
  obtain ⟨U, hU⟩ := hUnit
  obtain ⟨v, hv⟩ : ∃ v : Matrix ι ι R, v = ((U⁻¹ : (Matrix ι ι R)ˣ) : Matrix ι ι R) := ⟨_, rfl⟩
  have huv : u * v = 1 := by rw [hv, ← hU]; exact U.mul_inv
  have hvu : v * u = 1 := by rw [hv, ← hU]; exact U.inv_mul
  -- the two elementary block matrices and their inverses
  obtain ⟨E, hE⟩ : ∃ E : Matrix (ι ⊕ κ) (ι ⊕ κ) R, E = fromBlocks 1 s 0 1 := ⟨_, rfl⟩
  obtain ⟨E', hE'⟩ : ∃ E' : Matrix (ι ⊕ κ) (ι ⊕ κ) R, E' = fromBlocks 1 (-s) 0 1 := ⟨_, rfl⟩
  obtain ⟨F, hF⟩ : ∃ F : Matrix (ι ⊕ κ) (ι ⊕ κ) R, F = fromBlocks v 0 (-(q * v)) 1 := ⟨_, rfl⟩
  obtain ⟨F', hF'⟩ : ∃ F' : Matrix (ι ⊕ κ) (ι ⊕ κ) R, F' = fromBlocks u 0 q 1 := ⟨_, rfl⟩
  have hEE' : E * E' = 1 := by
    rw [hE, hE', fromBlocks_multiply, one_eq_fromBlocks, fromBlocks_inj]
    refine ⟨by simp, by simp, by simp, by simp⟩
  have hE'E : E' * E = 1 := by
    rw [hE, hE', fromBlocks_multiply, one_eq_fromBlocks, fromBlocks_inj]
    refine ⟨by simp, by simp, by simp, by simp⟩
  have hFF' : F * F' = 1 := by
    rw [hF, hF', fromBlocks_multiply, one_eq_fromBlocks, fromBlocks_inj]
    refine ⟨by simpa using hvu, by simp, ?_, by simp⟩
    rw [Matrix.neg_mul, Matrix.mul_assoc, hvu, Matrix.mul_one, Matrix.one_mul, neg_add_cancel]
  have hF'F : F' * F = 1 := by
    rw [hF, hF', fromBlocks_multiply, one_eq_fromBlocks, fromBlocks_inj]
    refine ⟨by simpa using huv, by simp, ?_, by simp⟩
    simp
  -- the reducing matrix `P` and its inverse `Q`
  obtain ⟨P, hP⟩ : ∃ P : Matrix (ι ⊕ κ) (ι ⊕ κ) R, P = F * E := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q : Matrix (ι ⊕ κ) (ι ⊕ κ) R, Q = E' * F' := ⟨_, rfl⟩
  have hPQ : P * Q = 1 := by
    rw [hP, hQ, mul_assoc, ← mul_assoc E E' F', hEE', one_mul, hFF']
  have hQP : Q * P = 1 := by
    rw [hP, hQ, mul_assoc, ← mul_assoc F' F E, hF'F, one_mul, hE'E]
  -- `P * B` has first block column `(1, 0)`
  have hEB : E * fromBlocks p w q D = fromBlocks u (w + s * D) q D := by
    rw [hE, fromBlocks_multiply, fromBlocks_inj]
    refine ⟨by simp [hu], by simp, by simp, by simp⟩
  have hPB : P * fromBlocks p w q D
      = fromBlocks 1 (v * (w + s * D)) 0 (-(q * v) * (w + s * D) + D) := by
    rw [hP, mul_assoc, hEB, hF, fromBlocks_multiply, fromBlocks_inj]
    refine ⟨by simpa using hvu, by simp, ?_, by simp⟩
    rw [Matrix.neg_mul, Matrix.mul_assoc, hvu, Matrix.mul_one, Matrix.one_mul, neg_add_cancel]
  obtain ⟨a', r', c', C', hA'⟩ :
      ∃ a' r' c' C', fromBlocks a r c C * Q = fromBlocks a' r' c' C' :=
    ⟨_, _, _, _, (fromBlocks_toBlocks _).symm⟩
  have hstep : (fromBlocks a r c C * Q) * (P * fromBlocks p w q D) = 1 := by
    rw [mul_assoc, ← mul_assoc Q P, hQP, one_mul]
    exact hAB
  have key : (P * fromBlocks p w q D) * (fromBlocks a r c C * Q) = 1 := by
    rw [hA', hPB]
    refine mul_eq_one_comm_of_fromBlocks_one h₂ a' r' c' C' _ _ ?_
    rw [← hA', ← hPB]
    exact hstep
  calc fromBlocks p w q D * fromBlocks a r c C
      = (Q * P) * fromBlocks p w q D * (fromBlocks a r c C * (Q * P)) := by
        rw [hQP, one_mul, mul_one]
    _ = Q * ((P * fromBlocks p w q D) * (fromBlocks a r c C * Q)) * P := by
        simp only [mul_assoc]
    _ = 1 := by rw [key, mul_one, hQP]

/-- **Stable range 1 implies that every `Mₙ(R)` is Dedekind finite.** -/
theorem mul_eq_one_comm_fin (h : IsStableRange1 R) :
    ∀ (n : ℕ) (A B : Matrix (Fin n) (Fin n) R), A * B = 1 → B * A = 1 := by
  intro n
  induction n with
  | zero => intro A B _; ext i j; exact i.elim0
  | succ n ih =>
    have h₁ : IsStableRange1 (Matrix (Fin 1) (Fin 1) R) :=
      h.of_ringEquiv (finOneMatrixRingEquiv R).symm
    have key : ∀ A B : Matrix (Fin 1 ⊕ Fin n) (Fin 1 ⊕ Fin n) R, A * B = 1 → B * A = 1 :=
      fun A B hAB ↦ mul_eq_one_comm_sum h₁ ih A B hAB
    exact fun A B hAB ↦
      mul_eq_one_comm_of_equiv ((finCongr (Nat.add_comm n 1)).trans finSumFinEquiv.symm)
        key A B hAB

/-- **A ring of stable range 1 is stably finite.**

DART `LOG_000135`. This is the Dedekind-finiteness half of Vaserstein's Morita invariance of the
stable rank, proved here directly by induction on the size of the matrices; see the module
docstring. -/
theorem isStablyFiniteRing_of_isStableRange1 (h : IsStableRange1 R) : IsStablyFiniteRing R where
  isDedekindFiniteMonoid n := ⟨fun {A B} hAB ↦ mul_eq_one_comm_fin h n A B hAB⟩

end Vaserstein

/-- **`PROP_000013` ("unit regular") implies `PROP_000042` ("stably finite").**  Unit regular
rings have stable range one (`isStableRange1_of_isUnitRegular`, Fuchs/Kaplansky) and stable range
one implies stable finiteness (`Vaserstein.isStablyFiniteRing_of_isStableRange1`).

This is the step behind the closing sentence of Goodearl, *Von Neumann Regular Rings*, Example
5.12 — "In particular, all `Mₙ(R)` are directly finite" — where `R` is a subring of a
unit-regular ring, stable finiteness passing to subrings by
`IsStablyFiniteRing.of_injective`. -/
theorem P42_of_P13 {R : Type*} [Ring R] (h : P13 R) : P42 R :=
  Vaserstein.isStablyFiniteRing_of_isStableRange1 (isStableRange1_of_isUnitRegular h)

end DartLean
