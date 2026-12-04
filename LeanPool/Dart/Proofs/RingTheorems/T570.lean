/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.RingProperties.P156.Def
public import LeanPool.Dart.RingProperties.P41.Def

/-! # Database of Ring Theory logic entry 000570 -/

@[expose] public section

universe u

namespace DartLean

open Polynomial

variable {R : Type u} [Ring R]

/-- DART `LOG_000570`: *"ring is McCoy on the right ===> ring is Dedekind finite."*

**Handedness.** DART tags the hypothesis `PROP_000156` (McCoy) with side code `3` ("on the
right"), and marks it `symmetric: false`. Per this repo's convention we do *not* flip to
`Rᵐᵒᵖ` to match DART's stated side: we state the theorem for `P156.left R`, generically in `R`,
so DART's right-handed instance for a concrete ring `S` is this theorem applied at `R := Sᵐᵒᵖ`
(`P156.right S` is by definition `P156.left Sᵐᵒᵖ`), and the conclusion transports back because
`P41` (Dedekind finite) is a `SymmetricRingProperty`.

The sides of "McCoy" are easy to swap.
`P156`'s `Def.lean` was corrected to follow Nielsen, *Semi-commutativity and the McCoy
condition*, J. Algebra 298 (2006) 134–141: **right** McCoy is `f * C r = 0` (the coefficients of
`f` have a common nonzero right annihilator), so the **left**-handed sentence carried by
`P156.left` is `C r * g = 0` — the coefficients of `g` have a common nonzero *left* annihilator.
The proof below is the genuine left-handed argument, not the right-handed one relabelled.

**Proof.** Suppose `x * y = 1` but `a := 1 - y * x ≠ 0`. Then `x * a = 0`, `a * y = 0`,
`a * a = a`, and `a * x ≠ 0` (since `(a * x) * y = a ≠ 0`). The pair

  `G = C a + C (-(a * x * x)) * X`,  `F = C y + C (a * x) * X`

consists of nonzero polynomials with `G * F = 0`: the coefficients are `a * y = 0`,
`a * (a * x) - (a * x * x) * y = a * x - a * x = 0`, and
`(a * x * x) * (a * x) = a * x * (x * a) * x = 0` using `x * a = 0`. Left McCoy applied to
`G * F = 0` returns `r ≠ 0` with `C r * F = 0`, i.e. `r * y = 0` and `r * (a * x) = 0`. Expanding
`a = 1 - y * x` in the second gives `r * x = r * y * x * x = 0`, whence
`r = r * (x * y) = (r * x) * y = 0` — a contradiction. So `a = 0`, i.e. `y * x = 1`.

The argument uses no
commutativity, no chain condition, no nontriviality (the trivial ring is Dedekind
finite and the argument never divides by that case, since `y * a ≠ 0` is derived from
`a ≠ 0`). -/
@[dart_ring_theorem]
theorem T570 : P156.left R → P41 R := by
  dsimp [P156, P41]
  intro hMcCoy
  refine ⟨fun {x y} hxy ↦ ?_⟩
  by_contra hne
  set a : R := 1 - y * x with ha
  have ha0 : a ≠ 0 := by
    intro h
    rw [ha, sub_eq_zero] at h
    exact hne h.symm
  have hxa : x * a = 0 := by
    rw [ha, mul_sub, mul_one, ← mul_assoc, hxy, one_mul, sub_self]
  have hay : a * y = 0 := by
    rw [ha, sub_mul, one_mul, mul_assoc, hxy, mul_one, sub_self]
  have haa : a * a = a := by
    nth_rewrite 2 [ha]
    rw [mul_sub, mul_one, ← mul_assoc, hay, zero_mul, sub_zero]
  -- `a * x ≠ 0`, since `(a * x) * y = a ≠ 0`.
  have hu0 : a * x ≠ 0 := by
    intro h
    refine ha0 ?_
    calc a = a * (x * y) := by rw [hxy, mul_one]
      _ = a * x * y := (mul_assoc _ _ _).symm
      _ = 0 := by rw [h, zero_mul]
  -- The two witnessing polynomials.
  have hG : (C a + C (-(a * x * x)) * X : R[X]) ≠ 0 := by
    intro h
    exact ha0 (by simpa using congrArg (fun p : R[X] ↦ p.coeff 0) h)
  have hF : (C y + C (a * x) * X : R[X]) ≠ 0 := by
    intro h
    exact hu0 (by simpa using congrArg (fun p : R[X] ↦ p.coeff 1) h)
  have e1 : a * (a * x) + -(a * x * x) * y = 0 := by
    rw [← mul_assoc, haa, neg_mul, mul_assoc, hxy, mul_one, add_neg_cancel]
  have e2 : -(a * x * x) * (a * x) = 0 := by
    rw [neg_mul, mul_assoc (a * x) x (a * x), ← mul_assoc x a x, hxa, zero_mul, mul_zero,
      neg_zero]
  have hGF : (C a + C (-(a * x * x)) * X : R[X]) * (C y + C (a * x) * X) = 0 := by
    have key : (C a + C (-(a * x * x)) * X : R[X]) * (C y + C (a * x) * X)
        = C (a * y) + C (a * (a * x) + -(a * x * x) * y) * X
          + C (-(a * x * x) * (a * x)) * X ^ 2 := by
      simp only [add_mul, mul_add, mul_assoc, X_mul, map_add, map_mul, sq, add_assoc,
        add_left_comm]
    rw [key, hay, e1, e2]
    simp
  obtain ⟨r, hr0, hrF⟩ := hMcCoy _ _ hG hF hGF
  -- `C r * F = 0` says `r * y = 0` and `r * (a * x) = 0`.
  have h0 : r * y = 0 := by
    simpa using congrArg (fun p : R[X] ↦ p.coeff 0) hrF
  have h1 : r * (a * x) = 0 := by
    simpa using congrArg (fun p : R[X] ↦ p.coeff 1) hrF
  -- `r * (a * x) = r * x - r * y * (x * x)`, and `r * y = 0`, so `r * x = 0`.
  have hrx : r * x = 0 := by
    have hexp : r * (a * x) = r * x - r * y * (x * x) := by
      rw [ha, sub_mul, one_mul, mul_sub]
      simp only [mul_assoc]
    rw [hexp, h0, zero_mul, sub_zero] at h1
    exact h1
  refine hr0 ?_
  calc r = r * (x * y) := by rw [hxy, mul_one]
    _ = r * x * y := (mul_assoc _ _ _).symm
    _ = 0 := by rw [hrx, zero_mul]

end DartLean
