/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperties.P10.Def
public import LeanPool.Dart.RingProperties.P40.Def
public import LeanPool.Dart.Proofs.RingProperties.P6.Def
public import LeanPool.Dart.Proofs.RingProperties.P48.Def
public import Mathlib.RingTheory.Nilpotent.Basic

/-! # `T100204` — a semiprimitive `I₀` ring is reduced iff it is Abelian

**Citation** (`T100204/CITE.yaml`): A. A. Tuganbaev, *Rings Close to Regular*, Kluwer (2002),
Remark 15.3(4), pp. 132–133 (Tuganbaev's "normal" ring = all idempotents central = Abelian).

**Strengthening.**  None: the statement is exactly the entry.  The forward direction
(reduced ⟹ Abelian, `P40_of_P10`) holds for every ring.

Proof of `←`: if `a ≠ 0` and `a² = 0`, the left ideal `R a` is not inside `J(R) = 0`, so by `I₀` it
contains an idempotent `e = r a ≠ 0`.  As `e` is central,
`e = e e = r (a e) = r (e a) = r r a² = 0`. -/

@[expose] public section

universe u

namespace DartLean



variable {R : Type u} [Ring R]

/-- A reduced ring is Abelian (all idempotents are central). -/
theorem P40_of_P10 (h : P10 R) : P40 R := by
  have : IsReduced R := h
  intro e he x
  have h1 : (1 - e) * e = 0 := by rw [sub_mul, one_mul, he.eq, sub_self]
  have h2 : e * (1 - e) = 0 := by rw [mul_sub, mul_one, he.eq, sub_self]
  have hy : e * x * (1 - e) = 0 := by
    refine IsReduced.eq_zero _ ⟨2, ?_⟩
    rw [pow_two, show e * x * (1 - e) * (e * x * (1 - e)) = e * x * ((1 - e) * e) * x * (1 - e) by
      simp only [mul_assoc], h1]
    simp
  have hz : (1 - e) * x * e = 0 := by
    refine IsReduced.eq_zero _ ⟨2, ?_⟩
    rw [pow_two, show (1 - e) * x * e * ((1 - e) * x * e) = (1 - e) * x * (e * (1 - e)) * x * e by
      simp only [mul_assoc], h2]
    simp
  have hy' : e * x = e * x * e := by
    rw [mul_sub, mul_one] at hy; exact sub_eq_zero.mp hy
  have hz' : x * e = e * x * e := by
    rw [sub_mul, sub_mul, one_mul] at hz; exact (sub_eq_zero.mp hz).trans (by rw [mul_assoc])
  rw [hy', hz']

/-- The reverse direction of `T100204`: a semiprimitive Abelian `I₀` ring is reduced. -/
theorem P10_of_P6_of_P48_of_P40 (h6 : P6 R) (h48 : P48 R) (h40 : P40 R) : P10 R := by
  refine (isReduced_iff_pow_one_lt 2 one_lt_two).mpr fun a ha => ?_
  by_contra ha0
  have hJ : Ring.jacobson R = ⊥ := h6
  have hnot : ¬ Ideal.span {a} ≤ Ring.jacobson R := by
    rw [hJ]
    exact fun h => ha0 ((Submodule.mem_bot R).mp (h (Ideal.subset_span rfl)))
  obtain ⟨e, heI, he, he0⟩ := h48 _ hnot
  obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp heI
  apply he0
  calc r * a = (r * a) * (r * a) := he.eq.symm
    _ = r * (a * (r * a)) := by simp only [mul_assoc]
    _ = r * ((r * a) * a) := by rw [h40 _ he a]
    _ = r * r * a ^ 2 := by simp only [pow_two, mul_assoc]
    _ = 0 := by rw [ha, mul_zero]

/-- **`T100204`**: for a semiprimitive `I₀` ring, reduced ↔ Abelian. -/
@[dart_ring_theorem]
theorem T100204 :
    P6 R ∧ P48 R ∧ P10 R ↔ P6 R ∧ P48 R ∧ P40 R :=
  and_congr_right_iff.mpr fun h6 => and_congr_right_iff.mpr fun h48 => ⟨P40_of_P10,
    P10_of_P6_of_P48_of_P40 h6 h48⟩

end DartLean
