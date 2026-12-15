/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.RingProperties.P39.Def
public import LeanPool.Dart.Proofs.RingProperties.P88.Def

/-! # Database of Ring Theory logic entry 000117 -/

@[expose] public section

universe u

namespace DartLean

namespace T117Aux

variable {R : Type u} [Ring R]

/-- A partial sum of a family of orthogonal idempotents absorbs the members it contains and
kills the ones it doesn't: `(∑ i ∈ range m, e i) * e j = e j` if `j < m`, and `= 0` otherwise. -/
theorem T117_sum_mul {e : ℕ → R} (he : OrthogonalIdempotents e) (m j : ℕ) :
    (∑ i ∈ Finset.range m, e i) * e j = if j < m then e j else 0 := by
  rw [Finset.sum_mul]
  have : ∀ i ∈ Finset.range m, e i * e j = if i = j then e j else 0 := by
    intro i _
    rcases eq_or_ne i j with rfl | h
    · rw [ite_eq_left rfl]; exact he.idem i
    · rw [ite_eq_right h]; exact he.ortho h
  rw [Finset.sum_congr rfl this, Finset.sum_ite_eq' (Finset.range m) j (fun _ => e j)]
  simp

end T117Aux

variable {R : Type u} [Ring R]

open T117Aux in
/-- The left half of DART `LOG_000117`: a ring with ACC on principal **left** ideals is
orthogonally finite.

Given nonzero orthogonal idempotents `e 0, e 1, …`, the partial sums
`f n = e 0 + ⋯ + e n` are idempotents with `f n * f (n+1) = f n`, so
`span {f n} ≤ span {f (n+1)}` as left ideals. The inclusion is strict: if
`f (n+1) = r * f n` then `e (n+1) = f (n+1) * e (n+1) = r * (f n * e (n+1)) = 0`,
contradicting `e (n+1) ≠ 0`. So `n ↦ span {f n}` is a strictly increasing chain of
principal left ideals, contradicting `WellFoundedGT`. -/
theorem T117_of_left (h : P88.left R) : P39 R := by
  dsimp [P88, P39] at h ⊢
  rintro ⟨e, he, hne⟩
  set f : ℕ → R := fun n => ∑ i ∈ Finset.range (n + 1), e i with hf
  -- the chain of principal left ideals
  set I : ℕ → {I : Ideal R // I.IsPrincipal} :=
    fun n => ⟨Ideal.span {f n}, ⟨f n, rfl⟩⟩ with hI
  have hstep : ∀ n, I n < I (n + 1) := by
    intro n
    rw [Subtype.mk_lt_mk]
    constructor
    · -- `span {f n} ≤ span {f (n+1)}` since `f n = f n * f (n+1)`
      have hfn : f n * f (n + 1) = f n := by
        simp only [hf]
        rw [Finset.mul_sum,
          Finset.sum_congr rfl (fun j _ => T117_sum_mul he (n + 1) j),
          Finset.sum_range_succ,
          Finset.sum_congr rfl (fun j hj => ite_eq_left (Finset.mem_range.mp hj))]
        simp
      rw [Submodule.span_singleton_le_iff_mem]
      exact Submodule.mem_span_singleton.mpr ⟨f n, by simpa [smul_eq_mul] using hfn⟩
    · -- the reverse inclusion would force `e (n+1) = 0`
      intro hle
      have hmem : f (n + 1) ∈ Ideal.span ({f n} : Set R) :=
        hle (Ideal.mem_span_singleton_self _)
      obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp hmem
      have hzero : f n * e (n + 1) = 0 := by
        simpa using T117_sum_mul he (n + 1) (n + 1)
      have hone : f (n + 1) * e (n + 1) = e (n + 1) := by
        simpa using T117_sum_mul he (n + 2) (n + 1)
      apply hne (n + 1)
      calc e (n + 1) = f (n + 1) * e (n + 1) := hone.symm
        _ = r * f n * e (n + 1) := by rw [← hr]; simp [smul_eq_mul]
        _ = r * (f n * e (n + 1)) := by rw [mul_assoc]
        _ = 0 := by rw [hzero, mul_zero]
  obtain ⟨m, hm, hmin⟩ :=
    (wellFounded_gt (α := {I : Ideal R // I.IsPrincipal})).has_min (Set.range I) ⟨I 0, 0, rfl⟩
  obtain ⟨n, rfl⟩ := hm
  exact hmin (I (n + 1)) ⟨n + 1, rfl⟩ (hstep n)

/-- DART `LOG_000117`: *"ring is ACC principal on the left or right ===> ring is orthogonally
finite."*

DART records the hypothesis with side code `4` ("on the left or right"), i.e. a genuine
*disjunction* of the two one-sided readings of `PROP_000088` (ACC on principal ideals).
`P88` is a plain `RingProperty` (left ACC principal ≠ right ACC principal in general), so the
hypothesis is spelled out as `P88.left R ∨ P88.right R`.

The conclusion `PROP_000039` (orthogonally finite) *is* symmetric — `P39 :
SymmetricRingProperty`, since orthogonality of idempotents is a two-sided condition — which is
what lets the disjunction collapse: the left branch is `T117_of_left`, the right branch is
`T117_of_left` at `Rᵐᵒᵖ` (`P88.right R` is by definition `P88.left Rᵐᵒᵖ`) transported back along
`SymmetricRingProperty.symmetric_iff`. -/
@[dart_ring_theorem]
theorem T117 : P88.left R ∨ P88.right R → P39 R := by
  rintro (h | h)
  · exact T117_of_left h
  · exact (SymmetricRingProperty.symmetric_iff R P39).mpr (T117_of_left (R := Rᵐᵒᵖ) h)

end DartLean
