/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperties.P24.Def
public import LeanPool.Dart.Proofs.RingProperties.P39.Def
public import LeanPool.Dart.Proofs.RingTheorems.T117

/-! # Database of Ring Theory logic entry 000593 -/

@[expose] public section

universe u

namespace DartLean

namespace T593Aux

/-- An Artinian ring is orthogonally finite.

Given nonzero orthogonal idempotents `e 0, e 1, …`, the partial sums `f n = e 0 + ⋯ + e (n-1)`
give a *descending* chain of principal left ideals `span {1 - f n}`: the inclusion
`span {1 - f (n+1)} ≤ span {1 - f n}` holds because `(1 - f (n+1)) * (1 - f n) = 1 - f (n+1)`,
and it is strict because `(1 - f n) * e n = e n` while `x * (1 - f (n+1)) * e n = 0` for every
`x`. This contradicts `WellFoundedLT (Ideal S)`. -/
theorem false_of_orthogonalIdempotents {S : Type u} [Ring S] [IsArtinianRing S]
    {e : ℕ → S} (he : OrthogonalIdempotents e) (hne : ∀ n, e n ≠ 0) : False := by
  obtain ⟨f, hfdef⟩ : ∃ f : ℕ → S, ∀ n, f n = ∑ i ∈ Finset.range n, e i := ⟨_, fun _ => rfl⟩
  have hfe : ∀ m j, f m * e j = if j < m then e j else 0 := by
    intro m j; rw [hfdef]; exact T117Aux.T117_sum_mul he m j
  have hff : ∀ n, f (n + 1) * f n = f n := by
    intro n
    conv_lhs => rw [hfdef n]
    rw [Finset.mul_sum, hfdef n]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [hfe (n + 1) j, ite_eq_left (Nat.lt_succ_of_lt (Finset.mem_range.mp hj))]
  set I : ℕ → Ideal S := fun n => Ideal.span {1 - f n} with hI
  have hstep : ∀ n, I (n + 1) < I n := by
    intro n
    refine ⟨?_, ?_⟩
    · simp only [hI]
      rw [Submodule.span_singleton_le_iff_mem]
      refine Submodule.mem_span_singleton.mpr ⟨1 - f (n + 1), ?_⟩
      have key : (1 - f (n + 1)) * (1 - f n) = 1 - f (n + 1) := by
        calc (1 - f (n + 1)) * (1 - f n)
            = 1 - f n - f (n + 1) + f (n + 1) * f n := by noncomm_ring
          _ = 1 - f (n + 1) := by rw [hff n]; abel
      simpa [smul_eq_mul] using key
    · intro hle
      have hmem : (1 - f n) ∈ Ideal.span ({1 - f (n + 1)} : Set S) := by
        have := hle (Ideal.mem_span_singleton_self (1 - f n))
        simpa [hI] using this
      obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp hmem
      have h0 : (1 - f (n + 1)) * e n = 0 := by
        rw [sub_mul, one_mul, hfe (n + 1) n, ite_eq_left (Nat.lt_succ_self n)]; abel
      have h1 : (1 - f n) * e n = e n := by
        rw [sub_mul, one_mul, hfe n n, ite_eq_right (lt_irrefl n)]; abel
      refine hne n ?_
      calc e n = (1 - f n) * e n := h1.symm
        _ = r * (1 - f (n + 1)) * e n := by rw [← hr]; simp [smul_eq_mul]
        _ = r * ((1 - f (n + 1)) * e n) := mul_assoc _ _ _
        _ = 0 := by rw [h0, mul_zero]
  obtain ⟨m, hm, hmin⟩ :=
    (wellFounded_lt (α := Ideal S)).has_min
      (Set.range I) ⟨I 0, 0, rfl⟩
  obtain ⟨n, rfl⟩ := hm
  exact hmin (I (n + 1)) ⟨n + 1, rfl⟩ (hstep n)

/-- An idempotent lying in the Jacobson radical is zero: `1 - e` is a unit and `e * (1 - e) = 0`. -/
theorem eq_zero_of_idempotent_mem_jacobson {R : Type u} [Ring R] {a : R}
    (ha : IsIdempotentElem a) (hmem : a ∈ Ring.jacobson R) : a = 0 := by
  have hu : IsUnit (1 + -a) := by
    simpa using TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left.mp (neg_mem hmem) 1
  have hz : a * (1 + -a) = 0 := by
    have h := ha.eq
    rw [mul_add, mul_one, mul_neg, h]; abel
  exact hu.mul_left_eq_zero.mp hz

end T593Aux

variable {R : Type u} [Ring R]

/-- DART `LOG_000593`: *"ring is semilocal `===>` ring is orthogonally finite."*

Both `P24` (semilocal, `IsArtinianRing (R ⧸ J(R))`) and `P39` (orthogonally finite) are
`SymmetricRingProperty`s, so there is no sidedness bookkeeping.

**Proof.** Let `e : ℕ → R` be orthogonal idempotents, all nonzero. Their images under
`π : R → R ⧸ J(R)` are again orthogonal idempotents (`OrthogonalIdempotents.map`), and they are
still nonzero: an idempotent lying in the Jacobson radical is `0`, because `1 - a` is then a unit
while `a * (1 - a) = 0`. So the Artinian ring `R ⧸ J(R)` would carry an infinite family of nonzero
orthogonal idempotents, which is impossible: the principal left ideals `span {1 - (e₀ + ⋯ + eₙ₋₁)}`
form a strictly descending chain. -/
@[dart_ring_theorem]
theorem T593 : P24 R → P39 R := by
  dsimp [P24, P39]
  intro h
  have : IsArtinianRing (R ⧸ Ring.jacobson R) := h
  rintro ⟨e, he, hne⟩
  let π : R →+* R ⧸ Ring.jacobson R := Ideal.Quotient.mk _
  have he' : OrthogonalIdempotents (π ∘ e) := he.map (f := π)
  have hne' : ∀ n, (π ∘ e) n ≠ 0 := by
    intro n hn
    refine hne n (T593Aux.eq_zero_of_idempotent_mem_jacobson (he.idem n) ?_)
    exact (Ideal.Quotient.eq_zero_iff_mem).mp hn
  exact T593Aux.false_of_orthogonalIdempotents he' hne'

end DartLean
