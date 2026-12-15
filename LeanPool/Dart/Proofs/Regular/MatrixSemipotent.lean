/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.Radicals.MatrixJacobson
public import LeanPool.Dart.Proofs.ChainConditions.LocalIdempotents

/-! # Semipotence passes to matrix rings

A ring is **semipotent** (`IsSemipotentRing`, an `I₀`-ring; DART's `PROP_000048`) when every
principal left ideal `R x` with `x ∉ J(R)` contains a nonzero idempotent.  This file proves that
`Mₙ(R)` is semipotent as soon as `R` is (W. K. Nicholson, *Lifting idempotents and exchange
rings*, Trans. Amer. Math. Soc. **229** (1977), 269–278, where semipotence — like the exchange
property — is observed to be Morita invariant).

The proof is completely elementary, and short enough to spell out here.  If `X ∉ J(Mₙ(R))` then,
since `J(Mₙ(R)) = Mₙ(J(R))` (`ring_jacobson_matrix`), some entry `X i j` lies outside `J(R)`;
semipotence of `R` produces a nonzero idempotent `f = c · X i j`.  Put `d = f c` and

```
V = single j i d * X,   i.e.   V p q = if p = j then d * X i q else 0,
```

a matrix supported on the single row `j`, whose `(j, j)` entry is `d * X i j = f * (c * X i j) =
f * f = f`.  Being row-supported, `V² p q = V p j * V j q`, and `V p j = f` when `p = j`, so
`V² = V` because `f * (d * X i q) = f * f * c * X i q = d * X i q`.  Thus `V` is a nonzero
idempotent of the left ideal `Mₙ(R) · X`.

Combined with `idempotentsLiftModJacobson_of_isSemipotentRing` (Nicholson's lifting theorem) this
is what makes "semiperfect" pass to matrix rings: see `DartLean/Slop/RingProperties/P25/Meta.lean`.
-/

@[expose] public section

universe u

namespace DartLean



variable {R : Type u} [Ring R] {n : Type*} [Fintype n] [DecidableEq n]

/-- **Semipotence passes to matrix rings.**  See the module docstring for the construction of the
idempotent. -/
theorem isSemipotentRing_matrix (h : IsSemipotentRing R) :
    IsSemipotentRing (Matrix n n R) := by
  intro X hX
  rw [ring_jacobson_matrix, Ideal.mem_matrix] at hX
  push Not at hX
  obtain ⟨i, j, hij⟩ := hX
  obtain ⟨f, hf, hfmem, hf0⟩ := h (X i j) hij
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hfmem
  rw [smul_eq_mul] at hc
  set d : R := f * c with hd
  have hdX : d * X i j = f := by rw [hd, mul_assoc, hc, hf.eq]
  have hfd : ∀ q : n, f * (d * X i q) = d * X i q := by
    intro q
    rw [hd, ← mul_assoc, ← mul_assoc, hf.eq]
  set V : Matrix n n R := Matrix.single j i d * X with hV
  have hVrow : ∀ q : n, V j q = d * X i q := by
    intro q; simp [hV]
  have hVzero : ∀ p q : n, p ≠ j → V p q = 0 := by
    intro p q hp; simp [hV, hp]
  refine ⟨V, ?_, ?_, ?_⟩
  · change V * V = V
    ext p q
    rw [Matrix.mul_apply]
    by_cases hp : p = j
    · subst hp
      rw [Finset.sum_eq_single p]
      · rw [hVrow, hVrow, hdX, hfd]
      · intro b _ hb
        rw [hVzero b q hb, mul_zero]
      · intro hmem
        exact absurd (Finset.mem_univ p) hmem
    · rw [Finset.sum_eq_zero, hVzero p q hp]
      intro b _
      rw [hVzero p b hp, zero_mul]
  · exact Submodule.mem_span_singleton.mpr ⟨Matrix.single j i d, by rw [smul_eq_mul]⟩
  · intro h0
    have hjj : V j j = 0 := by rw [h0]; rfl
    rw [hVrow, hdX] at hjj
    exact hf0 hjj

end DartLean
