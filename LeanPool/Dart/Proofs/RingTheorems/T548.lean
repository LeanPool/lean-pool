/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.RingProperties.P46.Def
public import LeanPool.Dart.RingProperties.P1.Def
public import LeanPool.Dart.Proofs.Dimension.ClassicalKrullDimension

/-! # Database of Ring Theory logic entry 000548 -/

@[expose] public section

universe u

namespace DartLean

section Comm

variable {R : Type u} [CommRing R]

/-- `T548` over `[CommRing R]`, with Mathlib's `ringKrullDim`.

**Added hypothesis `[Nontrivial R]`.** The trivial ring is (vacuously) `π`-regular and
commutative, but `ringKrullDim` of the trivial ring is `⊥`, not `0`
(`ringKrullDim_eq_bot_of_subsingleton`), so the rule as literally stated is false there.

**Proof.** `ringKrullDim R ≤ 0` is `Ring.KrullDimLE 0 R`, i.e. every prime ideal `P` is maximal,
i.e. `R ⧸ P` is a field (`Ideal.Quotient.maximal_of_isField`). `R ⧸ P` is already a domain
(`Ideal.Quotient.isDomain`), so it only remains to invert a nonzero `a = mk r ≠ 0`: `π`-regularity
of `r` gives `x`, `n > 0` with `r ^ n * x * r ^ n = r ^ n` in `R`; pushing this through `mk`,
cancelling `a ^ n ≠ 0` (`R ⧸ P` is a domain) turns it into `(mk x) * a ^ n = 1`, and writing
`n = m + 1` gives `a * ((mk x) * a ^ m) = 1`, exhibiting `a` as a unit. `ringKrullDim R ≥ 0` is
`ringKrullDim_nonneg_of_nontrivial`. -/
theorem T548_comm [Nontrivial R] : (P46 R ∧ P1 R) → ringKrullDim R = 0 := by
  rintro ⟨hpi, -⟩
  refine le_antisymm ?_ (ringKrullDim_nonneg_of_nontrivial)
  refine Ring.krullDimLE_iff.mp (Ring.KrullDimLE.mk₀ fun P hP => ?_)
  have : P.IsPrime := hP
  have hdom : IsDomain (R ⧸ P) := Ideal.Quotient.isDomain P
  refine Ideal.Quotient.maximal_of_isField _ ⟨exists_pair_ne _, mul_comm, ?_⟩
  rintro a ha
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨x, n, hn, heq⟩ := hpi r
  have heq' : (Ideal.Quotient.mk P r) ^ n * Ideal.Quotient.mk P x *
      (Ideal.Quotient.mk P r) ^ n = (Ideal.Quotient.mk P r) ^ n := by
    have := congrArg (Ideal.Quotient.mk P) heq
    simpa using this
  have hbne : (Ideal.Quotient.mk P r) ^ n ≠ 0 := pow_ne_zero n ha
  have hcancel : Ideal.Quotient.mk P x * (Ideal.Quotient.mk P r) ^ n = 1 := by
    apply mul_left_cancel₀ hbne
    rw [mul_one, ← mul_assoc]
    exact heq'
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  refine ⟨Ideal.Quotient.mk P x * (Ideal.Quotient.mk P r) ^ m, ?_⟩
  rw [pow_succ, ← mul_assoc] at hcancel
  rw [mul_comm]
  exact hcancel

end Comm

section Ring

variable {R : Type u} [Ring R]

/-- DART `LOG_000548`: *"ring is $\pi$-regular AND ring is commutative `===>` has Krull
dimension (classical) 0."*

Stated over `[Ring R]` with `ringClassicalKrullDim`, DART's classical Krull dimension. The ring is
commutative by `P1`; there `ringClassicalKrullDim` is Mathlib's `ringKrullDim`
(`ringClassicalKrullDim_eq_ringKrullDim`), which reduces this to `T548_comm`. -/
@[dart_ring_theorem]
theorem T548 [Nontrivial R] : (P46 R ∧ P1 R) → ringClassicalKrullDim R = 0 := by
  rintro ⟨hpi, hcomm⟩
  let : CommRing R := @IsMulCommutative.instCommRing R _ hcomm
  exact (ringClassicalKrullDim_eq_ringKrullDim R).trans (T548_comm ⟨hpi, hcomm⟩)

end Ring

end DartLean
