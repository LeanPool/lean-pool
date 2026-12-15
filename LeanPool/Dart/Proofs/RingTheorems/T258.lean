/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperties.P23.Def
public import LeanPool.Dart.RingProperties.P66.Def
public import LeanPool.Dart.RingProperties.P20.Def
public import LeanPool.Dart.RingProperties.P76.Def

/-! # Database of Ring Theory logic entry 000258 -/

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

/-- DART `LOG_000258`: a ring that is local, a principal ideal ring, and semiprimary is a
uniserial (chain) ring.

Stated, per this repo's left-handed convention, for the left-handed reading of each
one-sided property: `Ideal R` is `Submodule R R`, i.e. the lattice of *left* ideals, so
`P66.left`/`P76.left` are "left principal ideal ring" / "left uniserial", where DART states the
rule with "on the right" on both. (`P23` local and `P20` semiprimary are two-sided.)

**The semiprimary hypothesis is not needed.** The proof below only uses `local` + `principal
ideal ring`; in fact only the *Bezout* consequence of PIR is used (principality of `I ⊔ J`).
The classical statement is: a local left-Bezout ring is a left chain ring. Given left ideals
`I`, `J`, write `I ⊔ J = span {c}`. Then `c = i + j` with `i ∈ I`, `j ∈ J`, and since
`i, j ∈ span {c}` there are `x, y` with `i = x * c`, `j = y * c`, hence `(x + y) * c = c`, i.e.
`(1 - (x + y)) * c = 0`. Locality applied to `(1 - (x + y)) + (x + y) = 1` splits into two
cases: if `1 - (x + y)` is a unit then `c = 0` and `I ⊔ J = ⊥`, so both are `⊥`; otherwise
`x + y` is a unit, so (nonunits being closed under addition in a local ring) `x` or `y` is a
unit, and then `c = x⁻¹ * (x * c) = x⁻¹ * i ∈ I` (resp. `∈ J`), giving `I ⊔ J ≤ I` (resp.
`≤ J`), i.e. `J ≤ I` (resp. `I ≤ J`).

So DART's rule is true, and in fact true with a strictly weaker hypothesis set: `semiprimary`
is redundant here. -/
@[dart_ring_theorem]
theorem T258 : P23 R ∧ P66.left R ∧ P20 R → P76.left R := by
  dsimp [P23, P66, P20, P76, RingProperty.left]
  rintro ⟨hloc, hpir, -⟩ I J
  have : IsLocalRing R := hloc
  obtain ⟨c, hc⟩ := hpir.principal (I ⊔ J)
  have hspan : I ⊔ J = Ideal.span {c} := hc
  have hcmem : c ∈ I ⊔ J := by rw [hspan]; exact Ideal.mem_span_singleton_self c
  obtain ⟨i, hi, j, hj, hij⟩ := Submodule.mem_sup.mp hcmem
  obtain ⟨x, hx⟩ : ∃ x : R, x * c = i := by
    refine Ideal.mem_span_singleton'.mp ?_
    rw [← hspan]; exact Submodule.mem_sup_left hi
  obtain ⟨y, hy⟩ : ∃ y : R, y * c = j := by
    refine Ideal.mem_span_singleton'.mp ?_
    rw [← hspan]; exact Submodule.mem_sup_right hj
  have hfix : (x + y) * c = c := by rw [add_mul, hx, hy, hij]
  have hzero : (1 - (x + y)) * c = 0 := by rw [sub_mul, one_mul, hfix, sub_self]
  have hone : (1 - (x + y)) + (x + y) = 1 := by simp
  rcases IsLocalRing.isUnit_or_isUnit_of_add_one hone with hu | hu
  · -- `1 - (x + y)` is a unit, so `c = 0` and both ideals are `⊥`.
    obtain ⟨u, hu'⟩ := hu
    have hc0 : c = 0 := by
      have : (↑u⁻¹ : R) * ((1 - (x + y)) * c) = 0 := by rw [hzero, mul_zero]
      rwa [← mul_assoc, ← hu', Units.inv_mul, one_mul] at this
    have hbot : I ⊔ J = ⊥ := by rw [hspan, hc0]; simp
    exact Or.inl (le_trans (le_sup_left.trans hbot.le) bot_le)
  · rcases IsLocalRing.isUnit_or_isUnit_of_isUnit_add hu with hxu | hyu
    · -- `x` is a unit, so `c = x⁻¹ * i ∈ I`, hence `I ⊔ J ≤ I`.
      obtain ⟨u, rfl⟩ := hxu
      have hcI : c ∈ I := by
        have hcc : (↑u⁻¹ : R) * ((↑u : R) * c) = c := by
          rw [← mul_assoc, Units.inv_mul, one_mul]
        rw [← hcc, hx]
        exact I.mul_mem_left _ hi
      refine Or.inr ?_
      calc J ≤ I ⊔ J := le_sup_right
        _ = Ideal.span {c} := hspan
        _ ≤ I := Ideal.span_le.mpr (by simpa using hcI)
    · -- `y` is a unit, so `c = y⁻¹ * j ∈ J`, hence `I ⊔ J ≤ J`.
      obtain ⟨u, rfl⟩ := hyu
      have hcJ : c ∈ J := by
        have hcc : (↑u⁻¹ : R) * ((↑u : R) * c) = c := by
          rw [← mul_assoc, Units.inv_mul, one_mul]
        rw [← hcc, hy]
        exact J.mul_mem_left _ hj
      refine Or.inl ?_
      calc I ≤ I ⊔ J := le_sup_left
        _ = Ideal.span {c} := hspan
        _ ≤ J := Ideal.span_le.mpr (by simpa using hcJ)

end DartLean
