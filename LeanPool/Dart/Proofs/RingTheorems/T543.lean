/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.RingProperties.P38.Def
public import LeanPool.Dart.Proofs.RingProperties.P175.Def

/-! # Database of Ring Theory logic entry 000543 -/

@[expose] public section

universe u

namespace DartLean

variable {R : Type u} [Ring R]

/-- In a commutative ring, an idempotent `f ≠ 1` lies in some prime ideal: `span {f}` is proper
(if `r * f = 1` then `f = r * f * f = r * f = 1`), hence contained in a maximal ideal. -/
theorem exists_isPrime_mem_of_isIdempotentElem {A : Type u} [CommRing A] {f : A}
    (hf : IsIdempotentElem f) (hf1 : f ≠ 1) : ∃ Q : Ideal A, Q.IsPrime ∧ f ∈ Q := by
  have hne : Ideal.span {f} ≠ ⊤ := by
    intro h
    have h1 : (1 : A) ∈ Ideal.span {f} := h ▸ Submodule.mem_top
    obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp h1
    have h2 : r * (f * f) = f := by rw [← mul_assoc, hr, one_mul]
    rw [hf.eq, hr] at h2
    exact hf1 h2.symm
  obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal _ hne
  exact ⟨M, hM.isPrime, hle (Ideal.mem_span_singleton_self f)⟩

/-- DART `LOG_000543`: *"ring is ?-ring `===>` ring is directly irreducible."*

`P175` (DART's "?-ring") and `P38` (directly irreducible: the only central idempotents are `0`
and `1`) are both `SymmetricRingProperty`s, DART side code `0` on both.

Mathematical content: only clause (2) of the "?-ring" definition is used — the existence of a
prime ideal `P` contained in *every* prime ideal.  Given an idempotent `e ∉ {0, 1}` of the
(commutative) ring `R`, both `e` and `1 - e` are idempotents `≠ 1`, so each lies in some prime:
`e ∈ Q₁`, `1 - e ∈ Q₂`.  Since `e * (1 - e) = 0 ∈ P` and `P` is prime, `e ∈ P` or `1 - e ∈ P`;
either way, as `P ≤ Q₁` and `P ≤ Q₂`, one of `Q₁`, `Q₂` contains both `e` and `1 - e`, hence
contains `1` — contradicting primality.  (Note `P ≠ ⊥` is not needed.)

The centrality hypothesis in `P38`'s predicate is discharged for free: a ?-ring is commutative. -/
@[dart_ring_theorem]
theorem T543 : P175 R → P38 R := by
  dsimp [P175, P38]
  rintro ⟨hcomm, -, ⟨P, -, hPprime, hPmin, -⟩, -⟩
  let _ : CommRing R := IsMulCommutative.instCommRing
  intro e he _
  by_contra hcon
  push Not at hcon
  obtain ⟨he0, he1⟩ := hcon
  have he' : IsIdempotentElem (1 - e) := he.one_sub
  have he1' : (1 : R) - e ≠ 1 := by
    intro h
    exact he0 (sub_eq_self.mp h)
  obtain ⟨Q₁, hQ₁, hmem₁⟩ := exists_isPrime_mem_of_isIdempotentElem he he1
  obtain ⟨Q₂, hQ₂, hmem₂⟩ := exists_isPrime_mem_of_isIdempotentElem he' he1'
  have hzero : e * (1 - e) ∈ P := by
    have : e * (1 - e) = 0 := by
      rw [mul_sub, mul_one, he.eq, sub_self]
    rw [this]
    exact P.zero_mem
  rcases hPprime.mem_or_mem hzero with h | h
  · exact hQ₂.ne_top (Ideal.eq_top_of_isUnit_mem _
      (by simpa using Q₂.add_mem (hPmin Q₂ hQ₂ h) hmem₂) isUnit_one)
  · exact hQ₁.ne_top (Ideal.eq_top_of_isUnit_mem _
      (by simpa using Q₁.add_mem hmem₁ (hPmin Q₁ hQ₁ h)) isUnit_one)

end DartLean
