/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperties.P3.Def
public import LeanPool.Dart.RingProperties.P10.Def
public import LeanPool.Dart.Proofs.RingProperties.P33.Def
public import Mathlib.RingTheory.Nilpotent.Basic

/-! # Database of Ring Theory logic entry 000573 -/

@[expose] public section

universe u

namespace DartLean

variable {R : Type u} [Ring R]

/-- DART `LOG_000573`: *"ring is simple AND ring is NOT reduced `===>` ring is NOT NI ring."*

All three properties are `SymmetricRingProperty`s, so no sidedness is involved.

**Proof.** `P33` says exactly that the set `N` of nilpotent elements is closed under addition and
under left/right multiplication by arbitrary ring elements; together with `0 ∈ N` and
`-a = (-1) * a` that makes `N` a two-sided ideal (`TwoSidedIdeal.mk'`). `P3`'s `IsSimpleRing R`
gives `Nontrivial R` and forces every two-sided ideal to be `⊥` or `⊤`. Since `R` is not reduced,
`N` contains a nonzero element, so `N ≠ ⊥`, so `N = ⊤` and `1` is nilpotent — but `1 ^ n = 1 ≠ 0`
in a nontrivial ring. Hence `N` cannot be an ideal, i.e. `R` is not NI.

Note the contrapositive is the more familiar statement "simple + NI ⟹ reduced".

`IsSimpleRing` already implies `Nontrivial R`, since the zero ring is not simple. -/
@[dart_ring_theorem]
theorem T573 : P3 R ∧ ¬ P10 R → ¬ P33 R := by
  dsimp [P3, P10, P33]
  rintro ⟨hsimple, hnotred⟩ ⟨hadd, hleft, hright⟩
  -- `R` is not reduced: pick a nonzero nilpotent element.
  obtain ⟨x, hxnil, hx0⟩ : ∃ x : R, IsNilpotent x ∧ x ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hnotred ⟨fun x hx => hc x hx⟩
  -- The nilpotent elements form a two-sided ideal.
  let N : TwoSidedIdeal R :=
    TwoSidedIdeal.mk' {a : R | IsNilpotent a} IsNilpotent.zero
      (fun {a b} ha hb => hadd a b ha hb)
      (fun {a} ha => by simpa [neg_one_mul] using hleft a (-1) ha)
      (fun {a b} hb => hleft b a hb)
      (fun {a b} ha => hright a b ha)
  have hxN : x ∈ N := by simpa [N] using hxnil
  have hone : IsNilpotent (1 : R) := by
    have := IsSimpleRing.one_mem_of_ne_zero_mem N hx0 hxN
    simpa [N] using this
  obtain ⟨n, hn⟩ := hone
  rw [one_pow] at hn
  exact one_ne_zero hn

end DartLean
