/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperties.P1.Def
public import LeanPool.Dart.RingProperties.P23.Def
public import LeanPool.Dart.Proofs.RingProperties.P46.Def
public import LeanPool.Dart.Proofs.RingProperties.P150.Def
public import TauCeti.RingTheory.Henselian.Basic
public import TauCeti.RingTheory.Henselian.Radical

/-! # Database of Ring Theory logic entry 000395 -/

@[expose] public section

universe u

namespace DartLean

variable {R : Type u} [Ring R]

/-- DART `LOG_000395`: *"ring is π-regular AND ring is commutative AND ring is local
`===>` ring is Henselian local."*

All four properties are `SymmetricRingProperty`s, so no sidedness is involved.

**Proof.** The two hypotheses combine to say that the maximal ideal of `R` is *nil*: if
`a ∈ m` then π-regularity gives `x` and `n > 0` with `aⁿ x aⁿ = aⁿ`, i.e.
`aⁿ (1 - x aⁿ) = 0`; since `a ∈ m` we have `x aⁿ ∈ m = nonunits R`, so `1 - x aⁿ` is a unit
and `aⁿ = 0`.

A local ring with nil maximal ideal is Henselian: the maximal ideal is then the radical of `⊥`,
the pair `(R, ⊥)` is Henselian (`⊥`-adic completeness), and Henselianity passes to the radical
(`Ideal.henselianRing_radical`, Stacks 09XJ).  A local ring Henselian at its maximal ideal is a
Henselian local ring (`TauCeti.HenselianRing.henselianLocalRing`).

Note that `R` itself need *not* be `m`-adically complete here (a nil ideal need not be
nilpotent), which is why the argument goes through the radical rather than completeness at `m`. -/
@[dart_ring_theorem]
theorem T395 : P46 R ∧ P1 R ∧ P23 R → P150 R := by
  dsimp [P46, P1, P23, P150]
  rintro ⟨hpi, hcomm, hloc⟩
  let _ : CommRing R := IsMulCommutative.instCommRing
  let _ := hloc
  refine ⟨hcomm, ?_⟩
  -- Every element of the maximal ideal is nilpotent.
  have hnil : ∀ a : R, a ∈ IsLocalRing.maximalIdeal R → IsNilpotent a := by
    intro a ha
    obtain ⟨x, n, hn, hx⟩ := hpi a
    refine ⟨n, ?_⟩
    have h0 : a ^ n * (1 - x * a ^ n) = 0 := by
      rw [mul_sub, mul_one, ← mul_assoc, hx, sub_self]
    have hmem : x * a ^ n ∈ IsLocalRing.maximalIdeal R :=
      Ideal.mul_mem_left _ _ (Ideal.pow_mem_of_mem _ ha n hn)
    have hu : IsUnit (1 - x * a ^ n) :=
      IsLocalRing.isUnit_one_sub_self_of_mem_nonunits _
        (IsLocalRing.mem_maximalIdeal _ |>.mp hmem)
    exact hu.mul_left_eq_zero.mp h0
  have hrad : (⊥ : Ideal R).radical = IsLocalRing.maximalIdeal R := by
    refine le_antisymm ?_ fun a ha ↦ ?_
    · exact (IsLocalRing.maximalIdeal.isMaximal R).isPrime.radical_le_iff.mpr bot_le
    · obtain ⟨n, hn⟩ := hnil a ha
      exact ⟨n, by simp [hn]⟩
  have : HenselianRing R (IsLocalRing.maximalIdeal R) := hrad ▸ inferInstance
  exact TauCeti.HenselianRing.henselianLocalRing R

end DartLean
