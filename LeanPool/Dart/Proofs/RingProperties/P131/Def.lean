/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperty
public import Mathlib.Order.RelSeries
public import Mathlib.RingTheory.Spectrum.Prime.RingHom
public import LeanPool.Dart.RingProperties.P111.Def -- `isMulCommutative_ulift_iff`

/-! # Database of Ring Theory property 000131 -/

@[expose] public section

namespace DartLean

universe u

/-- `IsSaturatedChain p q s` says that `s` is a *saturated chain from `p` to `q`*: a strictly
increasing finite chain starting at `p`, ending at `q`, in which every step is a covering
relation, i.e. no element can be inserted between two consecutive terms.

This is the "maximal chain from `p` to `q`" of the classical definition of a catenary ring
(Stacks 00NH, Wikipedia "catenary ring"); finiteness of the chain is automatic because
`LTSeries` is finite by construction. -/
def IsSaturatedChain {α : Type*} [Preorder α] (p q : α) (s : LTSeries α) : Prop :=
  s.head = p ∧ s.last = q ∧ ∀ i : Fin s.length, s i.castSucc ⋖ s i.succ

/-- Saturated chains transport along an order isomorphism. -/
theorem IsSaturatedChain.map {α β : Type*} [Preorder α] [Preorder β] (e : α ≃o β) {p q : α}
    {s : LTSeries α} (h : IsSaturatedChain p q s) :
    IsSaturatedChain (e p) (e q) (s.map e e.strictMono) :=
  ⟨congrArg e h.1, congrArg e h.2.1, fun i => (apply_covBy_apply_iff e).2 (h.2.2 i)⟩

/-- **Catenary**, phrased on an arbitrary preorder: between any two comparable elements there is
a saturated chain, and all saturated chains between the same pair have the same length.

This is `PROP_000131` (see `P131` below).  Equivalently (splicing saturated chains between
consecutive terms of a given chain): for every pair `p ≤ q` there is an `n` — **depending on `p`
    and `q`** — such that
every chain from `p` to `q` can be refined to a saturated chain from `p` to `q` of length `n`.

The two conjuncts are independent: the second alone is Stacks 00NH, which is *vacuous* for a
pair admitting no finite saturated chain, whereas the "can be refined to a maximal chain"
wording used by DART (and by Wikipedia, "…are contained in maximal strictly increasing chains
from `p` to `q` of the same (finite) length") asserts that such a chain exists.  The distinction
is invisible for Noetherian rings — every prime has finite height, so saturated chains between
comparable primes always exist — but it is visible in DART's own data: `RING_000088`
(`ℝ[x₁, x₂, x₃, …]`) is recorded as *not* catenary, and it fails only the existence conjunct
(no finite saturated chain runs from `(0)` to `(x₁, x₂, …)`).

On every partial order this is equivalent to Stacks' Definition 10.105.1 (00NI), "strict chains
between two elements have bounded length and saturated chains have equal lengths" (TauCeti's
`Order.IsCatenary`): `isCatenaryOrder_iff_isCatenary` in `Slop/TauCetiBridge/Catenary.lean`. -/
def IsCatenaryOrder (α : Type*) [Preorder α] : Prop :=
  (∀ p q : α, p ≤ q → ∃ s : LTSeries α, IsSaturatedChain p q s) ∧
    ∀ (p q : α) (s t : LTSeries α), IsSaturatedChain p q s → IsSaturatedChain p q t →
      s.length = t.length

/-- `IsCatenaryOrder` depends only on the order structure, so it transfers along an order
isomorphism. -/
theorem IsCatenaryOrder.of_orderIso {α β : Type*} [Preorder α] [Preorder β] (e : α ≃o β)
    (h : IsCatenaryOrder α) : IsCatenaryOrder β := by
  obtain ⟨hexists, hlen⟩ := h
  constructor
  · -- Pull the pair back along `e`, take a saturated chain there, push it forward.
    intro p q hpq
    obtain ⟨s, hs⟩ := hexists (e.symm p) (e.symm q) (e.symm.le_iff_le.2 hpq)
    exact ⟨s.map e e.strictMono, by simpa using hs.map e⟩
  · -- Push both chains back along `e.symm` and compare there.
    intro p q s t hs ht
    have hs' := hs.map e.symm
    have ht' := ht.map e.symm
    exact hlen _ _ _ _ hs' ht'

/-- `PROP_000131` — **catenary**: for every pair of primes `p ⊆ q` of `R`, every chain of primes
from `p` to `q` refines to a saturated chain from `p` to `q`, and all such saturated chains have
the same length (`IsCatenaryOrder (PrimeSpectrum R)`).

This is DART's wording read literally: *"for all prime ideals `p ⊆ q`, there exists an `n` such
that any chain of prime ideals between `p` and `q` can be refined to a maximal chain of prime ideals
from `p` to `q` with length `n`"*. A maximal chain from `p` to `q` is a saturated chain, so the
condition says that saturated chains from `p` to `q` exist and all have the same length.

DART marks this property `commutative_only`, so commutativity is wrapped existentially over the
ambient `Ring R` via `IsMulCommutative.instCommRing`, and the property is symmetric via
`SymmetricRingProperty.ofCommRingProperty`. -/
@[dart_property]
def P131 : SymmetricRingProperty := .ofCommRingProperty
  (fun R ↦ IsCatenaryOrder (PrimeSpectrum R))
  (fun φ hcat ↦ IsCatenaryOrder.of_orderIso (PrimeSpectrum.comapEquiv φ) hcat)

section

universe v w

theorem P131.ulift_iff : RingPropertyULifts.{v, w} P131 P131 := fun {R : Type v} [Ring R] => by
  constructor
  · rintro ⟨hcomm, hcat⟩
    let _ : CommRing (ULift.{w} R) := IsMulCommutative.instCommRing
    have hcommR : IsMulCommutative R := isMulCommutative_ulift_iff.mp hcomm
    let _ : CommRing R := IsMulCommutative.instCommRing
    exact ⟨hcommR, IsCatenaryOrder.of_orderIso (PrimeSpectrum.comapEquiv ULift.ringEquiv) hcat⟩
  · rintro ⟨hcomm, hcat⟩
    let _ : CommRing R := IsMulCommutative.instCommRing
    have hcommU : IsMulCommutative (ULift.{w} R) := isMulCommutative_ulift_iff.mpr hcomm
    let _ : CommRing (ULift.{w} R) := IsMulCommutative.instCommRing
    exact ⟨hcommU,
      IsCatenaryOrder.of_orderIso (PrimeSpectrum.comapEquiv ULift.ringEquiv.symm) hcat⟩

end

end DartLean
