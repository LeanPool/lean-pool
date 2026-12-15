/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperties.P63.Def
public import LeanPool.Dart.Proofs.Injectivity.Dieudonne
public import LeanPool.Dart.Proofs.RingProperties.P98.Def
public import LeanPool.Dart.Proofs.Socle.Socle

/-! # Chain rings

A **chain ring** (DART's `PROP_000076`, "uniserial ring", `P76`) is a ring whose one-sided ideals
are linearly ordered. Two independent groups of facts live here: idempotent/unit facts that need
no chain conditions at all, and two facts about *artinian* chain rings that the structure theory of
commutative serial rings needs.

## Idempotents and units, no finiteness needed

Shared toolkit for `T71` and `T414` (both prove a "uniserial" DART rule): every idempotent is
trivial (`Re` and `R(1-e)` are complementary left ideals, so comparability forces one of them to be
zero), and consequently a left-invertible element is already a unit. This is the analogue, for the
"chain of ideals" hypothesis, of the local-ring toolkit in
`DartLean/Slop/Radicals/LocalRingBasic.lean`. -/

@[expose] public section

namespace DartLean

universe u



section Idempotents

variable {Q : Type*} [Ring Q] {hchain : ∀ I J : Ideal Q, I ≤ J ∨ J ≤ I}
include hchain

/-- In a ring whose left ideals are linearly ordered, every idempotent is trivial. -/
theorem isIdempotentElem_eq_zero_or_one_of_chain {e : Q} (he : e * e = e) : e = 0 ∨ e = 1 := by
  rcases hchain (Ideal.span {e}) (Ideal.span {1 - e}) with hle | hle
  · left
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp
      (hle (Submodule.mem_span_singleton_self e))
    rw [smul_eq_mul] at hr
    calc e = e * e := he.symm
      _ = r * (1 - e) * e := by rw [hr]
      _ = 0 := by rw [mul_assoc, sub_mul, one_mul, he, sub_self, mul_zero]
  · right
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp
      (hle (Submodule.mem_span_singleton_self (1 - e)))
    rw [smul_eq_mul] at hr
    have h0 : (1 : Q) - e = 0 := by
      calc (1 : Q) - e = (1 - e) * (1 - e) := by
            rw [sub_mul, mul_sub, mul_sub, one_mul, mul_one, he, one_mul]; abel
        _ = r * e * (1 - e) := by rw [hr]
        _ = 0 := by rw [mul_assoc, mul_sub, mul_one, he, sub_self, mul_zero]
    rw [sub_eq_zero] at h0
    exact h0.symm

/-- In a nonzero ring whose left ideals are linearly ordered, a left-invertible element is a
unit. (`b * u` is idempotent, hence `0` or `1`; it cannot be `0`.) -/
theorem isUnit_of_mul_eq_one_of_chain [Nontrivial Q] {u b : Q} (hub : u * b = 1) : IsUnit b := by
  have hidem : (b * u) * (b * u) = b * u := by
    calc (b * u) * (b * u) = b * ((u * b) * u) := by noncomm_ring
      _ = b * u := by rw [hub, one_mul]
  rcases isIdempotentElem_eq_zero_or_one_of_chain (hchain := hchain) hidem with h0 | h1
  · exfalso
    have hb : b = 0 := by
      calc b = b * (u * b) := by rw [hub, mul_one]
        _ = (b * u) * b := (mul_assoc _ _ _).symm
        _ = 0 := by rw [h0, zero_mul]
    rw [hb, mul_zero] at hub
    exact zero_ne_one hub
  · exact ⟨⟨b, u, h1, hub⟩, rfl⟩

end Idempotents

/-! ## Artinian chain rings

This file records the two facts about *artinian* chain rings that the
structure theory of commutative serial rings needs:

* `isSimpleModule_socle_of_chain` — an artinian chain ring has a **simple socle**.  This is pure
  lattice theory: DCC produces an ideal minimal among the nonzero ones, comparability upgrades
  "minimal" to "minimum", and a minimum nonzero element of a bounded lattice is its unique atom,
  so the socle (the join of all atoms) *is* that atom.

* `exists_mul_ne_zero_of_notMem_of_chain` — a **commutative** artinian chain ring is a dual ring:
  `ann(ann(L)) = L` for every ideal `L`, stated elementwise.  This is the previous item fed into
  Dieudonné's length count (`Dieudonne.isLeftDualRing_of_isSimpleModule_socle`, Lam, *Lectures on
  Modules and Rings*, GTM 189, (16.1)–(16.2), pp. 422–423), whose only inputs are two-sided
  artinian-ness and simplicity of both socles — commutativity supplies the right-hand halves of
  both.

Together they say that a commutative artinian chain ring is quasi-Frobenius, which is the local
building block of `T269` (`LOG_000269`, commutative + artinian + serial ⟹ quasi-Frobenius): a
commutative serial ring is a finite product of chain rings, one for each idempotent in the serial
decomposition.
-/

variable {R : Type u} [Ring R]

/-- **An artinian chain ring has a simple socle.**

`hchain` is `P76.left R`, the hypothesis that the (left) ideals of `R` are linearly ordered.  By
DCC the nonempty set of nonzero ideals has a minimal member `M`, and comparability turns that into
a *minimum*: every nonzero ideal contains `M`.  Hence `M` is an atom, it is the only atom, and
`socle R`, being the join of the atoms, equals `M` — which is simple by
`isSimpleModule_iff_isAtom`. -/
theorem isSimpleModule_socle_of_chain [Nontrivial R] [IsArtinianRing R]
    (hchain : ∀ I J : Ideal R, I ≤ J ∨ J ≤ I) : IsSimpleModule R ↥(Ring.socle R) := by
  obtain ⟨M, hMne, hMmin⟩ :=
    IsArtinian.set_has_minimal (R := R) (M := R) {I : Ideal R | I ≠ ⊥} ⟨⊤, by simp⟩
  simp only [Set.mem_ofPred_eq] at hMne hMmin
  -- Minimal + comparable = minimum.
  have hmin : ∀ I : Ideal R, I ≠ ⊥ → M ≤ I := by
    intro I hI
    rcases hchain M I with h | h
    · exact h
    · rcases eq_or_lt_of_le h with rfl | hlt
      · exact le_rfl
      · exact absurd hlt (hMmin I hI)
  have hatom : IsAtom M := ⟨hMne, fun I hI => by
    by_contra h0
    exact absurd (hmin I h0) (not_le_of_gt hI)⟩
  have hsoc : Ring.socle R = M := by
    rw [socle_eq_sSup_atoms]
    refine le_antisymm (sSup_le ?_) (le_sSup hatom)
    intro p hp
    rcases eq_or_lt_of_le (hmin p hp.1) with h | h
    · exact h.ge
    · exact absurd (hp.2 M h) hMne
  rw [hsoc, isSimpleModule_iff_isAtom]
  exact hatom

/-- **A commutative artinian chain ring is a dual ring**, elementwise: if `b ∉ L` then some `c`
annihilates `L` but not `b` (i.e. `ann(ann(L)) ⊆ L`, the containment `⊇` being formal).

Both socles are simple (`isSimpleModule_socle_of_chain`, transported to `Sᵐᵒᵖ` by commutativity),
and both sides are artinian, so Dieudonné's length count
`Dieudonne.isLeftDualRing_of_isSimpleModule_socle` applies. -/
theorem exists_mul_ne_zero_of_notMem_of_chain {S : Type u} [CommRing S] [Nontrivial S]
    [IsArtinianRing S] (hchain : ∀ I J : Ideal S, I ≤ J ∨ J ≤ I)
    {L : Ideal S} {b : S} (hb : b ∉ L) : ∃ c : S, (∀ x ∈ L, x * c = 0) ∧ b * c ≠ 0 := by
  have hcomm : IsMulCommutative S := inferInstance
  have hS : IsSimpleModule S ↥(Ring.socle S) := isSimpleModule_socle_of_chain hchain
  have hSop : IsSimpleModule Sᵐᵒᵖ ↥(Ring.socle Sᵐᵒᵖ) := P98.right_of_isMulCommutative hcomm hS
  have hartop : IsArtinianRing Sᵐᵒᵖ :=
    P63.right_of_isMulCommutative hcomm (inferInstanceAs (IsArtinianRing S))
  have hdual := Dieudonne.isLeftDualRing_of_isSimpleModule_socle hS hSop L
  rw [← hdual] at hb
  simp only [mem_lAnn, not_forall] at hb
  obtain ⟨t, ht, hbt⟩ := hb
  exact ⟨t, fun x hx => mem_rAnn.mp ht x hx, hbt⟩

end DartLean
