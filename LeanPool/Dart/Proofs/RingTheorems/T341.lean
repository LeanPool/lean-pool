/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperties.P114.Def
public import LeanPool.Dart.Proofs.RingProperties.P124.Def
public import LeanPool.Dart.Proofs.RingProperties.P126.Def
public import Mathlib.Algebra.GCDMonoid.IntegrallyClosed

/-! # Database of Ring Theory logic entry 000341 -/

@[expose] public section

universe u

namespace DartLean

variable {R : Type u} [Ring R]

/-- In a commutative domain in which every element is *primal*, every irreducible element is
prime.  (This is the standard "Schreier ⟹ AP" step: if `p = b' * c'` with `b' ∣ b`, `c' ∣ c`,
irreducibility makes one of `b'`, `c'` a unit, so `p` is associated to the other one.) -/
theorem prime_of_irreducible_of_primal {A : Type u} [CommRing A]
    (hprimal : ∀ a b c : A, a ∣ b * c → ∃ b' c' : A, a = b' * c' ∧ b' ∣ b ∧ c' ∣ c)
    {p : A} (hp : Irreducible p) : Prime p := by
  refine ⟨hp.ne_zero, hp.not_isUnit, fun b c hdvd ↦ ?_⟩
  obtain ⟨b', c', heq, hb, hc⟩ := hprimal p b c hdvd
  rcases hp.isUnit_or_isUnit heq with hu | hu
  · refine Or.inr (Associated.dvd ?_ |>.trans hc)
    rw [heq, mul_comm]
    exact associated_mul_unit_left c' b' hu
  · refine Or.inl (Associated.dvd ?_ |>.trans hb)
    rw [heq]
    exact associated_mul_unit_left b' c' hu

/-- DART `LOG_000341`: *"ring is commutative AND ring is unique factorization domain `<==>`
ring is Schreier domain AND ring is atomic domain AND ring is commutative."*

All four properties (`P1` commutative, `P114` UFD, `P126` Schreier domain, `P124` atomic domain)
are `SymmetricRingProperty`s, DART side code `0` throughout, so no sidedness is involved.  This
is Cohn's characterization: *a domain is a UFD iff it is atomic and Schreier*.

**Forward.** A UFD is a GCD monoid (`UniqueFactorizationMonoid`'s `IsGCDMonoid` instance), hence
integrally closed (`GCDMonoid.toIsIntegrallyClosed`) and primal
(`exists_dvd_and_dvd_of_dvd_mul`), i.e. Schreier; and it is atomic — the exact-equality
factorization comes from `WfDvdMonoid.not_isUnit_iff_exists_factors_eq` (which
absorbs the unit into one irreducible factor), converted from a `Multiset` to `P124`'s `List`.

**Backward.** In a Schreier domain every irreducible is prime
(`prime_of_irreducible_of_primal`); atomicity then supplies, for each nonzero `a`, a
factorization into primes (the empty product for a unit), and
`UniqueFactorizationMonoid.of_exists_prime_factors` concludes.  The `IsIntegrallyClosed` half of
`P126` is not needed for this direction — it is implied by the conclusion. -/
@[dart_ring_theorem]
theorem T341 : P1 R ∧ P114 R ↔ P126 R ∧ P124 R ∧ P1 R := by
  dsimp [P1, P114, P124, P126, P127]
  constructor
  · rintro ⟨hcomm, hc2, hdom, hufm⟩
    let _ : CommRing R := IsMulCommutative.instCommRing
    have _ := hdom
    have _ := hufm
    refine ⟨⟨hcomm, ⟨hcomm, hdom, GCDMonoid.toIsIntegrallyClosed⟩, ?_⟩, ⟨hcomm, hdom, ?_⟩, hcomm⟩
    · intro a b c hdvd
      obtain ⟨d₁, d₂, h₁, h₂, rfl⟩ := exists_dvd_and_dvd_of_dvd_mul hdvd
      exact ⟨d₁, d₂, rfl, h₁, h₂⟩
    · intro a ha0 hau
      obtain ⟨f, hirr, hprod, -⟩ :=
        (WfDvdMonoid.not_isUnit_iff_exists_factors_eq a ha0).mp hau
      refine ⟨f.toList, fun b hb ↦ hirr b (Multiset.mem_toList.mp hb), ?_⟩
      rw [Multiset.prod_toList, hprod]
  · rintro ⟨⟨hc1, hc2, hprimal⟩, ⟨hcomm, hdom, hatomic⟩, hc3⟩
    let _ : CommRing R := IsMulCommutative.instCommRing
    have _ := hdom
    refine ⟨hcomm, hcomm, hdom, ?_⟩
    refine UniqueFactorizationMonoid.of_exists_prime_factors fun a ha0 ↦ ?_
    by_cases hau : IsUnit a
    · exact ⟨0, by simp, by rw [Multiset.prod_zero]; exact (associated_one_iff_isUnit.mpr hau).symm⟩
    · obtain ⟨f, hirr, hprod⟩ := hatomic a ha0 hau
      refine ⟨(f : Multiset R), fun b hb ↦
        prime_of_irreducible_of_primal hprimal (hirr b (by simpa using hb)), ?_⟩
      rw [Multiset.prod_coe, hprod]
      exact Associated.refl a

end DartLean
