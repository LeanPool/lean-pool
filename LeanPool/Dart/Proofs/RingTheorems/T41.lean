/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.RingProperties.P12.Def
public import LeanPool.Dart.Proofs.RingProperties.P14.Def
public import LeanPool.Dart.Proofs.RingProperties.P104.Def

/-! # Database of Ring Theory logic entry 000041 -/

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

/-- DART's `LOG_000041` (an equivalence, `variety = 1`, cited to `CITE_000003`, Theorem 3.30):

> ring is strongly regular ↔ ring is distributive **on the right** AND ring is von Neumann regular

Raw rule: `hyps = ring_deduced("has", 0, 12)`,
`concs = ring_deduced("has", 3, 104) AND ring_deduced("has", 0, 14)`, i.e. side `0`
(non-chiral) on `PROP_000012` and `PROP_000014` and side `3` (right) on `PROP_000104`.
The rule is recorded with `symmetric = false` — but only because DART's `PROP_000104`
("distributive") is itself a one-sided property, so its left/right mirror is a *different*
`ring_deduced` fact, not because the mathematics is handed.

Following this repo's left-handed convention we state the distributivity conjunct left-handedly,
as `P104.left R` (`Ideal R = Submodule R R` is the lattice of **left** ideals). Nothing is
lost: `P12` and `P14` are `SymmetricRingProperty`s, so instantiating this theorem at `Rᵐᵒᵖ`
gives back DART's literal right-handed statement `P12 R ↔ P104.right R ∧ P14 R`. In
particular the theorem also shows that, for a von Neumann regular ring, the left-ideal
lattice is distributive iff the right-ideal lattice is (both are equivalent to strong
regularity), which is why DART's asymmetric bookkeeping is harmless here.

The two directions are:

* `→` a strongly regular ring is *abelian* regular (idempotents are central in a reduced
  ring), so for `a ∈ I ⊓ (J ⊔ K)` the central idempotent `e = x * a` with `a = a * x * a`
  satisfies `R * e = R * a ⊆ I` and `e * a = a`, whence `a = e * b + e * c` splits `a`
  inside `(I ⊓ J) ⊔ (I ⊓ K)`;
* `←` if `a * a = 0` and `a = a * x * a`, then `e = x * a` and `f = e + a` are idempotents
  generating the same left ideal (`e * f = e`, `f * e = f`), so `R(1 - e) ⊓ Re = ⊥` and
  `Re ⊔ R(1 - f) = ⊤`; distributivity forces `R(1 - e) ≤ R(1 - f)`, i.e. uniqueness of
  lattice complements, and multiplying `1 - e = r * (1 - f)` on the right by `f` yields
  `a = 0`. Hence the ring is reduced. -/
@[dart_ring_theorem]
theorem T41 : P12 R ↔ P104.left R ∧ P14 R := by
  dsimp [P12, P104, P14]
  refine ⟨fun ⟨hreg, hred⟩ ↦ ⟨?_, hreg⟩, fun ⟨hdist, hreg⟩ ↦ ⟨hreg, ?_⟩⟩
  · -- strongly regular → the lattice of (left) ideals is distributive
    have := hred
    intro I J K
    refine le_antisymm ?_ (sup_le (inf_le_inf_left I le_sup_left)
      (inf_le_inf_left I le_sup_right))
    rintro a ⟨haI, haJK⟩
    obtain ⟨b, hbJ, c, hcK, rfl⟩ := Submodule.mem_sup.mp haJK
    obtain ⟨x, hx⟩ := hreg (b + c)
    set a := b + c with ha
    set e := x * a with hedef
    have hae : a * e = a := by rw [hedef, ← mul_assoc]; exact hx.symm
    have he : e * e = e := by
      rw [hedef, mul_assoc, ← mul_assoc a x a, ← hx]
    have hcen : ∀ r : R, e * r = r * e := IsIdempotentElem.mul_comm_of_isReduced he
    have hea : e * a = a := by rw [hcen, hae]
    have hmemI : ∀ r : R, e * r ∈ I := fun r => by
      rw [hcen, hedef, ← mul_assoc]
      exact I.mul_mem_left _ haI
    refine Submodule.mem_sup.mpr ⟨e * b, ⟨hmemI b, J.mul_mem_left _ hbJ⟩,
      e * c, ⟨hmemI c, K.mul_mem_left _ hcK⟩, ?_⟩
    rw [← mul_add, ← ha, hea]
  · -- distributive + von Neumann regular → reduced
    refine (isReduced_iff_pow_one_lt 2 one_lt_two).2 fun a ha ↦ ?_
    rw [pow_two] at ha
    obtain ⟨x, hx⟩ := hreg a
    set e := x * a with hedef
    have hae : a * e = a := by rw [hedef, ← mul_assoc]; exact hx.symm
    have he : e * e = e := by rw [hedef, mul_assoc, ← mul_assoc a x a, ← hx]
    have hea : e * a = 0 := by rw [hedef, mul_assoc, ha, mul_zero]
    set f := e + a with hfdef
    have hef : e * f = e := by rw [hfdef, mul_add, he, hea, add_zero]
    have hfe : f * e = f := by rw [hfdef, add_mul, he, hae]
    set I : Ideal R := Ideal.span {1 - e} with hI
    set J : Ideal R := Ideal.span {e} with hJ
    set K : Ideal R := Ideal.span {1 - f} with hK
    have hfJ : f ∈ J := by
      rw [hJ, Ideal.mem_span_singleton']
      exact ⟨f, hfe⟩
    have hJK : J ⊔ K = ⊤ := by
      rw [Ideal.eq_top_iff_one]
      have h1 : (1 : R) = f + (1 - f) := by abel
      rw [h1]
      exact Submodule.add_mem_sup hfJ (Ideal.subset_span rfl)
    have hIJ : I ⊓ J = ⊥ := by
      refine le_antisymm (fun z hz => ?_) bot_le
      have hzI : z ∈ I := hz.1
      have hzJ : z ∈ J := hz.2
      rw [hI, Ideal.mem_span_singleton'] at hzI
      rw [hJ, Ideal.mem_span_singleton'] at hzJ
      obtain ⟨r, hr⟩ := hzI
      obtain ⟨s, hs⟩ := hzJ
      have h1 : z * e = 0 := by
        rw [← hr, mul_assoc, sub_mul, one_mul, he, sub_self, mul_zero]
      have h2 : z * e = z := by rw [← hs, mul_assoc, he]
      have hz0 : z = 0 := by rw [← h2, h1]
      simp [hz0]
    have hd := hdist I J K
    rw [hJK, hIJ, inf_top_eq, bot_sup_eq] at hd
    have hIK : I ≤ K := hd.le.trans inf_le_right
    have hmem : (1 : R) - e ∈ K := hIK (Ideal.subset_span rfl)
    rw [hK, Ideal.mem_span_singleton'] at hmem
    obtain ⟨r, hr⟩ := hmem
    have h1 : ((1 : R) - e) * f = a := by
      rw [sub_mul, one_mul, hef, hfdef]; abel
    have haf : a * f = a := by rw [hfdef, mul_add, hae, ha, add_zero]
    have hff : f * f = f := by
      conv_lhs => rw [hfdef]
      rw [add_mul, hef, haf, ← hfdef]
    have h2 : ((1 : R) - e) * f = 0 := by
      rw [← hr, mul_assoc, sub_mul, one_mul, hff, sub_self, mul_zero]
    rw [← h1, h2]

end DartLean
