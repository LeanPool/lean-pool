/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperties.P1.Def
public import LeanPool.Dart.RingProperties.P23.Def
public import LeanPool.Dart.Proofs.RingProperties.P25.Def
public import LeanPool.Dart.Proofs.RingProperties.P38.Def

/-! # Database of Ring Theory logic entry 000228 -/

@[expose] public section

universe u

namespace DartLean

namespace T228

variable {R : Type u} [Ring R]

/-- The interesting content of `LOG_000228`: a **nonzero** commutative, directly irreducible,
semiperfect ring is local. -/
theorem isLocalRing_of [Nontrivial R] (h : P1 R ∧ P38 R ∧ P25 R) : IsLocalRing R := by
  dsimp [P1, P38, P25, P24, P25.LiftRad] at h
  obtain ⟨hcomm, hidem, hart, hlift⟩ := h
  let _ : CommRing R := @IsMulCommutative.instCommRing R _ hcomm
  have : IsArtinianRing (R ⧸ Ring.jacobson R) := hart
  have hss : IsSemisimpleRing (R ⧸ Ring.jacobson R) :=
    IsArtinianRing.isSemisimpleRing_iff_jacobson.mpr (Ring.jacobson_quotient_jacobson R)
  have : Nontrivial (R ⧸ Ring.jacobson R) := by
    refine ⟨⟨0, 1, fun hc => ?_⟩⟩
    have h1 : (1 : R) ∈ Ring.jacobson R := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_one, ← hc]
    have hu := (mem_jacobson_iff_isUnit.mp h1) 1 (-1)
    simp only [one_mul, mul_neg_one] at hu
    rw [show (1 : R) + -1 = 0 by ring] at hu
    exact not_isUnit_zero hu
  -- Idempotents of `R ⧸ J(R)` are trivial: lift them (`LiftRad`) and apply direct
  -- irreducibility (in a commutative ring every idempotent is central).
  have hIdemA : ∀ e : R ⧸ Ring.jacobson R, IsIdempotentElem e → e = 0 ∨ e = 1 := by
    intro e he
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective e
    obtain ⟨f, hf, hfx⟩ := hlift x he
    rcases hidem f hf (fun y => mul_comm f y) with h0 | h1
    · exact Or.inl (by rw [← hfx, h0, map_zero])
    · exact Or.inr (by rw [← hfx, h1, map_one])
  -- Every maximal ideal of `R ⧸ J(R)` is `⊥`, because semisimplicity makes it a direct
  -- summand and the corresponding idempotent must be `0` or `1`.
  obtain ⟨m, hm⟩ := Ideal.exists_maximal (R ⧸ Ring.jacobson R)
  have hmbot : m = ⊥ := by
    obtain ⟨K, hK⟩ := exists_isCompl m
    have h1 : (1 : R ⧸ Ring.jacobson R) ∈ m ⊔ K := by
      rw [hK.sup_eq_top]; trivial
    rw [Submodule.mem_sup] at h1
    obtain ⟨a, ha, b, hb, hab⟩ := h1
    have hab0 : a * b = 0 := by
      have hmem : a * b ∈ m ⊓ K :=
        ⟨Ideal.mul_mem_right b m ha, Ideal.mul_mem_left K a hb⟩
      rw [hK.inf_eq_bot] at hmem
      simpa using hmem
    have hidem_a : IsIdempotentElem a := by
      have h2 : a * (a + b) = a := by rw [hab, mul_one]
      rw [mul_add, hab0, add_zero] at h2
      exact h2
    rcases hIdemA a hidem_a with h0 | h1'
    · -- `a = 0`, so `1 = b ∈ K`, so `K = ⊤` and `m = m ⊓ K = ⊥`.
      have hKtop : K = ⊤ := by
        rw [Ideal.eq_top_iff_one]
        rw [h0, zero_add] at hab
        exact hab ▸ hb
      have := hK.inf_eq_bot
      rw [hKtop, inf_top_eq] at this
      exact this
    · -- `a = 1 ∈ m` contradicts `m ≠ ⊤`.
      exact absurd (Ideal.eq_top_iff_one m |>.mpr (h1' ▸ ha)) hm.ne_top
  -- Hence every nonzero element of `R ⧸ J(R)` is a unit.
  have hfield : ∀ y : R ⧸ Ring.jacobson R, y ≠ 0 → IsUnit y := by
    intro y hy
    have hlt : m < Ideal.span {y} := by
      rw [hmbot]
      refine lt_of_le_of_ne bot_le fun hcon => hy ?_
      have : y ∈ (⊥ : Ideal (R ⧸ Ring.jacobson R)) := hcon ▸ Ideal.subset_span rfl
      simpa using this
    have hspan : Ideal.span {y} = ⊤ := hm.out.2 _ hlt
    rw [Ideal.eq_top_iff_one, Ideal.mem_span_singleton'] at hspan
    obtain ⟨c, hc⟩ := hspan
    exact isUnit_iff_exists_inv.mpr ⟨c, by rw [mul_comm]; exact hc⟩
  -- Lift units through `J(R)`.
  have hliftUnit : ∀ x : R, IsUnit (Ideal.Quotient.mk (Ring.jacobson R) x) → IsUnit x := by
    intro x hx
    obtain ⟨y, hy⟩ := isUnit_iff_exists_inv.mp hx
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
    have hmem : x * y - 1 ∈ Ring.jacobson R := by
      rw [← Ideal.Quotient.eq_zero_iff_mem]
      simp only [map_sub, map_mul, map_one]
      rw [hy, sub_self]
    have := (mem_jacobson_iff_isUnit.mp hmem) 1 1
    simp only [one_mul, mul_one] at this
    rw [show (1 : R) + (x * y - 1) = x * y by ring] at this
    exact isUnit_of_mul_isUnit_left this
  refine IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun x => ?_
  by_cases hx : Ideal.Quotient.mk (Ring.jacobson R) x = 0
  · right
    rw [Ideal.Quotient.eq_zero_iff_mem] at hx
    have hneg : -x ∈ Ring.jacobson R := neg_mem hx
    have := (mem_jacobson_iff_isUnit.mp hneg) 1 1
    simpa [sub_eq_add_neg] using this
  · exact Or.inl (hliftUnit x (hfield _ hx))

end T228

variable {R : Type u} [Ring R]

/-- DART `LOG_000228`: "ring is commutative AND ring is directly irreducible AND ring is
semiperfect ===> ring is local".

**This rule is false as literally stated**, because of the zero ring: `R = 0` is commutative,
its only central idempotent is `0 = 1` (so it is "directly irreducible" in DART's sense — see
`PROP_000038`, "the only central idempotents are `0` and `1`"), and it is semiperfect
(`0 ⧸ J(0) = 0` is Artinian and idempotents lift trivially).  But `0` is not local: DART's own
`PROP_000023` says `R/J(R)` is a *division ring*, and the zero ring is not.  The `[Nontrivial R]`
hypothesis is therefore ours, not DART's; everything else is proved unconditionally in
`T228.isLocalRing_of`. -/
@[dart_ring_theorem]
theorem T228 [Nontrivial R] : P1 R ∧ P38 R ∧ P25 R → P23 R := by
  dsimp [P1, P23, P25, P38]
  intro h
  exact T228.isLocalRing_of h

end DartLean
