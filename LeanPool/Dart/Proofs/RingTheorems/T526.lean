/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperties.P1.Def
public import LeanPool.Dart.RingProperties.P20.Def
public import LeanPool.Dart.RingProperties.P23.Def
public import LeanPool.Dart.RingProperties.P66.Def
public import LeanPool.Dart.RingProperties.P173.Def

/-! # Database of Ring Theory logic entry 000526 -/

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

/-- `P1 ∧ P20 ∧ P23 ∧ P66` (commutative ∧ semiprimary ∧ local ∧ principal ideal ring) `⟹ P173`
(valuation ring). Not found directly in Mathlib (the closest related result,
`Mathlib/RingTheory/DiscreteValuationRing/TFAE.lean`, assumes Noetherian + domain, which we don't
have here).

Mathematical content: `P66` (PIR) already forces Noetherian (every ideal, in particular, is
finitely generated). Being local with `P20` (semiprimary) pins down the extra fact that the
Jacobson radical, which for a local ring is exactly the maximal ideal `𝔪`, is *nilpotent*
(`𝔪 ^ N = ⊥`). Combined with `𝔪` principal (`𝔪 = span {π}`, from PIR), every nonzero `a` lands in
a well-defined "depth" `𝔪 ^ k \ 𝔪 ^ (k+1)` (`k < N`, found via `Nat.findGreatest`), and writing
`a = π ^ k * u` forces `u` to be a unit (else `a` would sit one level deeper), so
`span {a} = span {π} ^ k = 𝔪 ^ k`. Two nonzero elements' spans are then both powers of the same
ideal `𝔪`, hence comparable, giving the valuation-ring divisibility condition
(`PreValuationRing.cond`) directly. -/
@[dart_ring_theorem]
theorem T526 : P1 R ∧ P20 R ∧ P23 R ∧ P66.left R → P173 R := by
  dsimp [P1, P20, P23, P66, P173]
  rintro ⟨h₁, h₂₀, h₂₃, h₆₆⟩
  let hcr : CommRing R := IsMulCommutative.instCommRing
  refine ⟨h₁, ⟨fun a b => ?_⟩⟩
  set 𝔪 := @IsLocalRing.maximalIdeal R _ h₂₃ with h𝔪def
  have hmprin : Submodule.IsPrincipal 𝔪 := @IsPrincipalIdealRing.principal R _ h₆₆ 𝔪
  set π := Submodule.IsPrincipal.generator 𝔪 with hπdef
  have hπ : Ideal.span {π} = 𝔪 := Ideal.span_singleton_generator 𝔪
  obtain ⟨N, hN⟩ := h₂₀.isNilpotent
  rw [IsLocalRing.ringJacobson_eq_maximalIdeal] at hN
  -- `hN : 𝔪 ^ N = 0`
  have key : ∀ x : R, x ≠ 0 → ∃ k, k < N ∧ Ideal.span {x} = 𝔪 ^ k := by
    intro x hx
    classical
    set P : ℕ → Prop := fun n => x ∈ 𝔪 ^ n with hPdef
    set k := Nat.findGreatest P N with hkdef
    obtain ⟨hkN, hkP, hnP⟩ := Nat.findGreatest_eq_iff.mp (rfl : Nat.findGreatest P N = k)
    have hPN : ¬ P N := by
      change ¬ (x ∈ 𝔪 ^ N)
      rw [hN]
      simpa using hx
    have hxk : x ∈ 𝔪 ^ k := by
      rcases Nat.eq_zero_or_pos k with h0 | hpos
      · rw [h0]; simp
      · exact hkP hpos.ne'
    have hklt : k < N := by
      rcases lt_or_eq_of_le hkN with h | h
      · exact h
      · exact absurd (h ▸ hxk : x ∈ 𝔪 ^ N) hPN
    have hxk1 : x ∉ 𝔪 ^ (k + 1) := hnP (Nat.lt_succ_self k) hklt
    have hspan : Ideal.span {π} ^ k = 𝔪 ^ k := by rw [hπ]
    have hxmem : x ∈ Ideal.span {π ^ k} := by
      rw [← Ideal.span_singleton_pow, hspan]; exact hxk
    obtain ⟨u, hu⟩ : π ^ k ∣ x := Ideal.mem_span_singleton.mp hxmem
    have hunit : IsUnit u := by
      by_contra hnu
      refine hxk1 ?_
      have humem : u ∈ 𝔪 := (IsLocalRing.mem_maximalIdeal u).mpr (mem_nonunits_iff.mpr hnu)
      have hux : u ∈ Ideal.span {π} := hπ ▸ humem
      obtain ⟨v, hv⟩ := Ideal.mem_span_singleton.mp hux
      have hxeq : x = π ^ (k + 1) * v := by rw [hu, hv, pow_succ]; ring
      rw [← hπ, Ideal.span_singleton_pow]
      exact Ideal.mem_span_singleton.mpr ⟨v, hxeq⟩
    refine ⟨k, hklt, ?_⟩
    rw [hu, ← hspan, Ideal.span_singleton_pow]
    exact Ideal.span_singleton_mul_right_unit hunit (π ^ k)
  by_cases ha : a = 0
  · exact ⟨0, Or.inr (by simp [ha])⟩
  by_cases hb : b = 0
  · exact ⟨0, Or.inl (by simp [hb])⟩
  obtain ⟨ka, hkaN, hka⟩ := key a ha
  obtain ⟨kb, hkbN, hkb⟩ := key b hb
  rcases le_total ka kb with hkab | hkab
  · have hle : 𝔪 ^ kb ≤ 𝔪 ^ ka := Ideal.pow_le_pow_right hkab
    have hmem : b ∈ Ideal.span {a} := by
      rw [hka]
      exact hle (hkb ▸ Ideal.mem_span_singleton_self b)
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp hmem
    exact ⟨c, Or.inl hc.symm⟩
  · have hle : 𝔪 ^ ka ≤ 𝔪 ^ kb := Ideal.pow_le_pow_right hkab
    have hmem : a ∈ Ideal.span {b} := by
      rw [hkb]
      exact hle (hka ▸ Ideal.mem_span_singleton_self a)
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp hmem
    exact ⟨c, Or.inr hc.symm⟩

end DartLean
