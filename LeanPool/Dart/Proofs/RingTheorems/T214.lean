/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperties.P4.Def
public import LeanPool.Dart.RingProperties.P63.Def
public import LeanPool.Dart.Proofs.RingProperties.P9.Def

/-! # Database of Ring Theory logic entry 000214 -/

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

namespace T214Aux

/-- A simple ring is prime: if `a * r * b = 0` for every `r`, then `a = 0` or `b = 0`.

The set `{x | ∀ r, a * r * x = 0}` is a two-sided ideal (it is closed under left
multiplication because `a * r * (s * x) = a * (r * s) * x`, and under right multiplication
because `a * r * (x * s) = (a * r * x) * s`). If it contains a nonzero element `b`, simplicity
forces it to be all of `R`, so it contains `1`, i.e. `a = a * 1 * 1 = 0`. -/
theorem prime_of_isSimpleRing [IsSimpleRing R] (a b : R) (hab : ∀ r : R, a * r * b = 0) :
    a = 0 ∨ b = 0 := by
  by_cases hb : b = 0
  · exact Or.inr hb
  refine Or.inl ?_
  set I : TwoSidedIdeal R :=
    TwoSidedIdeal.mk' {x : R | ∀ r : R, a * r * x = 0}
      (by intro r; simp)
      (by intro x y hx hy r; simp [mul_add, hx r, hy r])
      (by intro x hx r; simp [hx r])
      (by
        intro x y hy r
        have : a * (r * x) * y = 0 := hy (r * x)
        simpa [mul_assoc] using this)
      (by
        intro x y hx r
        have : a * r * x = 0 := hx r
        simp [← mul_assoc, this]) with hIdef
  have hbI : b ∈ I := by
    rw [hIdef, TwoSidedIdeal.mem_mk']
    exact hab
  have h1 : (1 : R) ∈ I := IsSimpleRing.one_mem_of_ne_zero_mem I hb hbI
  rw [hIdef, TwoSidedIdeal.mem_mk'] at h1
  simpa using h1 1

/-- In a prime ring, a nonzero element `x` admits `r` with `x * r * x ≠ 0`. -/
theorem exists_mul_ne_zero (hp : ∀ a b : R, (∀ r : R, a * r * b = 0) → a = 0 ∨ b = 0)
    {x : R} (hx : x ≠ 0) : ∃ r : R, x * r * x ≠ 0 := by
  by_contra h
  exact hx ((hp x x fun r ↦ not_not.mp (not_exists.mp h r)).elim id id)

/-- In a prime ring, every power of a nonzero two-sided ideal is nonzero. -/
theorem pow_ne_bot (hp : ∀ a b : R, (∀ r : R, a * r * b = 0) → a = 0 ∨ b = 0)
    (J : Ideal R) (hJ : J ≠ ⊥) (k : ℕ) : J ^ (k + 1) ≠ ⊥ := by
  induction k with
  | zero =>
    rwa [Submodule.pow_one]
  | succ k ih =>
    obtain ⟨x, hxJ, hx⟩ := Submodule.exists_mem_ne_zero_of_ne_bot ih
    obtain ⟨r, hr⟩ := exists_mul_ne_zero hp hx
    intro hbot
    apply hr
    have hrx : r * x ∈ J := J.mul_mem_left r (Ideal.pow_le_self k.succ_ne_zero hxJ)
    have hmem : x * (r * x) ∈ J ^ (k + 1) * J := Ideal.mul_mem_mul hxJ hrx
    rw [← Submodule.pow_succ] at hmem
    rw [hbot] at hmem
    rw [mul_assoc]
    simpa using hmem

/-- A prime Artinian ring has vanishing Jacobson radical: the radical is a nilpotent two-sided
ideal (Artinian ⟹ semiprimary), and a prime ring has no nonzero nilpotent ideals. -/
theorem jacobson_eq_bot [IsArtinianRing R]
    (hp : ∀ a b : R, (∀ r : R, a * r * b = 0) → a = 0 ∨ b = 0) : Ring.jacobson R = ⊥ := by
  by_contra hJ
  obtain ⟨n, hn⟩ : IsNilpotent (Ring.jacobson R) := IsSemiprimaryRing.isNilpotent
  have hle : Ring.jacobson R ^ (n + 1) ≤ Ring.jacobson R ^ n :=
    Ideal.pow_le_pow_right (Nat.le_succ n)
  rw [hn] at hle
  exact pow_ne_bot hp _ hJ n (le_bot_iff.mp (by simpa using hle))

/-- A semisimple prime (nonzero) ring is simple.

Given a nonzero two-sided ideal `I`, semisimplicity provides a complement `K` of `I` in the
lattice of *left* ideals. Then `I * K ⊆ I ⊓ K = ⊥`, because `K` is a left ideal and `I` is a
right ideal. Picking `0 ≠ a ∈ I`, primeness applied to `a` and any `b ∈ K` (using
`a * (r * b) ∈ I * K = 0`) forces `b = 0`, so `K = ⊥` and `I = I ⊔ K = ⊤`. -/
theorem isSimpleRing_of_prime [Nontrivial R] [IsSemisimpleRing R]
    (hp : ∀ a b : R, (∀ r : R, a * r * b = 0) → a = 0 ∨ b = 0) : IsSimpleRing R := by
  refine IsSimpleRing.of_eq_bot_or_eq_top fun I ↦ ?_
  rw [or_iff_not_imp_left, ← I.one_mem_iff]
  intro hI
  obtain ⟨a, haI, ha⟩ := IsConcreteLE.exists_of_lt (bot_lt_iff_ne_bot.mpr hI)
  have ha : a ≠ 0 := ha
  obtain ⟨K, hK⟩ := exists_isCompl I.asIdeal
  have hKbot : K = ⊥ := by
    rw [eq_bot_iff]
    intro b hb
    have hab : ∀ r : R, a * r * b = 0 := by
      intro r
      have hrb : r * b ∈ K := K.smul_mem r hb
      have h1 : a * (r * b) ∈ I.asIdeal :=
        TwoSidedIdeal.mem_asIdeal.mpr (I.mul_mem_right _ _ haI)
      have h2 : a * (r * b) ∈ K := K.smul_mem a hrb
      have : a * (r * b) ∈ I.asIdeal ⊓ K := ⟨h1, h2⟩
      rw [hK.inf_eq_bot] at this
      rw [mul_assoc]
      simpa using this
    rcases hp a b hab with h | h
    · exact absurd h ha
    · simp [h]
  have htop : I.asIdeal = ⊤ := by
    have := hK.sup_eq_top
    rwa [hKbot, sup_bot_eq] at this
  have : (1 : R) ∈ I.asIdeal := htop ▸ Submodule.mem_top
  exact TwoSidedIdeal.mem_asIdeal.mp this

end T214Aux

/-- DART's `LOG_000214`: a ring is simple Artinian iff it is Artinian and prime.

**Extra hypothesis: `[Nontrivial R]`.** DART's rule does not mention nonzeroness, but the
standard definition of a *prime ring* (the zero ideal is a prime ideal, and prime ideals are
proper) rules out the zero ring, whereas this repo's elementwise `P9` holds vacuously in the
zero ring (`a = 0` always). The zero ring is Artinian and satisfies `P9` but is not simple
(`IsSimpleRing` requires two distinct two-sided ideals), so the `←` direction is false without
`Nontrivial R`. This is a convention mismatch in the formalization of "prime", not an error in
DART's rule.

Sidedness: DART states the Artinian side as "on the right"; following this repo's left-handed
convention we use the left-Artinian `P63.left`. The `⟹` direction shows a simple left-Artinian
ring is prime and left Artinian; instantiating at `Rᵐᵒᵖ` gives the right-handed statement (and
in fact for simple rings left and right Artinian coincide). -/
@[dart_ring_theorem]
theorem T214 [Nontrivial R] : P4 R ↔ P63.left R ∧ P9 R := by
  dsimp [P4, P63, P9]
  constructor
  · rintro ⟨hsimple, hart⟩
    exact ⟨hart, fun a b hab ↦ T214Aux.prime_of_isSimpleRing a b hab⟩
  · rintro ⟨hart, hp⟩
    have hj : Ring.jacobson R = ⊥ := T214Aux.jacobson_eq_bot hp
    have : IsSemisimpleRing R := IsArtinianRing.isSemisimpleRing_iff_jacobson.mpr hj
    exact ⟨T214Aux.isSimpleRing_of_prime hp, hart⟩

end DartLean
