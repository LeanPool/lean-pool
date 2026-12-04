/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperties.P1.Def
public import LeanPool.Dart.Proofs.RingProperties.P17.Def
public import LeanPool.Dart.RingProperties.P2.Def
public import Mathlib.RingTheory.Ideal.Span

/-! # Database of Ring Theory logic entry 000185 -/

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

/-- DART `LOG_000185`: *commutative and fully prime ⟹ division ring*.

All three properties are `SymmetricRingProperty`s, so they appear unsuffixed.

**The `[Nontrivial R]` hypothesis is ours, not DART's, and it is genuinely needed: DART's rule
as literally stated is false, refuted by the zero ring.** In `R = 0` both `P1` and `P17` hold —
the zero ring is commutative, and "fully prime" (`∀ I, I ≠ ⊤ → R ⧸ I` prime) is *vacuous* there,
since the zero ring's only two-sided ideal is `⊥ = ⊤` so the hypothesis `I ≠ ⊤` is never
satisfiable — while `P2` fails, since `IsDivisionRing` extends `Nontrivial`, matching the
universal convention that the zero ring is not a division ring.

This is the same boundary defect as `LOG_000064` (`T64`, fixed the same way) and `LOG_000156`
(`T156`). For a nonzero ring the rule is a theorem, and that content is what is proved here:
`Nontrivial R` is used only for the first field of `IsDivisionRing`; the substantive second
field, `∀ a ≠ 0, IsUnit a`, never needed it (it manufactures nontriviality locally from
`a ≠ 0`). -/
@[dart_ring_theorem]
theorem T185 [Nontrivial R] : P1 R ∧ P17 R → P2 R := by
  dsimp [P1, P17, P2]
  rintro ⟨hcomm, hfp⟩
  let _ : CommRing R := IsMulCommutative.instCommRing
  refine ⟨?_, fun a ha ↦ ?_⟩
  · -- `Nontrivial R`: supplied as a hypothesis, because it does *not* follow — the zero ring is
    -- commutative and vacuously fully prime but is not a division ring.
    exact ‹Nontrivial R›
  · -- Everything else goes through: in a commutative fully prime ring every nonzero element
    -- is a unit.
    have hnt : Nontrivial R := nontrivial_of_ne a 0 ha
    -- `⊥` is a proper ideal, hence prime, so `R` has no zero divisors.
    have hbot : (⊥ : TwoSidedIdeal R) ≠ ⊤ := by
      intro h
      have h1 : (1 : R) ∈ (⊥ : TwoSidedIdeal R) := h ▸ TwoSidedIdeal.mem_top _
      rw [TwoSidedIdeal.mem_bot] at h1
      exact one_ne_zero h1
    have hnzd : ∀ x y : R, x * y = 0 → x = 0 ∨ y = 0 := by
      intro x y hxy
      have h := (prime_quotient_iff (⊥ : TwoSidedIdeal R)).mp (hfp ⊥ hbot) x y fun r ↦ by
        rw [TwoSidedIdeal.mem_bot]
        calc x * r * y = x * y * r := by ring
          _ = 0 := by rw [hxy, zero_mul]
      simpa [TwoSidedIdeal.mem_bot] using h
    by_cases hu : IsUnit a
    · exact hu
    -- Otherwise `(a * a)` is a proper ideal, hence prime; `a * R * a ⊆ (a * a)` forces
    -- `a ∈ (a * a)`, i.e. `a = a * a * c`, and cancelling `a ≠ 0` makes `a * c = 1`.
    · exfalso
      set J : Ideal R := Ideal.span {a * a} with hJ
      have hJne : (Ideal.toTwoSided J) ≠ ⊤ := by
        intro h
        have h1 : (1 : R) ∈ J := by
          have : (1 : R) ∈ Ideal.toTwoSided J := h ▸ TwoSidedIdeal.mem_top _
          simpa using this
        rw [hJ, Ideal.mem_span_singleton] at h1
        exact hu (isUnit_of_mul_isUnit_left (isUnit_of_dvd_one h1))
      have hmem := (prime_quotient_iff (Ideal.toTwoSided J)).mp (hfp _ hJne) a a fun r ↦ by
        simp only [Ideal.mem_toTwoSided, hJ, Ideal.mem_span_singleton]
        exact ⟨r, by ring⟩
      have haJ : a ∈ J := by
        rcases hmem with h | h <;> simpa using h
      rw [hJ, Ideal.mem_span_singleton] at haJ
      obtain ⟨c, hc⟩ := haJ
      have : a * (1 - a * c) = 0 := by
        rw [mul_sub, mul_one]
        nth_rewrite 1 [hc]
        ring
      rcases hnzd _ _ this with h | h
      · exact ha h
      · have hac : a * c = 1 := (sub_eq_zero.mp h).symm
        exact hu ⟨⟨a, c, hac, by rw [mul_comm]; exact hac⟩, rfl⟩

end DartLean
