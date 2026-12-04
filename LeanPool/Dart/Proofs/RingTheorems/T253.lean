/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.RingProperties.P11.Def
public import LeanPool.Dart.Proofs.RingProperties.P73.Def
public import LeanPool.Dart.Proofs.RingProperties.P86.Def
public import LeanPool.Dart.Proofs.ChainConditions.UniformDimension

/-! # Database of Ring Theory logic entry 000253 -/

@[expose] public section

universe u

namespace DartLean

variable {R : Type u} [Ring R]

/-- A nilpotent left ideal that is closed under right multiplication in a *semiprime* ring is
`⊥`. Semiprimeness is used elementwise, in the `P11` spelling `∀ a, (∀ r, a * r * a = 0) → a = 0`:
if `Iⁿ⁺² = 0` then every `a ∈ Iⁿ⁺¹` satisfies `a * r * a ∈ Iⁿ⁺¹ · Iⁿ⁺¹ ≤ Iⁿ⁺²= 0`, so `Iⁿ⁺¹ = 0`,
and descending `n` lands on `I¹ = I = ⊥`. -/
private theorem eq_bot_of_isNilpotent_of_semiprime {I : Ideal R}
    (h11 : ∀ a : R, (∀ r : R, a * r * a = 0) → a = 0)
    (hIr : ∀ a ∈ I, ∀ r : R, a * r ∈ I) (hnil : IsNilpotent I) : I = ⊥ := by
  -- Every power `I^(m+1)` inherits closure under right multiplication from `I`.
  have hright : ∀ (m : ℕ) (a : R), a ∈ I ^ (m + 1) → ∀ r : R, a * r ∈ I ^ (m + 1) := by
    intro m a ha r
    rw [Submodule.pow_succ] at ha ⊢
    refine Submodule.mul_induction_on ha (fun x hx y hy => ?_) fun p q hp hq => ?_
    · rw [mul_assoc]
      exact Ideal.mul_mem_mul hx (hIr y hy r)
    · rw [add_mul]
      exact Ideal.add_mem _ hp hq
  have key : ∀ n : ℕ, I ^ (n + 1) = ⊥ → I = ⊥ := by
    intro n
    induction n with
    | zero => intro h; rwa [Submodule.pow_one] at h
    | succ k ih =>
      intro h
      refine ih (eq_bot_iff.mpr fun a ha => ?_)
      rw [Submodule.mem_bot]
      refine h11 a fun r => ?_
      have h2 : a * r * a ∈ I ^ (k + 1) * I ^ (k + 1) := Ideal.mul_mem_mul (hright k a ha r) ha
      have h3 : I ^ (k + 1) * I ^ (k + 1) ≤ I ^ (k + 1 + 1) :=
        calc I ^ (k + 1) * I ^ (k + 1)
            = I ^ (k + 1 + (k + 1)) := (Submodule.pow_add I (Nat.succ_ne_zero k)).symm
          _ ≤ I ^ (k + 1 + 1) := Ideal.pow_le_pow_right (by omega)
      have h4 := h3 h2
      rw [h, Submodule.mem_bot] at h4
      exact h4
  obtain ⟨n, hn⟩ := hnil
  rw [Ideal.zero_eq_bot] at hn
  -- `I ^ (n + 1) ≤ I ^ n = ⊥`, so `key` applies at `n`.
  refine key n (le_bot_iff.mp ?_)
  rw [← hn]
  exact Ideal.pow_le_pow_right (Nat.le_succ n)

/-- The `←` direction of `T253`, isolated: a **semiprime** ring with **ACC on left annihilators**
is left nonsingular. Note that the finite-uniform-dimension conjunct `P85` is *not* used.

Mewborn–Winton (`isNilpotent_of_wellFoundedGT_leftAnnihilator`, stated in
    `DartLean/Slop/Annihilators/Singular.lean`
under exactly this chain condition) makes `Z(_R R)` nilpotent; semiprimeness then kills it. -/
theorem isLeftNonsingular_of_semiprime_of_wellFoundedGT_leftAnnihilator
    (hacc : WellFoundedGT {J : Ideal R // ∃ X : Set R, J = leftAnnihilator X})
    (h11 : ∀ a : R, (∀ r : R, a * r * a = 0) → a = 0) : IsLeftNonsingular R := by
  have hIr : ∀ a ∈ singularSubmodule R R, ∀ r : R, a * r ∈ singularSubmodule R R :=
    fun a ha r => mem_singularSubmodule_self.mpr
      (isEssential_leftAnnihilator_mul_right (mem_singularSubmodule_self.mp ha) r)
  rw [isLeftNonsingular_iff_singularSubmodule_eq_bot]
  exact eq_bot_of_isNilpotent_of_semiprime h11 hIr
    (isNilpotent_of_wellFoundedGT_leftAnnihilator hacc hIr
      fun a ha => mem_singularSubmodule_self.mp ha)

/-- DART `LOG_000253`: *"ring is finite uniform dimension on the right AND ring is nonsingular on
the right AND ring is semiprime `<==>` ring is Goldie on the right AND ring is semiprime."*

**Sidedness.** `P85` (finite uniform dimension), `P73` (nonsingular) and `P86` (Goldie) all carry
DART side code `3` ("on the right") here and are plain `RingProperty`s, which is this repo's
`.right` directly (`.right := toPred Rᵐᵒᵖ`; see the corrected note in `T417`'s docstring); `P11`
(semiprime) is a `SymmetricRingProperty` with side code `0`. All three one-sided properties carry
the same side consistently, so `T253` below (literally DART's sentence) is the left-handed core
`T253_mirror` instantiated at `R := Rᵐᵒᵖ`.

**Reduction.** `P86.left R` is by definition `P85.left R ∧ ACC-on-left-annihilators`, so the
finite-uniform-dimension conjunct and the semiprime conjunct pass through both directions
unchanged, and the equivalence has exactly two points of content, both classical Goldie theory
(Lam, *Lectures on Modules and Rings*, §7 and §11).  **Both directions are now closed**, and each
uses only *one* of the two remaining hypotheses:

* `→` (**proved**, `wellFoundedGT_leftAnnihilator_of_isLeftNonsingular` in
  `DartLean/Slop/ChainConditions/UniformDimension.lean`): a ring with finite left uniform
    dimension and zero left singular
  ideal has ACC on left annihilators. In a left nonsingular ring every left annihilator `l(X)` is
  a **closed** left ideal (`isClosedSubmodule_leftAnnihilator`, Lam (7.6)), and closed submodules
  satisfy ACC as soon as there is no infinite independent family of nonzero submodules
  (`not_strictMono_of_isClosedSubmodule`): a strictly increasing chain of closed submodules
  `A₀ < A₁ < ⋯` yields nonzero `Cₙ ≤ Aₙ₊₁` with `Cₙ ⊓ Aₙ = ⊥`, and `C₀ ⊔ ⋯ ⊔ Cₙ₋₁ ≤ Aₙ` makes the
  family independent. The closed-
  submodule/essential-closure API used here is developed in
    `DartLean/Slop/ChainConditions/UniformDimension.lean`.
  This direction does **not** use the semiprime
  conjunct;
* `←` (**proved**, `isLeftNonsingular_of_semiprime_of_wellFoundedGT_leftAnnihilator`): a
  semiprime ring with ACC on left annihilators is left nonsingular. Mewborn–Winton
  (`isNilpotent_of_wellFoundedGT_leftAnnihilator` in `DartLean/Slop/Annihilators/Singular.lean`,
    stated under exactly
  the annihilator chain condition rather than left Noetherian) makes `Z(_R R)` nilpotent, and
  `eq_bot_of_isNilpotent_of_semiprime` below kills a nilpotent right-multiplication-closed left
  ideal in a semiprime ring. This direction does **not**
  use the finite-uniform-dimension conjunct at all. -/
theorem T253_mirror : (P85.left R ∧ P73.left R ∧ P11 R) ↔ (P86.left R ∧ P11 R) := by
  dsimp [P85, P73, P86, P11, RingProperty.left]
  constructor
  · rintro ⟨h85, h73, h11⟩
    refine ⟨⟨h85, ?_⟩, h11⟩
    -- finite uniform dimension + left nonsingular ⟹ ACC on left annihilators (semiprimeness
    -- is not needed): left annihilators are *closed* left ideals in a left nonsingular ring,
    -- and closed submodules satisfy ACC when there is no infinite independent family.
    exact wellFoundedGT_leftAnnihilator_of_isLeftNonsingular h85 h73
  · rintro ⟨⟨h85, hacc⟩, h11⟩
    refine ⟨h85, ?_, h11⟩
    -- Mewborn–Winton under the sharp hypothesis: ACC on left annihilators makes `Z(_R R)`
    -- nilpotent, and a semiprime ring has no nonzero nilpotent ideal. (`h85` is not needed.)
    exact isLeftNonsingular_of_semiprime_of_wellFoundedGT_leftAnnihilator hacc h11

@[dart_ring_theorem]
theorem T253 : (P85.right R ∧ P73.right R ∧ P11 R) ↔ (P86.right R ∧ P11 R) := by
  have h11 := SymmetricRingProperty.symmetric_iff R P11
  constructor
  · rintro ⟨h85, h73, h11'⟩
    obtain ⟨h86, h11''⟩ := (T253_mirror (R := Rᵐᵒᵖ)).mp ⟨h85, h73, h11.mp h11'⟩
    exact ⟨h86, h11.mpr h11''⟩
  · rintro ⟨h86, h11'⟩
    obtain ⟨h85, h73, h11''⟩ := (T253_mirror (R := Rᵐᵒᵖ)).mpr ⟨h86, h11.mp h11'⟩
    exact ⟨h85, h73, h11.mpr h11''⟩

end DartLean
