/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.RingProperties.P6.Def
public import LeanPool.Dart.Proofs.RingProperties.P74.Def
public import LeanPool.Dart.Proofs.RingProperties.P178.Def

/-! # Database of Ring Theory logic entry 000583 -/

@[expose] public section

universe u

namespace DartLean

variable {R : Type u} [Ring R]

/-- The left-handed half of `T583`: a subdirectly irreducible semiprimitive ring is left
primitive. -/
theorem T583_left (h : P178 R ∧ P6 R) : P74.left R := by
  dsimp [P178, P6, P74, RingProperty.left] at h ⊢
  obtain ⟨⟨I, hI, hmin⟩, hjac⟩ := h
  -- A nonzero element of the monolith.
  obtain ⟨c, hcI, hc0⟩ : ∃ c : R, c ∈ I ∧ c ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hI (eq_bot_iff.2 fun x hx ↦ hcon x hx)
  -- Semiprimitivity: `c` avoids some maximal left ideal `m`.
  have hcJ : c ∉ Ring.jacobson R := by rw [hjac]; simpa using hc0
  rw [Ring.jacobson_eq_sInf_isMaximal, Submodule.mem_sInf] at hcJ
  push Not at hcJ
  obtain ⟨m, hm, hcm⟩ := hcJ
  simp only [Set.mem_ofPred_eq] at hm
  -- The annihilator of `R ⧸ m` is a two-sided ideal, hence contains the monolith unless it is `0`.
  set A : TwoSidedIdeal R := TwoSidedIdeal.mk' {r : R | ∀ x : R, r * x ∈ m}
    (by intro x; simp)
    (by intro a b ha hb x; simp only [Set.mem_ofPred_eq] at ha hb ⊢
        rw [add_mul]; exact m.add_mem (ha x) (hb x))
    (by intro a ha x; simp only [Set.mem_ofPred_eq] at ha ⊢
        rw [neg_mul]; exact m.neg_mem (ha x))
    (by intro a b hb x; simp only [Set.mem_ofPred_eq] at hb ⊢
        rw [mul_assoc]; simpa [smul_eq_mul] using m.smul_mem a (hb x))
    (by intro a b ha x; simp only [Set.mem_ofPred_eq] at ha ⊢
        rw [mul_assoc]; exact ha (b * x)) with hA
  have hfaithful : ∀ r : R, (∀ x : R, r * x ∈ m) → r = 0 := by
    intro r hr
    by_contra hr0
    have hrA : r ∈ A := by rw [hA, TwoSidedIdeal.mem_mk']; exact hr
    have hAne : A ≠ ⊥ := by
      intro hc
      exact hr0 (by simpa using (hc ▸ hrA : r ∈ (⊥ : TwoSidedIdeal R)))
    have hcA : c ∈ A := hmin A hAne hcI
    exact hcm (by simpa using (TwoSidedIdeal.mem_mk' _ _ _ _ _ _ c).mp hcA 1)
  refine ⟨R ⧸ (m : Submodule R R), inferInstance, inferInstance, ?_, ⟨fun {r₁ r₂} hr ↦ ?_⟩⟩
  · exact isSimpleModule_iff_isCoatom.mpr (Ideal.isMaximal_def.mp hm)
  · have hsub : ∀ x : R, (r₁ - r₂) * x ∈ m := by
      intro x
      have := hr (Submodule.Quotient.mk x)
      have h0 : ((r₁ - r₂) * x : R) ∈ m := by
        have e : (Submodule.Quotient.mk ((r₁ - r₂) * x) : R ⧸ (m : Submodule R R)) = 0 := by
          rw [sub_mul]
          have e₁ : (Submodule.Quotient.mk (r₁ * x) : R ⧸ (m : Submodule R R))
              = r₁ • Submodule.Quotient.mk x := rfl
          have e₂ : (Submodule.Quotient.mk (r₂ * x) : R ⧸ (m : Submodule R R))
              = r₂ • Submodule.Quotient.mk x := rfl
          rw [Submodule.Quotient.mk_sub, e₁, e₂, this, sub_self]
        exact (Submodule.Quotient.mk_eq_zero _).mp e
      exact h0
    exact sub_eq_zero.mp (hfaithful _ hsub)

/-- DART `LOG_000583`: *"ring is subdirectly irreducible AND ring is semiprimitive `===>` ring is
primitive on the left and right"*.

`P178` (subdirectly irreducible) and `P6` (semiprimitive, `J(R) = ⊥`) are
`SymmetricRingProperty`s; `P74` (primitive) is a plain `RingProperty` — left and right
primitivity genuinely differ — so DART's "on the left and right" (side code 1) is
`P74.left R ∧ P74.right R`.

**Proof.** Subdirect irreducibility gives the monolith `I ≠ ⊥`; pick `0 ≠ c ∈ I`. Semiprimitivity
says `J(R) = ⋂ {maximal left ideals} = ⊥`, so some maximal left ideal `m` misses `c`. The
annihilator `A = {r | ∀ x, r * x ∈ m}` of the simple module `R ⧸ m` is a *two-sided* ideal; if it
were nonzero it would contain the monolith, so `c ∈ A` and hence `c = c * 1 ∈ m`, a contradiction.
So `A = 0`, i.e. `R ⧸ m` is a faithful simple left module and `R` is left primitive. The right
statement is the same theorem applied to `Rᵐᵒᵖ`, using that both hypotheses are symmetric.

The zero ring is excluded automatically because it fails
`P178` (it has no nonzero two-sided ideal). -/
@[dart_ring_theorem]
theorem T583 : P178 R ∧ P6 R → P74.left R ∧ P74.right R := by
  rintro ⟨h178, h6⟩
  refine ⟨T583_left ⟨h178, h6⟩, ?_⟩
  exact T583_left (R := Rᵐᵒᵖ)
    ⟨(P178.symmetric_iff R).mp h178, (P6.symmetric_iff R).mp h6⟩

end DartLean
