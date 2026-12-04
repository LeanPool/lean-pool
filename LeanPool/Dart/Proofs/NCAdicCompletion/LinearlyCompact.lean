/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.NCAdicCompletion.Chain
public import LeanPool.Dart.Proofs.RingProperties.P170.Def

/-! # `I`-adic completion of a (left) linearly compact ring

A left linearly compact ring `R` (`P170`: every finitely solvable system of congruences modulo
left ideals is solvable) is `I`-adically precomplete for every two-sided ideal `I`: compatible
lifts `Xₙ` of an element of `R̂` form the finitely solvable system `x ≡ Xₙ (mod Iⁿ)`
(`Iⁿ` is a left ideal), and a solution maps onto the element. Hence `R → R̂` is surjective
(`ofRingHom_surjective_of_P170`) and `R̂ ≅ R ⧸ ⋂ₙ Iⁿ`; this is the noncommutative version of
`DartLean/Slop/Completion/AdicCompletionLinearlyCompact.lean` and gives `MP13_P170`. -/

@[expose] public section

universe u

namespace NCAdicCompletion

variable {R : Type u} [Ring R] (I : Ideal R) [I.IsTwoSided]

/-- **A left linearly compact ring is `I`-adically precomplete**: `R → R̂` is surjective. -/
theorem ofRingHom_surjective_of_P170 (h : DartLean.P170.left R) :
    Function.Surjective (ofRingHom I) := by
  intro x
  obtain ⟨X, hX, hXc, -⟩ :=
    Chain.exists_lift I (e₀ := 1) IsIdempotentElem.one x (by rw [map_one, mul_one])
  obtain ⟨L, hL⟩ := h (ULift.{u} ℕ) (fun i ↦ I ^ i.down) (fun i ↦ X i.down) fun s ↦
    ⟨X (s.sup fun i ↦ i.down), fun i hi ↦
      hXc _ _ (Finset.le_sup (f := fun i : ULift.{u} ℕ ↦ i.down) hi)⟩
  refine ⟨L, ext fun n ↦ ?_⟩
  rw [hX n]
  exact (Chain.mk_eq_mk_iff I).mpr (hL ⟨n⟩)

end NCAdicCompletion
