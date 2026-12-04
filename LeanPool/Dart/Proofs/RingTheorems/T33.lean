/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.RingProperties.P14.Def
public import LeanPool.Dart.Proofs.RingProperties.P95.Def

/-! # Database of Ring Theory logic entry 000033 -/

@[expose] public section

namespace DartLean

universe u

variable {R : Type u} [Ring R]

/-- DART `LOG_000033`: "ring is von Neumann regular ===> ring is principally injective on the
left and right".

Per this repo's left-handed convention `P95` is *left* P-injectivity; the right-handed
statement follows by instantiating this theorem at `Rᵐᵒᵖ` (which is von Neumann regular
whenever `R` is, since `P14` is a `SymmetricRingProperty`).

Proof: write `a = a * y * a` and put `e := y * a`. Every `x ∈ Ra` satisfies `x * e = x`, so for
`f : Ra →ₗ[R] R` we get `f x = f (x • e) = x * f e`; right multiplication by the fixed element
`c := f e` is a left `R`-linear endomorphism of `R` extending `f`. -/
@[dart_ring_theorem]
theorem T33 : P14 R → P95.left R ∧ P95.right R := by
  refine SymmetricRingProperty.imp_left_and_right (fun R _ ↦ ?_)
  dsimp [P14, P95, RingProperty.left, IdealHomExtension.Extends]
  intro hreg a f
  obtain ⟨y, hy⟩ := hreg a
  set e : R := y * a with he
  have hmem : e ∈ (Ideal.span {a} : Ideal R) :=
    Submodule.mem_span_singleton.mpr ⟨y, rfl⟩
  -- Every element of the principal left ideal `Ra` is fixed by right multiplication by `e`.
  have hfix : ∀ x ∈ (Ideal.span {a} : Ideal R), x * e = x := by
    intro x hx
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hx
    rw [smul_eq_mul, he, mul_assoc, ← mul_assoc a y a, ← hy]
  set c : R := f ⟨e, hmem⟩ with hc
  refine ⟨{ toFun := fun x => x * c
            map_add' := by intro x z; simp [add_mul]
            map_smul' := by intro r x; simp [mul_assoc] }, ?_⟩
  intro x hx
  change x * c = f ⟨x, hx⟩
  have hsm : (⟨x, hx⟩ : (Ideal.span {a} : Ideal R)) = x • (⟨e, hmem⟩ : (Ideal.span {a} : Ideal R))
    :=
    Subtype.ext (by simp [smul_eq_mul, hfix x hx])
  rw [hsm, map_smul, hc, smul_eq_mul]

end DartLean
