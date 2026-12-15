/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.RingProperties.P85.Def
public import LeanPool.Dart.Proofs.RingProperties.P39.Def

/-! # Database of Ring Theory logic entry 000114 -/

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

/-- DART's `LOG_000114`: "ring is finite uniform dimension on the left or right ===> ring is
orthogonally finite".

`P85` ("finite uniform dimension") is a plain `RingProperty` formalized on the left, so the
hypothesis is `P85.left R`; `P39` ("orthogonally finite") is symmetric, so the conclusion is
`P39 R`. DART's hypothesis has side code "left or right", and the two one-sided instances are
exactly this theorem applied to `R` and to `Rᵐᵒᵖ` (the conclusion being symmetric, the `Rᵐᵒᵖ`
instance transports back).

Proof: an infinite family `e : ℕ → R` of nonzero orthogonal idempotents yields the family of
principal left ideals `R * e n`, which are nonzero (they contain `e n = e n * e n`) and
independent: everything in `⨆ j ≠ i, R * e j` is killed on the right by `e i`, while every
`x = a * e i` in the `i`-th ideal satisfies `x * e i = x`. So an infinite orthogonal family of
nonzero idempotents contradicts finite uniform dimension. -/
@[dart_ring_theorem]
theorem T114 : P85.left R ∨ P85.right R → P39 R := by
  refine SymmetricRingProperty.of_left_or_right_imp (fun R _ ↦ ?_)
  dsimp [P85, P39]
  intro h
  rintro ⟨e, he, hne⟩
  refine h ⟨fun n => Submodule.span R {e n}, fun n hn => hne n ?_, ?_⟩
  · -- `span R {e n} = ⊥` forces `e n = 0`.
    have hmem : e n ∈ Submodule.span R ({e n} : Set R) :=
      Submodule.mem_span_singleton_self _
    simp only at hn
    rw [hn] at hmem
    simpa using hmem
  · intro i
    -- The left ideal of elements killed on the right by `e i`.
    let K : Submodule R R :=
      { carrier := {x : R | x * e i = 0}
        add_mem' := by
          intro a b ha hb
          simp only [Set.mem_ofPred_eq] at ha hb ⊢
          rw [add_mul, ha, hb, add_zero]
        zero_mem' := by simp
        smul_mem' := by
          intro c x hx
          simp only [Set.mem_ofPred_eq] at hx ⊢
          rw [smul_eq_mul, mul_assoc, hx, mul_zero] }
    have hle : (⨆ j, ⨆ (_ : j ≠ i), Submodule.span R {e j}) ≤ K := by
      refine iSup₂_le fun j hj => ?_
      rw [Submodule.span_le]
      rintro y hy
      rw [Set.mem_singleton_iff] at hy
      subst hy
      exact he.ortho hj
    rw [Submodule.disjoint_def]
    intro x hx hx2
    have h1 : x * e i = 0 := hle hx2
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hx
    rw [smul_eq_mul] at h1 ⊢
    calc a * e i = a * (e i * e i) := by rw [he.idem i]
      _ = a * e i * e i := by rw [mul_assoc]
      _ = 0 := h1

end DartLean
