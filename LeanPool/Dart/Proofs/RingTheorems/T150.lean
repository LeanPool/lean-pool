/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.RingProperties.P21.Def
public import LeanPool.Dart.Proofs.RingProperties.P97.Def

/-! # Database of Ring Theory logic entry 000150 -/

@[expose] public section

namespace DartLean

universe u

variable {R : Type u} [Ring R]

/-- Auxiliary: if every `f i` lies in the ideal `J`, then the length-`k` product
`f 0 * f 1 * ⋯ * f (k-1)` lies in `J ^ k`. -/
private theorem T150_prod_mem_pow (J : Ideal R) [J.IsTwoSided] :
    ∀ (k : ℕ) (f : ℕ → R), (∀ i, f i ∈ J) →
      (List.ofFn (fun i : Fin k => f i)).prod ∈ J ^ k := by
  intro k
  induction k with
  | zero =>
    intro f _
    rw [Submodule.pow_zero, Ideal.one_eq_top]
    trivial
  | succ k ih =>
    intro f hf
    rw [List.ofFn_succ, List.prod_cons, Ideal.IsTwoSided.pow_succ]
    exact Ideal.mul_mem_mul (hf 0) (ih (fun j => f (j + 1)) (fun j => hf (j + 1)))

/-- The left half of DART `LOG_000150`: a nilpotent Jacobson radical is (left) T-nilpotent.
If `J ^ n = 0` then any product of `n + 1` elements of `J` lies in `J ^ (n + 1) = ⊥`. -/
private theorem T150_left : P21 R → P97.left R := by
  dsimp [P21, P97]
  rintro ⟨n, hn⟩ f hf
  refine ⟨n, ?_⟩
  have hbot : Ring.jacobson R ^ (n + 1) = ⊥ := by
    rw [Submodule.pow_succ, hn]
    simp
  have hmem := T150_prod_mem_pow (Ring.jacobson R) (n + 1) f hf
  rw [hbot, Ideal.mem_bot] at hmem
  exact hmem

/-- DART `LOG_000150`: *"ring is nilpotent radical ⟹ ring is T-nilpotent radical on the left and
right AND ring is T-nilpotent radical on the right"*.

The raw DART `concs` is `ring_deduced("has",1,97) AND ring_deduced("has",3,97)`, i.e. the *same*
property `PROP_000097` asserted twice, once with side code `1` ("on the left and right") and once
with side code `3` ("on the right"). The second conjunct is therefore logically redundant — it is
implied by the first — but not wrong. We state the non-redundant content: both the left and the
right T-nilpotence of the radical follow.

Mathematically this is immediate: `P21 R` says `Ring.jacobson R ^ n = 0` for some `n`, so *any*
product of `n + 1` elements of the radical vanishes, in either order. The `.right` half is
obtained for free by instantiating the (generic-in-`R`) left half at `Rᵐᵒᵖ`, using that `P21` is a
`SymmetricRingProperty`. -/
@[dart_ring_theorem]
theorem T150 : P21 R → P97.left R ∧ P97.right R :=
  fun h => ⟨T150_left h, T150_left (P21.symmetric h)⟩

end DartLean
