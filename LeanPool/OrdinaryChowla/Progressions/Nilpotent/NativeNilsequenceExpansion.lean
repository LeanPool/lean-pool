/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Adapted from openai/math, revision 0a7d702ba75db81ba09de7600adeefcd637588c1.
-- Modified for Lean Pool and the Lean 4.36 module system.

module

public import LeanPool.OrdinaryChowla.Progressions.Nilpotent.NiltestBasepointNormalization

/-! # Native Nilsequence Expansion -/

@[expose] public section
namespace OAI

section

namespace Erdos3.RationalFilteredNilmanifold.Niltest

open scoped TensorProduct

variable {σ L : Type*} [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}
  [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
  {D : RationalFilteredNilmanifold L s d} {w : σ → ℕ}

/-- Conjugate the complex observable of a niltest without changing its bounds. -/
noncomputable def conjugate (T : D.Niltest w) : D.Niltest w where
  orbit := T.orbit
  observable := fun x => star (T.observable x)
  normBound := T.normBound
  lipBound := T.lipBound
  norm_le x := by simpa only [norm_star] using T.norm_le x
  lipschitz := by
    let := D.metricSpace
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simpa only [dist_eq_norm, ← star_sub, norm_star] using T.lipschitz.dist_le_mul x y

@[simp] theorem eval_conjugate (T : D.Niltest w) (x : σ → ℤ) :
    T.conjugate.eval x = star (T.eval x) := rfl

@[simp] theorem conjugate_complexityLE (T : D.Niltest w) (p : ℝ) :
    T.conjugate.ComplexityLE p ↔ T.ComplexityLE p := Iff.rfl

end Erdos3.RationalFilteredNilmanifold.Niltest

end

section

namespace Erdos3

open scoped TensorProduct BigOperators

/-- Expansion into cyclic niltests with bounds on count, complexity and sum of coefficient
norms. -/
structure NativeNilsequenceExpansion (s N : ℕ) [NeZero N] (p : ℝ) (f : ZMod N → ℂ) where
  /-- Number of summands in the cyclic nilsequence expansion. -/
  count : ℕ
  count_bound : (count : ℝ) ≤ Real.exp p
  /-- Underlying type of the Lie algebra for each summand. -/
  L : Fin count → Type
  /-- Lie ring structure on the space attached to each summand. -/
  [lie : ∀ i, LieRing (L i)]
  /-- Rational Lie algebra structure for each summand. -/
  [algebra : ∀ i, LieAlgebra ℚ (L i)]
  /-- Dimension of the nilmanifold for each summand. -/
  dim : Fin count → ℕ
  /-- Topology on the realification of each summand's Lie algebra. -/
  [topology : ∀ i, TopologicalSpace (ℝ ⊗[ℚ] L i)]
  [topologicalAdd : ∀ i, IsTopologicalAddGroup (ℝ ⊗[ℚ] L i)]
  [continuousSMul : ∀ i, ContinuousSMul ℝ (ℝ ⊗[ℚ] L i)]
  [hausdorff : ∀ i, T2Space (ℝ ⊗[ℚ] L i)]
  /-- Rational filtered nilmanifold of degree `s` for each summand. -/
  model : ∀ i, RationalFilteredNilmanifold (L i) s (dim i)
  /-- One-variable niltest whose cyclic evaluation enters each summand. -/
  test : ∀ i, (model i).Niltest (fun _ : Unit => 1)
  complexity : ∀ i, (test i).ComplexityLE p
  /-- Complex scalar multiplying each cyclic niltest evaluation. -/
  coefficient : Fin count → ℂ
  cost : (∑ i, ‖coefficient i‖) ≤ Real.exp p
  eval : ∀ x, f x = ∑ i, coefficient i * (test i).evalCyclic N (fun _ => x)

attribute [local instance] NativeNilsequenceExpansion.lie NativeNilsequenceExpansion.algebra
  NativeNilsequenceExpansion.topology NativeNilsequenceExpansion.topologicalAdd
  NativeNilsequenceExpansion.continuousSMul NativeNilsequenceExpansion.hausdorff

namespace NativeNilsequenceExpansion

variable {s N : ℕ} [NeZero N] {p q : ℝ} {f : ZMod N → ℂ}

/-- Regard the expansion as satisfying the weaker bounds at `q ≥ p`. -/
noncomputable def mono (E : NativeNilsequenceExpansion s N p f) (hpq : p ≤ q) :
    NativeNilsequenceExpansion s N q f :=
  { E with
    count_bound := E.count_bound.trans (Real.exp_le_exp.mpr hpq)
    complexity := fun i => (E.complexity i).mono hpq
    cost := E.cost.trans (Real.exp_le_exp.mpr hpq) }

/-- Expand the conjugate of `f` by conjugating every coefficient and niltest. -/
noncomputable def conjugate (E : NativeNilsequenceExpansion s N p f) :
    NativeNilsequenceExpansion s N p (fun x => star (f x)) :=
  { E with
    test := fun i => (E.test i).conjugate
    complexity := E.complexity
    coefficient := fun i => star (E.coefficient i)
    cost := by simpa only [norm_star] using E.cost
    eval := by
      intro x
      have h := congrArg star (E.eval x)
      simpa only [star_sum, star_mul, mul_comm, RationalFilteredNilmanifold.Niltest.evalCyclic,
        RationalFilteredNilmanifold.Niltest.eval_conjugate] using h }

end NativeNilsequenceExpansion

/-- Bounded dimensions and degree-`s` expansions of all products `chi j * star (chi' k)`. -/
structure NativeVectorEquivalence {J K : Type*} [Fintype J] [Fintype K]
    (s N : ℕ) [NeZero N] (p : ℝ) (chi : J → ZMod N → ℂ) (chi' : K → ZMod N → ℂ) : Prop where
  left_dimension : (Fintype.card J : ℝ) ≤ Real.exp p
  right_dimension : (Fintype.card K : ℝ) ≤ Real.exp p
  expansion : ∀ j k, Nonempty (NativeNilsequenceExpansion s N p
    (fun x => chi j x * star (chi' k x)))

end Erdos3

end

end OAI
