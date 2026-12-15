/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.RingTheory.Localization.Module
public import Mathlib.Algebra.Algebra.Rat
public import Mathlib.Algebra.EuclideanDomain.Int
public import Mathlib.RingTheory.PrincipalIdealDomain

/-! # Weight Lattice

Support for the physical clock synchronization theorem. -/

public section
namespace C179Ax.WeightLattice
open Module Submodule Set
variable {k ι : Type*} [Field k] [CharZero k] [Finite ι]

/-- The actual Z-lattice spanned by the finitely many ambient constants is free.
Its integer coordinate rows do not require a denominator, and its finite basis
in k remains Q-independent. A nonzero original coefficient supplies a genuinely
nonzero integer row for the selected exponential product. -/
theorem weights (c : ι → k) (h : ∃ i, c i ≠ 0) :
    ∃ (n : ℕ) (w : Fin n→k) (m : Fin n→ι→ℤ),
      LinearIndependent ℚ w ∧
      (∀ i,c i=∑ t,(m t i : k)*w t) ∧ ∃ t i,m t i≠0 := by
  classical
  let L := span ℤ (range c)
  let : Module.Finite ℤ L := Module.Finite.span_of_finite _ (Set.finite_range _)
  obtain ⟨n,b⟩ := Module.basisOfFiniteTypeTorsionFree' (R:=ℤ) (M:=L)
  let s (i : ι) : L := ⟨c i,subset_span ⟨i,rfl⟩⟩
  let w (t : Fin n) : k := (b t).val
  let m (t : Fin n) (i : ι) : ℤ := b.repr (s i) t
  have ind : LinearIndependent ℤ w :=
    b.linearIndependent.map' L.subtype (LinearMap.ker_eq_bot.mpr Subtype.val_injective)
  have rep (i) : c i=∑ t,(m t i:k)*w t := by
    calc
      c i=L.subtype (∑ t,b.repr (s i) t • b t) := congrArg L.subtype (b.sum_repr (s i)).symm
      _ = _ := by simp only [map_sum,map_smul,zsmul_eq_mul]; rfl
  refine ⟨n,w,m,(LinearIndependent.iff_fractionRing ℤ ℚ).mp ind,rep,?_⟩
  obtain ⟨i,hi⟩ := h
  by_contra! hall
  exact hi (by rw [rep i]; simp [hall])
end C179Ax.WeightLattice
