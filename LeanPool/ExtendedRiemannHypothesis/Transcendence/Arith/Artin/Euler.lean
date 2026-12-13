/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module

public import LeanPool.ExtendedRiemannHypothesis.Transcendence.Arith.Artin.Defs
public import LeanPool.ExtendedRiemannHypothesis.Transcendence.Arith.Local.Pointed
public import LeanPool.ExtendedRiemannHypothesis.Transcendence.Arith.Place.Below
public import Mathlib.LinearAlgebra.Charpoly.Basic

/-!
# Euler polynomials of Artin representations

Reverse characteristic polynomial of arithmetic Frobenius acting on
invariants under inertia. And the local ranks used in P5.
See `Local.Pointed` for the choices; independence proved elsewhere.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open Arith Local

namespace Artin

section
variable {k G : Type} [Field k] [Group G] [TopologicalSpace G]
  (A : Artin k G) (U : Subgroup G)

/-- The subspace fixed by the action of the subgroup. -/
abbrev invariants : Submodule k A.V := (A.restrict U).ρ.invariants

theorem mem_invariants {x : A.V} :
    x ∈ A.invariants U ↔ ∀ g ∈ U, A.ρ g x = x :=
  ⟨fun h g hg => h ⟨g,hg⟩, fun h g => h g g.prop⟩

/-- Action on U-invariants. -/
def onInvariants (g : G) (hg : g ∈ Subgroup.normalizer U) :
    Module.End k (A.invariants U) :=
  (A.ρ g).restrict (by
    intro x hx
    rw [mem_invariants] at hx ⊢
    intro u hu
    have huv := (Subgroup.mem_normalizer_iff''.mp hg u).mp hu
    calc
      _ = A.ρ (u*g) x := by rw [map_mul, mul_apply_eq_comp]
      _ = A.ρ (g * (g⁻¹ * u * g)) x := by simp [← mul_assoc]
      _ = _ := by rw [map_mul, mul_apply_eq_comp, hx _ huv])

/-- det(1-Xg | U-invariants). -/
def eulerWith (g : G) (hg : g ∈ Subgroup.normalizer U) : Polynomial k :=
  (A.onInvariants U g hg).charpoly.reverse

end

variable {K : IntermediateField ℚ ℂ} [NumberField K] {k : Type} [Field k]
  (A : Artin k (GK K)) (v : FinPlace K)

/-- The local Euler polynomial obtained by Frobenius acting on inertia invariants. -/
def localPoly : Polynomial k :=
  A.eulerWith (inertiaGroup v) (arithFrob v)
    (decompAt_le_normalizer K _ (arithFrobAt_mem_decompAt K _))

/-- The dimension of the invariants under the decomposition group. -/
def localRank : ℕ :=
  Module.finrank k (A.invariants (decompGroup v))

/-- Gross's r: sum of dimensions of decomposition-group invariants at p. -/
def r (p : ℕ) : ℕ := ∑ w ∈ pPlaces K p, A.localRank w

end Artin

end OAI.NumberTheory.Transcendence
