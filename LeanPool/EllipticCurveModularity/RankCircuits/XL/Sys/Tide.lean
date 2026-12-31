/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module

public import LeanPool.EllipticCurveModularity.RankCircuits.XL.Sys.Wave
public import LeanPool.EllipticCurveModularity.RankCircuits.XL.North.Pole
public import LeanPool.EllipticCurveModularity.RankCircuits.XL.Auto.Adeles

/-! # Linear maps from p-adic coefficients into a module -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Sys

open Nat (Primes)
open North Auto Module

/-- The `ℤ_[p]`-linear maps from `QL p` to `M`. -/
abbrev Tide (p : Primes) (M : Type) [AddCommGroup M] [Module ℤ_[p] M] :=
  Wave ℤ_[p] (QL p) M

namespace Wave

variable {p : Primes} {M : Type} [AddCommGroup M] [Module ℤ_[p] M]

instance : Module ℤ_[p] (Tide p M) := deck
instance : SMulCommClass ℤ_[p] (QL p) (Tide p M) := deck_comm'
instance : SMulCommClass (QL p) ℤ_[p] (Tide p M) := deck_comm
instance : IsScalarTower ℤ_[p] (QL p) (Tide p M) := tower

theorem ink_smul (x : Tide p M) (a : ℤ_[p]) :
    algebraMap _ (QL p) a • x = a • x := algebraMap_smul _ _ _

/-- Evaluation map. -/
def sample (z : QL p) : Tide p M →ₗ[ℤ_[p]] M where
  __ := read z
  map_smul' _ _ := rfl

@[simp] theorem sample_apply (z : QL p) (x : Tide p M) : sample z x = x z := rfl

section
variable (G : Type) [Monoid G] [DistribMulAction G M] [SMulCommClass G ℤ_[p] M]

/-- The action of `G` on `Tide p M` induced by postcomposition with its action on `M`. -/
@[implicit_reducible]
def liftAction : DistribMulAction G (Tide p M) where
  smul g x := act (QL p) (DistribSMul.toLinearMap ℤ_[p] M g) x
  one_smul _ := ext fun _ => one_smul _ _
  mul_smul _ _ _ := ext fun _ => mul_smul _ _ _
  smul_zero _ := ext fun _ => smul_zero _
  smul_add _ _ _ := ext fun _ => smul_add _ _ _

end

section
variable [DistribMulAction GA M] [SMulCommClass GA ℤ_[p] M]
instance : DistribMulAction GA (Tide p M) := liftAction GA
instance : SMulCommClass GA (QL p) (Tide p M) := ⟨fun _ _ _ => rfl⟩
instance : SMulCommClass (QL p) GA (Tide p M) := ⟨fun _ _ _ => rfl⟩
instance : SMulCommClass GA ℤ_[p] (Tide p M) :=
  ⟨fun _ _ _ => ext fun _ => smul_comm _ _ _⟩
instance : SMulCommClass ℤ_[p] GA (Tide p M) := .symm _ _ _

@[simp] lemma ga_apply (g : GA) (x : Tide p M) (z) : (g • x) z = g • x z := rfl
end

section
variable [DistribMulAction GQ M] [SMulCommClass GQ ℤ_[p] M]
instance : DistribMulAction GQ (Tide p M) := liftAction GQ
instance : SMulCommClass GQ (QL p) (Tide p M) := ⟨fun _ _ _ => rfl⟩
instance : SMulCommClass (QL p) GQ (Tide p M) := ⟨fun _ _ _ => rfl⟩
instance : SMulCommClass GQ ℤ_[p] (Tide p M) :=
  ⟨fun _ _ _ => ext fun _ => smul_comm _ _ _⟩
instance : SMulCommClass ℤ_[p] GQ (Tide p M) := .symm _ _ _

@[simp] lemma gq_apply (g : GQ) (x : Tide p M) (z) : (g • x) z = g • x z := rfl
end

variable [DistribMulAction GA M] [SMulCommClass GA ℤ_[p] M]
  [DistribMulAction GQ M] [SMulCommClass GQ ℤ_[p] M]
  [SMulCommClass GQ GA M]

instance : SMulCommClass GQ GA (Tide p M) :=
  ⟨fun _ _ _ => ext fun _ => smul_comm _ _ _⟩
instance : SMulCommClass GA GQ (Tide p M) := .symm _ _ _

end Wave
end OAI.NumberTheory.RankCircuits.XL.Sys
