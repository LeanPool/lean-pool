/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module
public import Mathlib.NumberTheory.Padics.ProperSpace
public import LeanPool.EllipticCurveModularity.RankCircuits.XL.Seed.NFBridge
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

/-! # Ground fields, their algebraic closures and Galois groups -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.LT
open XL Seed North Filter Topology

open scoped Classical in
/-- An index for the places of `ℚ`: `none` for the real place and `some p` for the prime `p`. -/
abbrev Row := Option Nat.Primes

open scoped Classical in
/-- The completion of `ℚ` at row `r`: `ℝ` or `ℚ_[p]`. -/
abbrev Ground (r : Row) : Type :=
  match r with
  | none => ℝ
  | some p => ℚ_[p]

open scoped Classical in
/-- The algebraically closed field over `Ground r`: `ℂ` or `QL p`. -/
abbrev Air (r : Row) : Type :=
  match r with
  | none => ℂ
  | some p => QL p

variable (r : Row)

open scoped Classical in
instance : NontriviallyNormedField (Ground r) :=
  match r with
  | none => inferInstanceAs (NontriviallyNormedField ℝ)
  | some p => inferInstanceAs (NontriviallyNormedField ℚ_[p])

open scoped Classical in
instance : NontriviallyNormedField (Air r) :=
  match r with
  | none => inferInstanceAs (NontriviallyNormedField ℂ)
  | some p => inferInstanceAs (NontriviallyNormedField (QL p))

open scoped Classical in
instance : NormedAlgebra (Ground r) (Air r) :=
  match r with
  | none => inferInstanceAs (NormedAlgebra ℝ ℂ)
  | some p => inferInstanceAs (NormedAlgebra ℚ_[p] (QL p))

open scoped Classical in
instance : ProperSpace (Ground r) := by cases r <;> dsimp [Ground] <;> infer_instance
open scoped Classical in
instance : CharZero (Ground r) := by cases r <;> dsimp [Ground] <;> infer_instance
open scoped Classical in
instance : CharZero (Air r) := by cases r <;> dsimp [Air] <;> infer_instance
open scoped Classical in
instance : Algebra.IsAlgebraic (Ground r) (Air r) := by
    cases r <;> dsimp [Air, Ground] <;> infer_instance
open scoped Classical in
instance : IsAlgClosed (Air r) := by cases r <;> dsimp [Air] <;> infer_instance

open scoped Classical in
/-- The Borel σ-algebra on `ℚ_p`. -/
scoped instance measurableSpacePadic (p : ℕ) [Fact p.Prime] : MeasurableSpace ℚ_[p] := borel _
open scoped Classical in
scoped instance (p : ℕ) [Fact p.Prime] : BorelSpace ℚ_[p] := ⟨rfl⟩

open scoped Classical in
/-- The Borel σ-algebra on the ground field of a row. -/
scoped instance measurableSpaceGround : MeasurableSpace (Ground r) := borel _
open scoped Classical in
scoped instance : BorelSpace (Ground r) := ⟨rfl⟩

open scoped Classical in
lemma Ground.dense : DenseRange (fun x : ℚ => (x : Ground r)) := by
  cases r with
  | none => exact Rat.denseRange_cast (𝕜:=ℝ)
  | some p => exact Padic.denseRange_ratCast p

open scoped Classical in
/-- The Galois group of `Air r` over `Ground r`. -/
abbrev GalAir := Gal(Air r/Ground r)

open scoped Classical in
lemma Air.fixed (x : Air r) :
    (∃ y, algebraMap (Ground r) (Air r) y = x) ↔ ∀ g : GalAir r, g x = x := by
  have : IsAlgClosure (Ground r) (Air r) := ⟨inferInstance,inferInstance⟩
  exact InfiniteGalois.mem_range_algebraMap_iff_fixed x

open scoped Classical in
/-- The homomorphism from the local Galois group at row `r` to the global group `GQ`. -/
def airLoc : GalAir r →* GQ :=
  match r with
  | some p => loc p
  | none => resC.comp (AlgEquiv.restrictScalarsHom ℚ)

open scoped Classical in
/-- The chosen embedding of the global algebraic field `QB` into `Air r`. -/
def liftAir : QB →+* Air r :=
  match r with
  | some p => via p
  | none => arch

open scoped Classical in
lemma lift_airLoc (g : GalAir r) (x : QB) : liftAir r (airLoc r g x) = g (liftAir r x) := by
  cases r
  · exact arch_resC (g.restrictScalars ℚ) x
  · exact via_loc _ g x

variable {r}

open scoped Classical in
lemma galAir_arch (g : GalAir none) : g = 1 ∨ g = Complex.conjAe := by
  rcases Complex.real_algHom_eq_id_or_conj g.toAlgHom with h|h
  · exact Or.inl (AlgEquiv.coe_toAlgHom_injective h)
  · exact Or.inr (AlgEquiv.coe_toAlgHom_injective h)

open scoped Classical in
lemma norm_galAir (g : GalAir r) (x : Air r) : ‖g x‖ = ‖x‖ := by
  cases r
  · rcases galAir_arch g with rfl|rfl <;> simp
  · exact norm_gloc g x

open scoped Classical in
@[simp] lemma airLoc_some (p : Nat.Primes) : airLoc (some p) = loc p := rfl
open scoped Classical in
@[simp] lemma liftAir_some (p : Nat.Primes) : liftAir (some p) = via p := rfl
open scoped Classical in
@[simp] lemma liftAir_none : liftAir none = arch := rfl
open scoped Classical in
lemma airLoc_conj : airLoc none Complex.conjAe = conjInf := rfl

end OAI.NumberTheory.RankCircuits.LT
