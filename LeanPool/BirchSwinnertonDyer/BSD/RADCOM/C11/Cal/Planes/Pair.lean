/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C11.Cal.Ticket

/-!
# Plane data (active/safe)
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C11.CAL

open Filter
open scoped Topology

/-- Plane data: a desk with two tickets (active and safe) and their variances. -/
structure Pair (C : Sheet) [C.Tensor] [C.Linear KB] where
  /-- The desk of the plane pair. -/
  D : Desk C
  /-- The active and safe tickets on the desk. -/
  p : Bool → Ticket D
  /-- Active variance. -/
  v : Bool → Axis → ℝ

variable {C : Sheet} [C.Tensor] [C.Linear KB] [C.Length] [C.Complete]

namespace Pair
variable (b : Pair C)

/-- The diagonal Gram entry of ticket `j` for variable `i`. -/
def g (j i x y) := (b.p j).lot.gram i i x y

variable [C.Rectangle]

/-- Validity of a plane pair: both tickets share their data, the safe one is quiet, and energies are
bounded. -/
structure Valid (β : Beta) (G : Guard C) : Prop where
  desk : b.D.Valid β G
  valid (j) : (b.p j).Valid
  X (j k) : (b.p j).X = (b.p k).X
  Y (j k) : (b.p j).Y = (b.p k).Y
  atlas (j k) : (b.p j).atlas = (b.p k).atlas
  quiet (x a) : (b.p false).lot.g true x a = 0
  h_active (x) : (b.p true).vh x = b.v false x
  h_safe (x) : (b.p false).vh x ≤
    ((b.v false x + b.g true false x x - b.g false false x x : ℝ) : EReal)
  d_active (x) : (b.p true).vd x = b.v true x
  d_safe (x) : (b.p false).vd x ≤ 0

/-- The limit fourth moment `α((x·y)^2 + (x·x)(y·y)/2)`. -/
def moment (α : ℝ) (x y : Axis) :=
  α * ((x ⬝ᵥ y)^2 + 1/2 * (x ⬝ᵥ x) * (y ⬝ᵥ y))

/-- A sequence of valid plane pairs with vanishing variances and Gram differences and limiting
moment `α`. -/
structure Sequence (f : Filter ℕ) (β : Beta) (G : Guard C) (α : ℝ)
    (b : ℕ → Pair C) : Prop where
  valid (n) : (b n).Valid β G
  pos : 0 < α
  v (i x) : Tendsto (fun n => (b n).v i x) f (𝓝 0)
  h (x y) : Tendsto (fun n => (b n).g true false x y - (b n).g false false x y) f (𝓝 0)
  d (x y) : Tendsto (fun n => (b n).g true true x y) f (𝓝 (moment α x y))
  safe (x y) : Tendsto (fun n => ((b n).p false).defect β false x y) f (𝓝 0)
  bound (j i x) : ∃ M, ∀ᶠ n in f, (b n).g j i x x ≤ M
  mix (x y) : Tendsto (fun n => ((b n).p true).lot.gram false true x y)
    f (𝓝 (α * (x ⬝ᵥ y)^2))

end Pair
end OAI.NumberTheory.BSD.RADCOM.C11.CAL
