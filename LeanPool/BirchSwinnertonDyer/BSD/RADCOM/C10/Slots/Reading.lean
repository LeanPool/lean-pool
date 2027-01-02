/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Pressure.Defs
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.HMat.Analysis

/-! # Slot readings: visibility and degree functions -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C10

open scoped RealInnerProductSpace

/-- A reading: a visibility predicate and a degree function for each probe column. -/
structure Reading (D : Type) (L : Type*) where
  /-- The visibility predicate on lattice elements. -/
  Visible : L → Prop
  /-- The real degree function for each probe column. -/
  h : QCol D → Deg L ℝ

namespace Reading

variable {D : Type} {L : Type*} (R : Reading D L)

/-- Regular vertical cut. -/
structure OK (A : L) : Prop where
  visible : R.Visible A
  reg (x) : (R.h x).Reg A

/-- Vertical degree form on regular cuts. -/
def q (A : L) : HMat D :=
  Classical.epsilon fun Q => ∀ x, Q.quad x = (R.h x).deg A

/-- The vertical degree function of the reading, with regularity `R.OK` and values `R.q`. -/
def vertical : Deg L (HMat D) where
  Reg := R.OK
  deg := R.q

/-- Positive-test scalarization (`Y` will be nonnegative). -/
def v (Y : HMat D) : Deg L ℝ :=
  R.vertical.map (fun Q => ⟪Q, Y⟫)

/-- The property that the quadratic form of `R.q A` at `x` equals the degree `(R.h x).deg A`. -/
def Quadratic : Prop :=
  ∀ ⦃A⦄, R.OK A → ∀ x, (R.q A).quad x = (R.h x).deg A

variable [Lattice L] [OrderBot L] [TopologicalSpace L]

/-- The conditions on a reading under `host`: visible cuts form a closed lattice and degrees are
full and nonpositive. -/
structure Input (host : L) : Prop where
  visible_le {A} : R.Visible A → A ≤ host
  visible_host : R.Visible host
  visible_bot : R.Visible ⊥
  visible_sup {A B} : R.Visible A → R.Visible B → R.Visible (A ⊔ B)
  visible_inf {A B} : R.Visible A → R.Visible B → R.Visible (A ⊓ B)
  visible_closed : IsClosed {A | R.Visible A}
  full (x) : (R.h x).FullOn host
  deg_nonpos {x A} : (R.h x).Reg A → (R.h x).deg A ≤ 0
  deg_host (x) : (R.h x).deg host = 0
  reg_smul {A} {c : ℝ} : R.Visible A → 0 < c →
    ∀ x, ((R.h (c • x)).Reg A ↔ (R.h x).Reg A)
  deg_smul {x A} {c : ℝ} : R.Visible A → (R.h x).Reg A → 0 < c →
    (R.h (c • x)).deg A = c ^ 2 * (R.h x).deg A

/-- A reading satisfying the input conditions, quadraticity and density of admissible cuts among
visible ones. -/
structure Law (host : L) : Prop extends R.Input host where
  quadratic : R.Quadratic
  dense {A} : R.Visible A → A ∈ closure {B | R.OK B}

end Reading
end OAI.NumberTheory.BSD.RADCOM.C10
