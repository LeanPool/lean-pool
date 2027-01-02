/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.Unary.ProofRR.Consequences
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C14.Beacon.Lit
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.Horizontal.Jet
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.Local.Grid

/-! # Jet beacons producing lamps on curve grids -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C14.Beacon

/-- Lamp from horizontal packets, grid labels. -/
def jetLamp (W : Coh) [W.Coords] (E : Curve) (D : ℕ) (t w : ℝ) :
    Lamp W (E.grid D) where
  host := W.unary t w
  packet g a := (W.η.ob (W.unary t w)).perp (W.jet E t w g.val a)

/-- Proposition class: jet lamps shine uniformly on an orthogonal zone decomposition with torus
charts for every admissible grid level. -/
class JetBeacon : Prop where
  lamps (W : Coh) [W.Coords] (E : Curve) :
    ∃ J : ℝ, 1 ≤ J ∧ ∀ D : ℕ, [NeZero D] → E.grid D ≤ E.dyadic →
      ∃ (σ : Type) (_ : Fintype σ) (_ : Nonempty σ) (Z : σ → Zone none)
          (c : σ → Chart (E.grid D) D),
        Pairwise (Function.onFun Disjoint Z) ∧ Finset.univ.sup Z = ⊤ ∧
        ∀ t w : ℝ, 1 ≤ w → Shines J Z c w (jetLamp W E D t w)

end OAI.NumberTheory.BSD.RADCOM.C14.Beacon
