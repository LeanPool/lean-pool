/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C10.Var.EndpointIn
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C10.Var.Defs
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C10.Rec.Law
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.HMat.Euler

/-! # Variational interface -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C10
open scoped RealInnerProductSpace
open OAI.NumberTheory.HeckeWeil.AR

variable {s : Kit} {Ω : Samples} {D C : Type} {a : D → C}

/-- The generalized Hessian of the rank gap minus its value at zero times the Euler correction at
`g`. -/
def Stage.euler [Finite D] (S : Stage s Ω a) (K T : S.Tpl) (g : HMat D) : QEuler D :=
  Hess.atZero (S.mass K T) - S.mass K T 0 • QEuler.corr (s.a : ℝ)⁻¹ g

namespace Reading

variable {L : Type*} [ValLat L]

/-- The horizontal degree at `x` shifted by minus `g.quad x` and restricted to the interval `[K,
T]`. -/
def hCentered (R : Reading D L) (K T : L) (g : HMat D) (x : QCol D) : Deg L ℝ :=
  ((R.h x).shift (-g.quad x)).restrict fun U => K ≤ U ∧ U ≤ T

/-- The vertical degree at `Y` shifted by minus the pairing of `g` with `Y` and restricted to `[K,
T]`. -/
def vCentered (R : Reading D L) (K T : L) (g Y : HMat D) : Deg L ℝ :=
  ((R.v Y).shift (-⟪g, Y⟫)).restrict fun U => K ≤ U ∧ U ≤ T

end Reading

/-- The law that lawful runs with endpoint data satisfy the dual variational inequality. -/
class Kit.Var (s : Kit) : Prop where
  out {Ω : Samples} {D C : Type} [Finite D] [Finite C] [Nonempty D] {a : D → C}
    {G : Sheet} [G.Length] [G.Complete]
    {r : Run s Ω a G.Cut} {R : Reading D G.Cut} {host}
    {S : Stage s Ω a} {K T : S.Tpl} {M} {f : S.Tpl → G.Cut} {g : HMat D} :
    r.Law R host → r.Contains S f → EndpointIn S K T M →
    M 0 = S.mass K T 0 • g → 0 ≤ g → g ≤ (s.a : ℝ) • 1 →
    DualVar s.a (fun x Y => S.euler K T g x.cov Y)
      (R.vCentered (f K) (f T) g) (R.hCentered (f K) (f T) g) (f K) (f T)

end OAI.NumberTheory.BSD.RADCOM.C10
