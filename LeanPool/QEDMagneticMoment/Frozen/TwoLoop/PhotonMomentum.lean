/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Modified from QED-dev for Lean Pool. -/

module

public import LeanPool.QEDMagneticMoment.Frozen.WickModel.Line
public import LeanPool.QEDMagneticMoment.Frozen.WickModel.PhotonLineHead
public import Mathlib.GroupTheory.Perm.Cycle.Basic
public import Mathlib.GroupTheory.Perm.Sign
public import Mathlib.Logic.Relation
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! # `photonMomentum₂` in the two-loop model -/

@[expose] public section

open Complex

namespace QED.WickModel

open scoped Classical in
/-- (T₆) The momentum flowing into the vertex of the photon field `a` through `a`, for the line
momenta `k`: `kIn j` if `a` is contracted with the external `A(zⱼ)`, and otherwise the momentum of
its photon line, counted positively at the line's head and negatively at its tail. With `k` the
routing (X₂₂) it is (X₂₄). -/
noncomputable def photonMomentum₂ {nf nA N : ℕ} {κ : Fin N → Wick.VertexKind}
    (C : Contraction nf nA κ) (kIn : Fin nA → Fin 4 → ℝ) (k : Line C → Fin 4 → ℝ)
    (a : Wick.PhotonSlot κ) : Fin 4 → ℝ :=
  (∑ j, if C.val.2 (.inl j) = .inr a then kIn j else 0) +
    ∑ g : PhotonLine C, ((if g.head = a then k (.inr g) else 0)
      - (if g.val = a then k (.inr g) else 0))

end QED.WickModel

end
