/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C07.D.Turn
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C07.E.Ready
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.ST.ExcessDefs
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.Eval.Specialization

/-! # Service interface for coset arguments -/

public section

namespace OAI.NumberTheory.BSD.RADCOM.ST
open Filter
open scoped Quaternion

/-- Hypothesis class supplying turns for seeded families under a coset gauge, and the related coset
statement. -/
class CosetService : Prop where
  hasTurns {W : Coh} [W.Here] [W.TorComplete] {P : GoodSet} {G H : QGroup}
    {F : PhaseRF W P G} {R : Rotation (W.evalBase P) G}
    (h : F.Seeded R) (full : F.fam.IsRF P)
    (s : CosetGauge G H) (mem : ∀ p ω, (R.h p ω : ℍ) ∈ H) :
    F.HasTurns s
  coset {W : Coh} [W.Here] [W.TorComplete] {P : GoodSet} {G : QGroup}
    {F : PhaseRF W P G} {R : Rotation (W.evalBase P) G}
    (h : F.Seeded R) (full : F.fam.IsRF P)
    (U : Ultrafilter ℝ) (hU : U.toFilter ≤ atTop)
    (H : Subgroup (Z G)) (hH : IsClosed (H : Set (Z G))) (hs : (R.σ U).support ⊆ H) :
    ∀ x, R.α x ∈ H

end OAI.NumberTheory.BSD.RADCOM.ST
