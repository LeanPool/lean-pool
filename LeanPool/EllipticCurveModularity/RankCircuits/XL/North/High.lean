/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module
public import LeanPool.EllipticCurveModularity.RankCircuits.XL.North.Global
import Mathlib.Analysis.Normed.Field.Dense
import Mathlib.Analysis.Normed.Field.Instances

/-! An auxiliary complete field. -/

public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.North.Over
open Function Filter Topology

variable (p : Nat.Primes)

namespace Aux
open UniformSpace

/-- The completion of `QL p`. -/
def Cap : Type := Completion (QL p)

@[no_expose] instance : NontriviallyNormedField (Cap p) := by
    unfold Cap
    constructor
    obtain ⟨x,h⟩ := NontriviallyNormedField.non_trivial (α := QL p)
    exact ⟨x, by simpa⟩

@[no_expose] instance : NormedAlgebra (QL p) (Cap p) :=
  inferInstanceAs (NormedAlgebra (QL p) (Completion (QL p)))

instance : CompleteSpace (Cap p) := inferInstanceAs (CompleteSpace (Completion (QL p)))
instance : IsUltrametricDist (Cap p) := IsUltrametricDist.of_normedAlgebra (QL p)

/-- The canonical map from `QL p` to its completion `Cap p`. -/
abbrev i := algebraMap (QL p) (Cap p)

lemma dense_i : DenseRange (i p) := Completion.denseRange_coe

instance : CharZero (Cap p) :=
  (RingHom.charZero_iff (i p).injective).mp inferInstance

instance : IsAlgClosed (Cap p) := IsAlgClosed.of_denseRange (dense_i p)

private lemma isom (g : GLoc p) : Isometry g.toAlgHom.toRingHom := isometry_gloc g

/-- The extension of a Galois automorphism of `QL p` to the completion `Cap p`. -/
def climb (g : GLoc p) : Cap p →+* Cap p :=
  Completion.mapRingHom g.toAlgHom.toRingHom (isom p g).continuous

lemma climb_i (g : GLoc p) (x : QL p) : climb p g (i p x) = i p (g x) :=
  Completion.mapRingHom_coe (isom p g).continuous x

lemma climb_isometry (g : GLoc p) : Isometry (climb p g) :=
  Completion.isometry_mapRingHom (isom p g)

end Aux
end OAI.NumberTheory.RankCircuits.XL.North.Over
