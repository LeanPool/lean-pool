/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Lantern.Rays
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Lantern.Weld

/-! # Satellite actors and casts -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits
open NSA Igneous Ramp Leaf

namespace Igneous
variable {E : EC.Env}

lemma tile_satActor (t : Tile) (r : Registry E) (d w) :
    ifst (satActor t r d w) = t := by standardize; rfl

@[simp] lemma row_satActor (t : Tile) (r : Registry E) (d w) :
    ifst (isnd (satActor t r d w)) = r := by standardize; rfl

end Igneous

namespace Archive
variable (z : Archive) [z.Printer] [z.Ukulele] [z.Weld]

/-- Weld plus RMS stability along permuted rows. -/
lemma near_perm (f : HPerm (Actor z.E)) (x y : z.Cast)
    (h : ∀ t r d, z.Hum (fun w => y (f (satActor t r d w))) (fun w => x (satActor t r d w))) :
    (z.permActor f (z.enact x)).Near pressS (z.enact y) := by
  have p : (z.enact (z.shuffleCast f⁻¹ y)).Near pressS (z.enact x) := by
    apply z.near_enact
    simpa using h
  rw [← Weld.perm,z.permActor_inv] at p
  simpa using p.symm.iso (z.permActor f)

end Archive
end OAI.NumberTheory.RankCircuits
