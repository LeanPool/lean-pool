/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module

public import LeanPool.ExtendedRiemannHypothesis.Clock.JobSuccess
public import LeanPool.ExtendedRiemannHypothesis.Reflection.Fan.Splitting

import LeanPool.ExtendedRiemannHypothesis.Clock.Formula.Theorem
import LeanPool.ExtendedRiemannHypothesis.Clock.Geometry.Theorem
import LeanPool.ExtendedRiemannHypothesis.Clock.Integer.Realization
import LeanPool.ExtendedRiemannHypothesis.Clock.Peel.Job
import LeanPool.ExtendedRiemannHypothesis.Clock.Tag.Job
import LeanPool.ExtendedRiemannHypothesis.Reflection.Fan.Tree
import LeanPool.ExtendedRiemannHypothesis.Resonance.Birth.Can

/-!
# Putting together a clock job

* Fan and timings by geometry.
* Correction formula by the ordered factorization, interpolation and efficiency arguments.
* Compute integrally. For this step we assume splitting is available.
* On the computation trace, derive both tag and peel guarantees.
-/

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock

/-- The job theorem, assuming the fan split theorem. -/
public theorem jobThm (split : Fan.SplittingThm) : JobThm := by
  intro K _ _
  obtain ⟨b, h⟩ := realization split K
  refine ⟨b, ?_⟩
  intro p hb γ η pos le S j held small
  obtain ⟨n, fan, time, ends, card, span, ⟨_, peel⟩, speed⟩ := j.toPitch.exists_geometry
  obtain ⟨e, he⟩ := formulaThm p time card span
  obtain ⟨walls, hw, run⟩ := h p hb fan card he ends pos le S j.letter j.y small.2 small.1
  obtain ⟨speed⟩ := speed walls hw
  refine run.weaken fun T f r hr => ?_
  have held' := held.comap f f.map
  have tr := hr.2
  rw [← show (j.comap f).letter = (fun l => j.letter l ∘ f) from funext (j.comap_letter f)] at tr
  exact ⟨hr.1, (j.comap f).tag speed he held' tr,
    (j.comap f).peel (fun _ i _ h h' => fan.unique h (fan.inside_subset_cover i h'))
      peel hw he held' tr⟩

end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock
