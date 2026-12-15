/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Conditioning

/-!
# Auxiliary lemma for `localMajorant`

Merging along a region `I` with a second world `y'` after merging along `I` with a first world `y`
forgets `y`
(`mergeWorld_mergeWorld_right`). Hence a function of `mergeWorld I x ·` is exactly `I`-local.
-/

@[expose] public section

namespace AhlbergHoffman.Strict.Improvement

/-- Resampling outside `I` twice is the same as resampling once. -/
theorem mergeWorld_mergeWorld_right {U : PrivateField} {Λ : Type} (I : Set Plane) (x y y' : World U
  Λ) :
    mergeWorld I (mergeWorld I x y) y' = mergeWorld I x y' := by
  classical
  unfold mergeWorld
  refine Prod.ext (funext fun e => ?_) (funext fun ℓ => Prod.ext (funext fun i => ?_) (funext fun e
    => ?_))
  · by_cases h : edgeMidpoint e ∈ I
    · simp only [h, ite_true]
    · simp only [h, ite_false]
  · by_cases h : U.location i ∈ I
    · simp only [h, ite_true]
    · simp only [h, ite_false]
  · by_cases h : edgeMidpoint e ∈ I
    · simp only [h, ite_true]
    · simp only [h, ite_false]

end AhlbergHoffman.Strict.Improvement
