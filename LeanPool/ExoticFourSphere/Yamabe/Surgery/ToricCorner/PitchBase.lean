/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module

public import LeanPool.ExoticFourSphere.Yamabe.Surgery.ToricCorner.Labels
public import LeanPool.ExoticFourSphere.Yamabe.Surgery.ToricCorner.PitchScale

/-!
# Toric Corner: Pitch Base
-/

namespace ExoticFourSphere

public noncomputable section
namespace Yamabe.Surgery.ToricCorner

/-- Seam pitch at thick transverse momentum. Same for ordinary and special
rays. -/
@[expose] def PitchClass.base (p : PitchClass) (S R : ℝ) : ℝ :=
  match p with
  | .deep => 3 * thin R S
  | _ => thin R 1

lemma PitchClass.base_pos (p : PitchClass) (S R : ℝ) : 0 < p.base S R := by
  cases p <;> simp [PitchClass.base, thin_pos]

lemma PitchClass.base_eq_of_ne_deep {p : PitchClass} (hp : p ≠ .deep) (S R : ℝ) :
    p.base S R = thin R 1 := by
  cases p <;> first | rfl | contradiction

end Yamabe.Surgery.ToricCorner

end

end ExoticFourSphere
