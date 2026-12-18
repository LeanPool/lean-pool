/-
Copyright (c) 2026 Vasily Ionin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ionin
-/
-- Modified by Lean Pool for this import.
module

public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.Plan

/-!
# An essential plan contains an edge

Without source edges the target has no letters by surjectivity.
Every face must contain a position with a letter, so the target has
no disks either and consists only of its bouquet point.
-/

@[expose] public section

namespace WhiteheadDirect.Plan.Space
universe u

variable {V E L J R K : Type} {W : Plan V E L J R K}

theorem hasEdge (S : W.Space.{u}) (ess : ¬ S.f.Nullhomotopic) : Nonempty E := by
  by_contra he
  have noLetter (l : L) : False := by
    obtain ⟨e, _⟩ := W.onto l
    exact he ⟨e⟩
  have point (y : S.B.stage.carrier) : y = S.B.pt.val := by
    obtain ⟨x|⟨j, z⟩, rfl⟩ := S.B.disks.quotient.surjective y
    · obtain ⟨_|⟨l, t⟩, rfl⟩ := S.B.b.quotient.surjective x
      · rfl
      · exact (noLetter l).elim
    · obtain ⟨p, _⟩ := W.cycle.nonempty j
      exact (noLetter (W.start p).1).elim
  have hf : S.f = ContinuousMap.const _ S.B.pt.val := ContinuousMap.ext fun x => point (S.f x)
  exact ess ⟨S.B.pt.val, hf ▸ ContinuousMap.Homotopic.refl _⟩

end WhiteheadDirect.Plan.Space
