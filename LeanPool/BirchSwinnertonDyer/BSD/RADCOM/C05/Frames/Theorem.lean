/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C05.Frames.Defs
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C05.Frames.Gain
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C05.Frames.Select

/-! # Main theorem for Gaussian frames -/

namespace OAI.NumberTheory.BSD.RADCOM.Frames

universe u v w

public theorem frames : Claim.{u,v,w} := by
  intro l hl κ A valid g hi
  let u : Line := ⟨l,hl⟩
  obtain ⟨m,p,hp⟩ := (hi.strong u).central
  obtain ⟨q,hq⟩ := hp.ready
  obtain ⟨M,hM⟩ := hq.select
  exact ⟨_, M, hq.alpha_pos, fun m _ S hs => ⟨_, hM m S hs⟩⟩

end OAI.NumberTheory.BSD.RADCOM.Frames
