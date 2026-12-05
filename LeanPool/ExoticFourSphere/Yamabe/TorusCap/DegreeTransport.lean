/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module

public import LeanPool.ExoticFourSphere.Yamabe.TorusCap.Chambers.Labels

/-!
# Torus Cap: Degree Transport
-/

namespace ExoticFourSphere

public section

namespace Yamabe.TorusCap
open Yamabe.Monopole Yamabe.TorusCap.Chambers

/-- Interface summarizing the arithmetic/wall transport.
Think of `d` at required lifted holonomies as the exterior count in a fixed sector,
defined up to sign when integrality is available. `none` marks an unavailable count.
-/
structure DegreeTransport (d : TorusAngles → Option ℕ) : Prop where
  /-- Transport on the active labels. -/
  active : d active₂ = d active₃
  /-- Propagation of vanishing apart from those labels. -/
  inactive : (∀ t ∈ labels₂, t ≠ active₂ → (d t).getD 0 = 0) →
    ∀ t ∈ labels₃, t ≠ active₃ → (d t).getD 0 = 0

end Yamabe.TorusCap

end

end ExoticFourSphere
