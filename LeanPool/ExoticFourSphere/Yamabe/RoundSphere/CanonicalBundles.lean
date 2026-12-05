/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module

public import LeanPool.ExoticFourSphere.Yamabe.Clutching.CanonicalBundle

/-!
# Round Sphere: Canonical Bundles
-/

namespace ExoticFourSphere


public section

namespace Yamabe.RoundSphere.RoundGeometry

open Manifolds Monopole

venue X E4
variable {P : Bundle X SO4}

instance fact_canonical_good (r : RoundGeometry P) (n : Fin 3 → ℤ) : Fact
    ((r.canonical n).Regular ⊤) :=
  ⟨r.canonical_good n⟩

end Yamabe.RoundSphere.RoundGeometry

end

end ExoticFourSphere
