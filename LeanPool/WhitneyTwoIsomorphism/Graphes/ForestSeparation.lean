/-
Copyright (c) 2026 Sébastien Sergenton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sébastien Sergenton
-/

module

public import LeanPool.WhitneyTwoIsomorphism.Reseaux.Dirichlet

/-! # Reachability indicators for forest components -/

/- Adapted from Théorie (https://github.com/s-sergenton-boop/Theorie/tree/db42eb07057354511734f0c5d3506e827d9e0de9).
   Import paths, module visibility, proof and style adjustments for Lean Pool. -/

@[expose] public section

namespace Theorie.Reseaux

variable {E R : Type*}

/-- E4. Indicator of the component opposite to the ground. -/
noncomputable def Network.forestSeparationIndicator
    {V : Type*} [CommRing R]
    (G : Network V E) (g v : V) : R := by
  classical
  exact if G.Reaches v g then 0 else 1

/-- E4. Signed separation of an ordered pair of vertices. -/
noncomputable def Network.forestSignedSeparation
    {V : Type*} [CommRing R]
    (G : Network V E) (g a b : V) : R :=
  G.forestSeparationIndicator g a - G.forestSeparationIndicator g b

end Theorie.Reseaux
