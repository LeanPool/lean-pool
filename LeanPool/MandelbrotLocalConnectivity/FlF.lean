/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.FlC

/-!
# The filled annular cover: statement

`notes-review/Bounds-blueprint.md`, package A6a. `FillExists` is only stated here, so that files
can take it as a hypothesis without the import of the proof. It is proved in `FlM`: `fillExists :
FillExists`.
-/

@[expose] public section

open Set

namespace MLC.Fl

/--
**A6a.** The annular cover of `U ∖ 𝒦` at `K` can be filled in. OPEN; plan: welding with
`Mr.smoothMRMT`.
-/
def FillExists : Prop :=
  ∀ (U 𝒦 K : Set ℂ) (h : ℝ) (P : ℂ → ℂ),
    IsOpen U →
      IsConnected U →
        Bornology.IsBounded U →
          IsCompact 𝒦 →
            𝒦 ⊆ U →
              K ⊆ 𝒦 →
                IsCompact K →
                  IsConnected K →
                    IsPreconnected Kᶜ →
                      K.Nontrivial →
                        IsClosed (𝒦 \ K) →
                          Height.AnnularCover U 𝒦 K h P →
                            CoverFacts.AC K (U \ 𝒦) P h →
                              ∃ D K' ρ E, Filled U 𝒦 K h P D K' ρ E

end MLC.Fl
