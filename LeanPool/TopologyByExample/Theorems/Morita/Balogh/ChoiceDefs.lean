/-
Copyright (c) 2026 Lucas Wiman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lucas Wiman
-/
module

public import LeanPool.TopologyByExample.Theorems.Morita.Balogh.NbhdBase

/-!
# Balogh's spaces: the system of complete neighbourhoods (definitions)

Balogh's construction fixes, for every point `x` and every index `γ < κ`, a complete
neighbourhood `V_γ(x)` with two properties:

* (N-1) the `γ`th neighbourhood of every point uses the `γ`th chosen stage `ξs γ`;
* (N-2) if `β` is a column whose controlling triple is valid and lies below `β`, `x` lies in the
  set `A_β`, and the stage `θ` is used by some neighbourhood of `x`, then for every `μ` the stage
  `θ` is used by some neighbourhood of the point `(β, μ)`.

This file states the interface: the index type `Kap κ` (the initial ordinal of `κ` as a type)
and the structure `NbhdSystem κ ξs` of such systems. Its existence is proved in
`TopologyByExample.OpenProblems.Solutions.Morita.Balogh.Choice`.

## References

* Z. Balogh, Nonshrinking open covers and K. Morita's duality conjectures, Topology Appl. 115
  (2001) 333–341, §3 (the neighbourhoods `V_γ(x)` with (N-1) and (N-2)).

This file was written by Claude (Anthropic's AI model) working under the direction of
Lucas Wiman (lucaswiman).
-/

@[expose] public section

namespace TopologyByExample.Morita.Balogh

/-- κ-indexing type: the initial ordinal of κ as a type. -/
abbrev Kap (κ : Cardinal.{0}) : Type := κ.ord.ToType

/-- A system of complete neighbourhoods with Balogh's properties (N-1) and (N-2), for the
stages `ξs`. -/
structure NbhdSystem (κ : Cardinal.{0}) (ξs : Kap κ → Stage κ) where
  /-- The datum of the `γ`th neighbourhood `V_γ(x)` of `x`. -/
  d : Kap κ → Pt κ → NbhdData κ
  /-- Every datum is valid at its point. -/
  valid : ∀ γ x, (d γ x).Valid x
  /-- Every neighbourhood is complete. -/
  complete : ∀ γ x, (d γ x).Complete x
  /-- (N-1): the `γ`th neighbourhood uses the stage `ξs γ`. -/
  n1 : ∀ γ x, ξs γ ∈ (d γ x).t1
  /-- (N-2): stages used at points of `A_β` are used at every point of column `β`. -/
  n2 : ∀ (β : Col κ), (ctrl κ β).Valid → (∀ α ∈ (ctrl κ β).A0, α < β) →
    ∀ (x : Pt κ), x.1 ∈ (ctrl κ β).A0 → ∀ γ θ, θ ∈ (d γ x).t1 →
    ∀ μ : Omega1, ∃ γ', θ ∈ (d γ' (β, μ)).t1

end TopologyByExample.Morita.Balogh
