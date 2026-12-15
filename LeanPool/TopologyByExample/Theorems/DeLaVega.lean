/-
Copyright (c) 2026 Lucas Wiman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lucas Wiman
-/
module

public import LeanPool.TopologyByExample.Theorems.DeLaVega.ClosingOff
public import LeanPool.TopologyByExample.Theorems.DeLaVega.VanMill
public import LeanPool.TopologyByExample.OpenProblems.TopologicalGroups

/-!
# Homogeneous compacta of countable tightness have at most `𝔠` points

Problem TBE-OP-0080 asks whether every compact Hausdorff homogeneous space of countable tightness
has cardinality at most `𝔠`, as Arhangel'skii conjectured (the conjecture is recorded in Comfort's
chapter of *Open Problems in Topology* (1990), p. 320). The answer is yes, by R. de la Vega
(Topology Appl. 153 (2006); arXiv:math/0501076). His preprint proves exactly this countable case;
the journal version states the general bound `|X| ≤ 2 ^ t(X)` for homogeneous compacta.

De la Vega's proof uses elementary submodels. We follow instead the closing-off version of
Arhangel'skii, van Mill and Ridderbos (Houston J. Math. 33 (2007), Section 3), for `κ = ω`:

1. (`exists_isClosed_isGδ_subset_closure_countable`, Juhász's lemma, with our own proof by a free
   sequence of length `ω₁`) a compact Hausdorff space of countable tightness has a nonempty closed
   `G_δ` set inside the closure of a countable set; by homogeneity every point lies in one.
2. (`exists_dense_mk_le_continuum`) closing off over `ω₁`, using pseudobases of size `𝔠` on closed
   subspaces of density at most `𝔠` (`exists_pseudobase`, `mk_range_inter_le`), the space has a
   dense subset of at most `𝔠` points;
3. (`mk_le_continuum_of_dense`, van Mill's counting argument) with Šapirovskii's theorem that points
   of countably tight compacta have countable `π`-character, the closure of each countable set has
   at most `𝔠` points, and so does the space.

## Main results

* `mk_le_continuum_of_isHomogeneousSpace`: a homogeneous compact Hausdorff space of countable
  tightness has at most `𝔠` points.
* `proved`: the problem statement.

De la Vega's arXiv preprint and the paper of Arhangel'skii, van Mill and Ridderbos were read
directly in writing these files; the journal version of de la Vega's paper was not.

This file was written by Claude (Anthropic's AI model) working under the direction of
Lucas Wiman (lucaswiman).
-/

@[expose] public noncomputable section

open Set
open Cardinal hiding univ

namespace TopologyByExample.OpenProblems.Solutions.TbeOp0080

/-- **De la Vega's theorem for countable tightness.** A homogeneous compact Hausdorff space of
countable tightness has at most `𝔠` points. -/
theorem mk_le_continuum_of_isHomogeneousSpace {X : Type} [TopologicalSpace X] [CompactSpace X]
    [T2Space X] [CountablyTightSpace X] (hX : IsHomogeneousSpace X) : #X ≤ 𝔠 := by
  rcases isEmpty_or_nonempty X with hE | ⟨⟨x₀⟩⟩
  · simp
  obtain ⟨D, hD, hdense⟩ :=
    exists_dense_mk_le_continuum x₀ (exists_mem_isClosed_isGδ_subset_closure_countable hX)
  exact mk_le_continuum_of_dense hX hD hdense

/-- **TBE-OP-0080** holds: every compact Hausdorff homogeneous space of countable tightness has
cardinality at most `𝔠`. -/
theorem proved : TopologicalGroups.ArhangelskiiCompactHomogeneousCountablyTightCardLeC :=
  fun _ _ _ _ hX _ ↦ mk_le_continuum_of_isHomogeneousSpace hX

end TopologyByExample.OpenProblems.Solutions.TbeOp0080
