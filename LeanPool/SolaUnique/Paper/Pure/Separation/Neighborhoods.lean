/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Frozen.Basic.Len
public import LeanPool.SolaUnique.Frozen.Basic.ProblemCarrier
public import Mathlib.Basic.ENNReal.Inv
public import Mathlib.Data.Fintype.Basic

/-!
# Disjoint neighbourhoods of the compact pieces (`lem:separation#neighborhoods`)

Lemma
`lem:separation`, with the convention `dist(x, ∅) = +∞`: for pairwise disjoint compact
`K¹, …, K⁴ ⊂ 𝓜`, "let `δ₀ ∈ (0,∞]` be the minimum of the mutual distances of the nonempty sets
among `K¹, …, K⁴`, and set `𝒩ⁱ := {x ∈ 𝓜: dist(x, Kⁱ) < δ₀/3}`; these sets are relatively open
in `𝓜` and pairwise disjoint."

Two definitions; the characterization theorem `separationNbhd_spec` is in
`PLaplace.Paper.Pure.Separation.Neighborhoods.Spec`. Distances are Euclidean (frozen `len`) and take
values in `ℝ≥0∞`: `dist(x, A) = ⨅_{y ∈ A} |x - y|`, which is `⊤` for empty `A`, the source's
convention; the minimum over pairs of distinct indices of these infima is `⊤` when fewer than two
pieces are nonempty, which is the value `∞` the source allows. Sets in `𝓜` are subsets of the
subtype `↥(P.carrier Ω)`, so "relatively open" is openness in the subtype.

The definitions take compactness and pairwise disjointness of the pieces as hypotheses.
The separation distance is an infimum, and the neighborhoods are strict sublevel sets.
-/

@[expose] public section

namespace PLaplace.Paper

/-- `lem:separation#neighborhoods`: `δ₀`, the minimum of the mutual Euclidean
distances of the nonempty pieces among `K¹, …, K⁴`, in `(0, ∞]`. -/
noncomputable def separationGap {n : ℕ} (P : Problem) (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (K : Fin 4 → Set ↥(P.carrier Ω)) (_hK : ∀ i, IsCompact (K i))
    (_hdisj : Pairwise (Function.onFun Disjoint K)) : ENNReal :=
  ⨅ (i : Fin 4) (j : Fin 4) (_ : i ≠ j) (x ∈ K i) (y ∈ K j),
    ENNReal.ofReal (len ((x : Fin n → ℝ) - (y : Fin n → ℝ)))

/-- `lem:separation#neighborhoods`: `𝒩ⁱ = {x ∈ 𝓜 : dist(x, Kⁱ) < δ₀/3}`. -/
def separationNbhd {n : ℕ} (P : Problem) (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (K : Fin 4 → Set ↥(P.carrier Ω)) (hK : ∀ i, IsCompact (K i))
    (hdisj : Pairwise (Function.onFun Disjoint K)) (i : Fin 4) : Set ↥(P.carrier Ω) :=
  {x | (⨅ y ∈ K i, ENNReal.ofReal (len ((x : Fin n → ℝ) - (y : Fin n → ℝ)))) <
    separationGap P Ω K hK hdisj / 3}

end PLaplace.Paper

end
