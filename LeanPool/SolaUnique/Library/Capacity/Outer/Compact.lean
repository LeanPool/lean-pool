/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Library.Capacity.Outer.Defs

/-!
# The condenser capacity of a compact set

On every open `D`, the condenser capacity `condenser D p K` of a compact `K ⊆ D` equals its smooth
near-obstacle gradient cost `smoothCost D p K`. For `≤`, every admissible test for `K`, with its
open set `G`, is admissible for every compact `K' ⊆ G`, and `G` is admissible in the outer
infimum; for `≥`, `K` itself is one of the compact sets `K' ⊆ G` in the supremum.
-/

public section

open MeasureTheory
open scoped ContDiff ENNReal

namespace PLaplace.Capacity

/-- On every open `D`, the condenser capacity of a compact `K ⊆ D` is its smooth near-obstacle
gradient cost. -/
theorem condenser_eq_smoothCost {n : ℕ} {p : ℝ} [Fact (1 ≤ p)] (hp : 1 < p)
    (D : TopologicalSpace.Opens (Fin n → ℝ)) {K : Set (Fin n → ℝ)} (hK : IsCompact K)
    (hKD : K ⊆ (D : Set (Fin n → ℝ))) :
    condenser D p K = smoothCost D p K := by
  -- Neither `1 < p` nor `K ⊆ D` is needed: the identity is pure order theory.
  have _ := hp
  have _ := hKD
  apply le_antisymm
  · -- An admissible test for `K`, with its open set `G`, serves every compact `K' ⊆ G`.
    conv_rhs => unfold smoothCost
    refine le_iInf fun φ => le_iInf fun hφ => le_iInf fun hc => le_iInf fun hts =>
      le_iInf fun hG => ?_
    obtain ⟨G, hGo, hKG, hGD, h1⟩ := hG
    refine iInf_le_of_le G <| iInf_le_of_le hGo <| iInf_le_of_le hKG <| iInf_le_of_le hGD ?_
    refine iSup_le fun K' => iSup_le fun _ => iSup_le fun hK'G => ?_
    unfold smoothCost
    exact iInf_le_of_le φ <| iInf_le_of_le hφ <| iInf_le_of_le hc <| iInf_le_of_le hts <|
      iInf_le_of_le ⟨G, hGo, hK'G, hGD, h1⟩ le_rfl
  · -- `K` itself is one of the compact sets in each supremum.
    unfold condenser
    exact le_iInf fun G => le_iInf fun _ => le_iInf fun hKG => le_iInf fun _ =>
      le_iSup_of_le K <| le_iSup_of_le hK <| le_iSup_of_le hKG le_rfl

end PLaplace.Capacity

end
