/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Stability.Compare.Witness
public import LeanPool.FPPFluctuations.Curvature.Stability.Box.Defs
import LeanPool.FPPFluctuations.Curvature.Stability.Compare.Geometry
import Mathlib.Tactic.Linarith

/-! A cheap replacement in one short box forces the minimum below the threshold. -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice SimpleGraph Set
open scoped NNReal ENNReal

theorem compare_part_forces_threshold {ι : Type} {src tgt : ι → Vertex 1}
    (wk : (k : ι) → (latticeGraph 1).Walk (src k) (tgt k))
    (avail : ι → Config 1 → Prop) (val : ι → Config 1 → ℝ) (U Z : Config 1 → ℝ)
    (Adm : (x y : Vertex 1) → (latticeGraph 1).Walk x y → Prop)
    (μ : PtNorm 1) (t h B L d : ℝ) (l : ℕ) (a : ℤ) (len : ℕ)
    (S : Set (Edge 1)) (hS : bandBox t h a len (L * scaleW μ l t) ⊆ S)
    (hsub : ∀ k (x y : Vertex 1) (p : (latticeGraph 1).Walk (src k) x)
      (q : (latticeGraph 1).Walk x y) (r : (latticeGraph 1).Walk y (tgt k)),
      wk k = p.append (q.append r) → x.1 = a → y.1 = a + len →
      ∀ q' : (latticeGraph 1).Walk x y, Adm x y q' →
      (∀ dd ∈ q'.darts, (⟨dd.edge, dd.edge_mem⟩ : Edge 1) ∈ S) →
      ∃ k', (∀ ω, avail k ω → avail k' ω) ∧
        ∀ ω ω' : Config 1, (∀ e ∉ S, ω e = ω' e) → ω' ≤ ω →
          val k' ω' ≤ val k ω - walkCost ω q + walkCost ω' q')
    {ω ω' : Config 1} (hagree : ∀ e ∉ S, ω e = ω' e) (hle : ω' ≤ ω)
    (havail : ∀ k, avail k ω → avail k ω')
    (hmin : ∀ k, avail k ω' → U ω' ≤ val k ω') (hZ : Z ω = Z ω')
    (hd : 3 * d < scaleR μ l t)
    (hω : ω ∈ comparePartEvent wk avail val U Z μ t h B d l a (a + len))
    (hω' : ω' ∈ boxEvent μ t h Adm B L l a len) :
    U ω' < Z ω' - d := by
  obtain ⟨hclose, k, hk, hv, x, y, p, q, r, hwalk, hx, hy, hx', hy', hc⟩ := hω
  obtain ⟨q', hAdm, hstrip, hw, hc'⟩ := hω' x y hx hy hx' hy'
  obtain ⟨k', hav, hval⟩ := hsub k x y p q r hwalk hx hy q' hAdm
    (fun dd hdd => hS (compare_walk_darts_mem_bandBox hstrip hw dd hdd))
  have hs := (hmin k' (hav _ (havail k hk))).trans (hval ω ω' hagree hle)
  have hc₀ := (abs_le.mp hclose).2
  change -(B * scaleR μ l t) ≤ (walkCost ω q : ℝ) -
    tangentLine μ t (deriv (slopeCost μ) t) (y - x) at hc
  change (walkCost ω' q' : ℝ) - tangentLine μ t (deriv (slopeCost μ) t) (y - x) ≤
    -((B + 1) * scaleR μ l t) at hc'
  linarith only [hs, hc, hc', hc₀, hd, hv, hZ]

end FPPCurvature
