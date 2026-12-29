/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.HeadlineLandscapeNearbyModulus
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.HeadlineDyadicEdgeReadout

/-! # Headline landscape nearby modulus wired -/

@[expose] public section

namespace PathLaws.DL

local notation "X" => {p : Fin 4 → ℝ // p 2 < p 3}
local notation "Field" => C(X, ℝ)
local notation "δ[" p "]" => (p.1 3 - p.1 2)
local notation "Center[" g "," p "]" => (g p + (p.1 0 - p.1 1)^2 / δ[p])

/-- Nearby continuity of the landscape center from the dyadic edge bounds
(DOV `P:mod-land`, `E:Ku1`). -/
theorem continuum_modulus_nearby_of_edges :
    ∃ M : ℝ, 0 < M ∧
      ∀ (B : CompactModulusDyadicBox) (K : ℤ)
        (hK : ∀ j, compactEdgeBaseExponent B j ≤ (compactEdgePower j : ℤ) * K),
      (2 : ℝ) ^ K ≤ 4 * Real.sqrt B.b →
      ∀ (f : DyadicLandscape) (g : Field), (∀ I : DyadicInterval, continuumLandscapeSlab I.val.1.val
        I.val.2.val I.property g = f I) →
      ∀ (A : ℝ), 0 ≤ A → (∀ (i : Fin 4) (n : ℕ) (e : compactEdgeFamily B K i n),
    compactEdgeIncrement B K hK i n e f ≤
      A * (compactEdgeMesh B K i e.val.1 n) ^
        (if e.val.1.val < 2 then (1 : ℝ) / 2 else (1 : ℝ) / 3) *
        ((n : ℝ) + 1) ^
          (1 / (if e.val.1.val < 2 then (2 : ℝ) else (3 : ℝ) / 2))) →
      ∀ (n : ℕ), B.ε = ((2 : ℝ) ^ (n + 1))⁻¹ →
      ∀ p q : X, (∀ i, |p.val i| ≤ B.b) → (∀ i, |q.val i| ≤ B.b) →
        B.ε ≤ δ[p] → B.ε ≤ δ[q] →
        0 < ‖p.val - q.val‖ → ‖p.val - q.val‖ ≤ B.ε ^ 3 / B.b ^ 3 →
        |Center[g,p] - Center[g,q]| ≤
          (M * A) * ‖p.val - q.val‖ ^ ((1 : ℝ) / 3) *
            (Real.log (‖p.val - q.val‖⁻¹)) ^ ((2 : ℝ) / 3) := by
  exact continuum_modulus_nearby_of_edges_of_deps compactEdgeSlab_endpoints

end PathLaws.DL
