/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.HeadlineDyadicExtension
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.HeadlineDyadicEdgeReadout
public import LeanPool.KPZDirectedLandscape.PathLaws.KolmogorovChentsov.AnisotropicClippedMeshChaining

/-! # Headline dyadic extension wired -/

@[expose] public section

open MeasureTheory

namespace PathLaws.DL

local notation "Field" => C({p : Fin 4 → ℝ // p 2 < p 3}, ℝ)

/-- DOV lines 2680 and 2735: the rational-core criterion yields the
measurable continuum extension. The omitted pre-extension step uses the
clipped `L:levy-est` argument and compact edge slab readout; `P:mod-land`
supplies the related duration-coordinate modulus argument. -/
theorem exists_continuumDyadicExtension_of_edge_bounds
    (P : ProbabilityMeasure DyadicLandscape) (hEdges : (∃ C D : ℝ, 0 < C ∧ 0 < D ∧ ∀ B :
      CompactModulusDyadicBox,
    ∃ (K : ℤ) (hK : ∀ j, compactEdgeBaseExponent B j ≤ (compactEdgePower j : ℤ) * K),
      Real.sqrt B.H ≤ (2 : ℝ) ^ K ∧ (2 : ℝ) ^ K ≤ 4 * Real.sqrt B.b ∧
      ∃ A : DyadicLandscape → ℝ, Measurable A ∧ (∀ f, 0 ≤ A f) ∧
        (∀ᵐ f ∂(P).toMeasure, (∀ (i : Fin 4) (n : ℕ) (e : compactEdgeFamily (B) (K) i n),
    compactEdgeIncrement (B) (K) (hK) i n e (f) ≤
      (A (f)) * (compactEdgeMesh (B) (K) i e.val.1 n) ^
        (if e.val.1.val < 2 then (1 : ℝ) / 2 else (1 : ℝ) / 3) *
        ((n : ℝ) + 1) ^
          (1 / (if e.val.1.val < 2 then (2 : ℝ) else (3 : ℝ) / 2)))) ∧
        ∀ m : ℝ, 0 < m → (P).toMeasure.real {f | m < A f} ≤
          C * B.b ^ 10 * B.ε⁻¹ ^ 6 * Real.exp (-D * m ^ ((3 : ℝ) / 2)))) :
    ∃ G : DyadicLandscape → Field, Measurable G ∧
      ∀ᵐ f ∂P.toMeasure, (∀ I : DyadicInterval, continuumLandscapeSlab I.val.1.val I.val.2.val
          I.property (G f)
        = (f) I) := by
  exact exists_continuumDyadicExtension_of_edge_bounds_of_deps
    ClippedAssembly.clipped_mesh_uniform_two_point_of_tendsto
    compactEdgeSlab_endpoints P hEdges

end PathLaws.DL
