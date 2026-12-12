/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh contributors
-/
module
public import LeanPool.FermiWindowDepletion.C181Broader.Eq21ActualRoofVolumeContinuity

/-! # Eq21 Actual Roof Decompactification -/

public section
noncomputable section
open Set Filter MeasureTheory TopologicalSpace
open scoped Pointwise Topology

namespace C181Broader

/-- A single common vanishing-scale sequence has actual compact convex
Haar-volume limits with the literal original projections and inclusion.
Here the supplied volumes are exactly those of the same three sequences,
not independent replacements of their directional actions. -/
theorem eq21_actual_roofs_decompactify {d : ℕ}
    (F G : Set (Fin d → ℝ))
    (K L W : ℕ → NonemptyCompacts ((Fin d → ℝ) × ℝ))
    (D : Set ((Fin d → ℝ) × ℝ)) (hD : IsCompact D)
    (hK : ∀ n, (K n : Set ((Fin d → ℝ) × ℝ)) ⊆ D)
    (hL : ∀ n, (L n : Set ((Fin d → ℝ) × ℝ)) ⊆ D)
    (hW : ∀ n, (W n : Set ((Fin d → ℝ) × ℝ)) ⊆ D)
    (hKc : ∀ n, Convex ℝ (K n : Set ((Fin d → ℝ) × ℝ)))
    (hLc : ∀ n, Convex ℝ (L n : Set ((Fin d → ℝ) × ℝ)))
    (hWc : ∀ n, Convex ℝ (W n : Set ((Fin d → ℝ) × ℝ)))
    (hKF : ∀ n, Prod.fst '' (K n : Set ((Fin d → ℝ) × ℝ)) = F)
    (hLG : ∀ n, Prod.fst '' (L n : Set ((Fin d → ℝ) × ℝ)) = G)
    (hWG : ∀ n, Prod.fst '' (W n : Set ((Fin d → ℝ) × ℝ)) = F + G)
    (hAdd : ∀ n, (K n : Set ((Fin d → ℝ) × ℝ)) + (L n : Set ((Fin d → ℝ) × ℝ))
      ⊆ (W n : Set ((Fin d → ℝ) × ℝ)))
    (p q r : ℝ)
    (hVp : Tendsto (fun n => volume.real (K n : Set ((Fin d → ℝ) × ℝ))) atTop (𝓝 p))
    (hVq : Tendsto (fun n => volume.real (L n : Set ((Fin d → ℝ) × ℝ))) atTop (𝓝 q))
    (hVr : Tendsto (fun n => volume.real (W n : Set ((Fin d → ℝ) × ℝ))) atTop (𝓝 r)) :
    ∃ (K' L' W' : NonemptyCompacts ((Fin d → ℝ) × ℝ)) (φ : ℕ → ℕ),
      StrictMono φ ∧ Tendsto (K ∘ φ) atTop (𝓝 K') ∧
      Tendsto (L ∘ φ) atTop (𝓝 L') ∧ Tendsto (W ∘ φ) atTop (𝓝 W') ∧
      Convex ℝ (K' : Set ((Fin d → ℝ) × ℝ)) ∧
      Convex ℝ (L' : Set ((Fin d → ℝ) × ℝ)) ∧
      Convex ℝ (W' : Set ((Fin d → ℝ) × ℝ)) ∧
      Prod.fst '' (K' : Set ((Fin d → ℝ) × ℝ)) = F ∧
      Prod.fst '' (L' : Set ((Fin d → ℝ) × ℝ)) = G ∧
      Prod.fst '' (W' : Set ((Fin d → ℝ) × ℝ)) = F + G ∧
      (K' : Set ((Fin d → ℝ) × ℝ)) + (L' : Set ((Fin d → ℝ) × ℝ))
        ⊆ (W' : Set ((Fin d → ℝ) × ℝ)) ∧
      volume.real (K' : Set ((Fin d → ℝ) × ℝ)) = p ∧
      volume.real (L' : Set ((Fin d → ℝ) × ℝ)) = q ∧
      volume.real (W' : Set ((Fin d → ℝ) × ℝ)) = r := by
  obtain ⟨K', L', W', φ, hφ, hKt, hLt, hWt⟩ :=
    eq21_actual_common_roof_hausdorff_subseq D hD K L W hK hL hW
  have ht := hφ.tendsto_atTop
  refine ⟨K', L', W', φ, hφ, hKt, hLt, hWt,
    eq21_actual_hausdorff_convex_limit (K ∘ φ) K' hKt (fun n => hKc (φ n)),
    eq21_actual_hausdorff_convex_limit (L ∘ φ) L' hLt (fun n => hLc (φ n)),
    eq21_actual_hausdorff_convex_limit (W ∘ φ) W' hWt (fun n => hWc (φ n)),
    eq21_actual_hausdorff_projection_const Prod.fst continuous_fst (K ∘ φ) K' F hKt (fun n => hKF
      (φ n)),
    eq21_actual_hausdorff_projection_const Prod.fst continuous_fst (L ∘ φ) L' G hLt (fun n => hLG
      (φ n)),
    eq21_actual_hausdorff_projection_const Prod.fst continuous_fst (W ∘ φ) W' (F + G) hWt (fun n =>
      hWG (φ n)),
    eq21_actual_hausdorff_add_subset_limit (K ∘ φ) (L ∘ φ) (W ∘ φ) K' L' W'
      hKt hLt hWt (fun n => hAdd (φ n)), ?_, ?_, ?_⟩
  · exact tendsto_nhds_unique (eq21_actual_roof_volume_hausdorff_tendsto
      (K ∘ φ) K' D hD hKt (fun n => hKc (φ n)) (fun n => hK (φ n))) (hVp.comp ht)
  · exact tendsto_nhds_unique (eq21_actual_roof_volume_hausdorff_tendsto
      (L ∘ φ) L' D hD hLt (fun n => hLc (φ n)) (fun n => hL (φ n))) (hVq.comp ht)
  · exact tendsto_nhds_unique (eq21_actual_roof_volume_hausdorff_tendsto
      (W ∘ φ) W' D hD hWt (fun n => hWc (φ n)) (fun n => hW (φ n))) (hVr.comp ht)

end C181Broader
