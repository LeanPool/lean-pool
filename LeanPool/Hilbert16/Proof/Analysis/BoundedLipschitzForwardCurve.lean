/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.Analysis.BoundedLipschitzIntegralCurve

/-! # Forward completeness of a bounded Lipschitz field

Source: the continuation step in corrected §2.4, lines 265–267.
-/

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology NNReal
namespace Hilbert16

/-- Glue the finite solutions of a bounded Lipschitz field on the forward half-line.
Source: corrected §2.4, lines 265–267, expanding compact continuation.
Choose a solution on every interval [0,max(T,0)+1]. Lipschitz uniqueness identifies
any two on their common interval. Evaluate at T to define the global path. Locally
on the forward half-line it agrees with one fixed finite solution, so its within
derivative is the original field, including at time zero. -/
theorem boundedLipschitzForwardCurve
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (X : E → E) (K L : ℝ≥0) (hK : LipschitzWith K X) (hL : ∀ x, ‖X x‖ ≤ L)
    (x₀ : E) :
    ∃ γ : ℝ → E, γ 0 = x₀ ∧ IsIntegralCurveOn γ (fun _ z ↦ X z) (Ici 0) := by
  let H : ℝ → ℝ := fun t ↦ max t 0 + 1
  have hH (t : ℝ) : 0 < H t := by dsimp [H]; linarith [le_max_right t 0]
  have htH (t : ℝ) : t < H t := by dsimp [H]; linarith [le_max_left t 0]
  choose α hinit hα using fun T : ℝ ↦
    boundedLipschitzIntegralCurve X K L hK hL x₀ (H T) (hH T).le
  have heq (S T : ℝ) : EqOn (α S) (α T) (Icc 0 (min (H S) (H T))) := by
    have hd (R : ℝ) (t : ℝ) (ht : t ∈ Ico 0 (min (H S) (H T)))
        (hR : min (H S) (H T) ≤ H R) :
        HasDerivWithinAt (α R) (X (α R t)) (Ici t) t := by
      apply (hα R t ⟨ht.1, ht.2.le.trans hR⟩).mono_of_mem_nhdsWithin
      exact mem_of_superset (Icc_mem_nhdsGE (ht.2.trans_le hR))
        (Icc_subset_Icc_left ht.1)
    exact ODE_solution_unique_of_mem_Icc_right (s := fun _ ↦ univ)
      (fun _ _ ↦ hK.lipschitzOnWith)
      ((hα S).continuousOn.mono (Icc_subset_Icc_right (min_le_left _ _)))
      (fun t ht ↦ hd S t ht (min_le_left _ _))
      (fun _ _ ↦ mem_univ _)
      ((hα T).continuousOn.mono (Icc_subset_Icc_right (min_le_right _ _)))
      (fun t ht ↦ hd T t ht (min_le_right _ _))
      (fun _ _ ↦ mem_univ _) ((hinit S).trans (hinit T).symm)
  let γ : ℝ → E := fun t ↦ α t t
  refine ⟨γ, hinit 0, ?_⟩
  intro t ht
  have hlocal : γ =ᶠ[𝓝[Ici 0] t] α t := by
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (htH t))] with r hr hrH
    exact heq r t ⟨hr, le_min (htH r).le hrH.le⟩
  have hd := (hα t t ⟨ht, (htH t).le⟩).mono_of_mem_nhdsWithin
    (show Icc 0 (H t) ∈ 𝓝[Ici 0] t from
      inter_mem self_mem_nhdsWithin
        (mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds (htH t))))
  exact hd.congr_of_eventuallyEq hlocal rfl

end Hilbert16
