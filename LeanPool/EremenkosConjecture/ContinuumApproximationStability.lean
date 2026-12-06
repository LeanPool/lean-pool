/-
Copyright (c) 2026 Lasse Rempe. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lasse Rempe
-/
module

public import LeanPool.EremenkosConjecture.ContinuumApproximationCharts
public import LeanPool.EremenkosConjecture.ContinuumBarrierStability
public import LeanPool.EremenkosConjecture.ContinuumOrbitProperty

/-! # Continuum Approximation Stability -/

@[expose] public section

open Set Metric Function

namespace EremenkosConjecture

open Scaffolding

variable {X : Set ℂ} {D : ContinuumNeighbourhoods X rayBase (1 / 16)} {j : ℕ}
  {S : ContinuumStage D j} {R : ContinuumReturnChannel D S.f j (S.depth + 3)}

theorem ContinuumReference.exists_dynamical_tolerance (P : ContinuumReference S R)
    (hζ : rayBase ∈ X) : ∃ δ : ℝ, 0 < δ ∧ ∀ F : ℂ → ℂ,
      (∀ z ∈ P.controlSet, dist (F z) (P.reference.g z) < δ) →
      ContinuumOrbitProperty D j S.depth F := by
  obtain ⟨δ₀, hδ₀, h₀⟩ := P.exists_barrier_tolerance hζ
  obtain ⟨δ₁, hδ₁, h₁⟩ := P.exists_iterate_tolerance hζ (by norm_num : (0 : ℝ) < 1 / 100)
  refine ⟨min δ₀ δ₁, lt_min hδ₀ hδ₁, fun F hclose => ?_⟩
  exact P.orbitProperty_of_close_iterates hζ
    (h₀ F (fun z hz => (hclose z hz).trans_le (min_le_left _ _)))
    (h₁ F (fun z hz => (hclose z hz).trans_le (min_le_right _ _)))

theorem ContinuumReference.exists_charts_tolerance (P : ContinuumReference S R)
    (hζ : rayBase ∈ X) : ∃ δ : ℝ, 0 < δ ∧ ∀ F : ℂ → ℂ,
      Differentiable ℂ F → (∀ z ∈ P.controlSet, dist (F z) (P.reference.g z) < δ) →
      ∀ k ≤ returnTime (j + 1), Nonempty (LocalIterateChart F k (D.region (R.depth + 5))) := by
  classical
  have hcert (i : Fin (returnTime (j + 1) + 1)) :=
    P.exists_chart_tolerance hζ (Nat.le_of_lt_succ i.isLt)
  choose d hd h using hcert
  obtain ⟨δ, hδ, hδd⟩ := exists_common_positive_bound d hd
  refine ⟨δ, hδ, fun F hF hclose k hk => ?_⟩
  exact h ⟨k, Nat.lt_succ_of_le hk⟩ F hF
    (fun z hz => (hclose z hz).trans_le (hδd _))

theorem ContinuumReference.exists_orbit_tube_tolerance (P : ContinuumReference S R)
    (hζ : rayBase ∈ X) : ∃ δ : ℝ, 0 < δ ∧ ∀ F : ℂ → ℂ,
      (∀ z ∈ P.controlSet, dist (F z) (P.reference.g z) < δ) →
      ∀ k < returnTime (j + 1),
        HasUniformTube ((F^[k]) '' D.region (R.depth + 5)) (background (j + 1)) := by
  classical
  have hcert (i : Fin (returnTime (j + 1))) := P.orbit_tubes i.isLt
  choose r hr htube using hcert
  obtain ⟨s, hs, hsr⟩ := exists_common_positive_bound r hr
  obtain ⟨δ, hδ, happrox⟩ := P.exists_iterate_tolerance hζ (half_pos hs)
  refine ⟨δ, hδ, fun F hclose k hk => ⟨s / 2, half_pos hs, ?_⟩⟩
  rintro _ ⟨z, hz, rfl⟩ w hw
  have hzU := D.region_subset_openRegion hζ (i := R.depth + 2) (n := R.depth + 5) (by omega) hz
  have hzC := D.region_antitone (show R.depth ≤ R.depth + 5 by omega) hz
  apply htube ⟨k, hk⟩ _ (mem_image_of_mem _ hzC)
  have he := happrox F hclose k hk.le z hzU
  exact (dist_triangle w ((F^[k]) z) ((P.reference.g^[k]) z)).trans_lt
    (by have hb := hsr ⟨k, hk⟩; change dist w ((F^[k]) z) < s / 2 at hw; linarith)

theorem ContinuumReference.exists_target_margin_tolerance (P : ContinuumReference S R)
    (hζ : rayBase ∈ X) : ∃ δ : ℝ, 0 < δ ∧ ∀ F : ℂ → ℂ,
      (∀ z ∈ P.controlSet, dist (F z) (P.reference.g z) < δ) →
      ∀ z ∈ D.region (R.depth + 5),
        (height (j + 1) + 7) / 4 + 1 / 8 ≤ ((F^[returnTime (j + 1)]) z).im ∧
        ((F^[returnTime (j + 1)]) z).im ≤ (height (j + 1) + 11) / 4 - 1 / 8 := by
  obtain ⟨δ, hδ, happrox⟩ := P.exists_iterate_tolerance hζ (by norm_num : (0 : ℝ) < 1 / 8)
  refine ⟨δ, hδ, fun F hclose z hz => ?_⟩
  have hzU := D.region_subset_openRegion hζ (i := R.depth + 2) (n := R.depth + 5) (by omega) hz
  have hzC := D.region_antitone (show R.depth ≤ R.depth + 5 by omega) hz
  have he := happrox F hclose (returnTime (j + 1)) le_rfl z hzU
  rw [dist_eq_norm] at he
  have hi := abs_lt.mp ((Complex.abs_im_le_norm _).trans_lt he)
  simp only [Complex.sub_im] at hi
  have ht := P.target_margin z hzC
  constructor <;> linarith [ht.1, ht.2, hi.1, hi.2]

end EremenkosConjecture
