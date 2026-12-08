/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C179Clock.C179Cover.ActualBoostProductStrictChart

/-! Appendix E: Actual Matched Projected Word Neighborhood. -/

@[expose] public section
namespace C179Cover

open Filter Set Matrix UpperHalfPlane A62U5.Deck C179Cover.CalibratedAcquisition
open scoped MatrixGroups UpperHalfPlane Topology
noncomputable section

theorem c179_true_three_boost_product_is_native_word
    (Λ : Subgroup PGL(2, ℝ)) (q : PGL(2, ℝ)) (g : Fin 3 → Λ)
    (a : Fin 3 → ℝ) (ha : ∀ j, 0 < a j) :
    ∃ w : List PGL(2, ℝ),
      (∀ z ∈ w, z ∈ Λ ∨ ∃ s : ℝˣ, z = q * c179NativeDiagonalLabel s * q⁻¹) ∧
      c179ActualThreeBoostProduct (fun j => (g j : PGL(2, ℝ)) * q) a = actualDeckMatrix w.prod := by
  let s (j : Fin 3) := Units.mk0 (a j) (ha j).ne'
  let block (j : Fin 3) : List PGL(2, ℝ) :=
    [(g j : PGL(2, ℝ)), q * c179NativeDiagonalLabel (s j) * q⁻¹,
      ((g j)⁻¹ : Λ)]
  have hBlock (j : Fin 3) (z : PGL(2, ℝ)) (hz : z ∈ block j) :
      z ∈ Λ ∨ ∃ s : ℝˣ, z = q * c179NativeDiagonalLabel s * q⁻¹ := by
    simp only [block, List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl
    · exact Or.inl (g j).property
    · exact Or.inr ⟨s j, rfl⟩
    · exact Or.inl ((g j)⁻¹).property
  have hProd (j : Fin 3) :
      (block j).prod =
        ((g j : PGL(2, ℝ)) * q) * c179NativeDiagonalLabel (s j) *
          ((g j : PGL(2, ℝ)) * q)⁻¹ := by
    simp only [block, List.prod_cons, List.prod_nil, mul_one, Subgroup.coe_inv,
      _root_.mul_inv_rev, mul_assoc]
  have hPath (j : Fin 3) :
      c179NativeConjBoostPath ((g j : PGL(2, ℝ)) * q) (a j) =
        actualDeckMatrix (block j).prod := by
    rw [hProd]
    exact c179_native_conj_boost_path_at_unit ((g j : PGL(2, ℝ)) * q) (s j)
  let w := (block 0 ++ block 1) ++ block 2
  refine ⟨w, ?_, ?_⟩
  · intro z hz
    change z ∈ (block 0 ++ block 1) ++ block 2 at hz
    rcases List.mem_append.1 hz with h01 | h2
    · rcases List.mem_append.1 h01 with h0 | h1
      · exact hBlock 0 z h0
      · exact hBlock 1 z h1
    · exact hBlock 2 z h2
  · change c179NativeConjBoostPath ((g 0 : PGL(2, ℝ)) * q) (a 0) *
      c179NativeConjBoostPath ((g 1 : PGL(2, ℝ)) * q) (a 1) *
        c179NativeConjBoostPath ((g 2 : PGL(2, ℝ)) * q) (a 2) = actualDeckMatrix w.prod
    rw [hPath 0, hPath 1, hPath 2]
    simp only [w, List.prod_append, actual_deck_mul]

theorem c179_original_matched_comparison_lorentz_projected_native_neighborhood
    (Γ Λ : Subgroup PGL(2, ℝ)) [ProperlyDiscontinuousSMul Λ ℍ]
    (u v u' v₀ : ℍ) {D : ℝ} (hΛ : DiamLe Λ D) (h0 : 0 ≤ D)
    (t : Λ) (T : CoverMatrix →ₗ[ℝ] CoverMatrix)
    (hMatch : ∀ g ∈ wordBall (alphabet Λ v₀ D) 85,
      ∃ a : Γ, dist u' ((g * t) • v₀) = dist u (a • v) ∧
        T (actualDeckMatrix (g : PGL(2, ℝ))) = actualDeckMatrix (a : PGL(2, ℝ))) :
    ∃ (g₀ : Λ) (q : PGL(2, ℝ)) (r : ℝˣ), 1 < (r : ℝ) ∧
      (g₀ : PGL(2, ℝ)) = q * c179NativeDiagonalLabel r * q⁻¹ ∧
      {c : Fin 3 → ℝ | ∃ w : List PGL(2, ℝ),
        (∀ a ∈ w, a ∈ Λ ∨ ∃ s : ℝˣ, a = q * c179NativeDiagonalLabel s * q⁻¹) ∧
        c179ComparedLorentz T w.prod ∧
        c179LorentzChartProjection (actualDeckMatrix w.prod) = c} ∈ 𝓝 (0 : Fin 3 → ℝ) := by
  obtain ⟨g₀, q, r, hr, hgr, hWords⟩ :=
    c179_original_matched_same_T_actual_expanding_diagonal_words Γ Λ u v u' v₀ hΛ h0 t T hMatch
  obtain ⟨g, hg⟩ := c179_actual_guest_boost_chart_open_image Λ hΛ q
  refine ⟨g₀, q, r, hr, hgr, Filter.mem_of_superset hg ?_⟩
  rintro _ ⟨a, ha, rfl⟩
  obtain ⟨w, hw, hm⟩ := c179_true_three_boost_product_is_native_word Λ q g a ha
  refine ⟨w, hw, hWords w hw, ?_⟩
  exact congrArg c179LorentzChartProjection hm.symm

end
end C179Cover
