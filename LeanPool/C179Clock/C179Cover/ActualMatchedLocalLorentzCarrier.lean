/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C179Clock.C179Cover.ActualMatchedProjectedWordNeighborhood
public import LeanPool.C179Clock.C179Cover.ActualNativeLorentzRowsDet
import Mathlib.Algebra.Algebra.Bilinear
import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.Topology.Instances.Matrix
import Mathlib.Tactic.NormNum

/-! Continuity and the matched local Lorentz carrier for three native boosts. -/

@[expose] public section
namespace C179Cover

open Filter Set Matrix UpperHalfPlane A62U5.Deck C179Cover.CalibratedAcquisition
open scoped MatrixGroups UpperHalfPlane Topology
noncomputable section

private abbrev C179LocalEntries := Fin 3 → Fin 3 → ℝ
private abbrev C179LocalParameters := Fin 3 → ℝ

private theorem c179_actual_three_boost_entries_continuousAt (p : Fin 3 → PGL(2, ℝ)) :
    ContinuousAt (fun a : C179LocalParameters =>
      fun i j : Fin 3 => c179ActualThreeBoostProduct p a i j) (fun _ => 1) := by
  let a₀ : C179LocalParameters := fun _ => 1
  have h (i : Fin 3) : ContinuousAt
      (fun a : C179LocalParameters => c179NativeConjBoostPath (p i) (a i)) a₀ := by
    have path : ContinuousAt (c179NativeConjBoostPath (p i)) (1 : ℝ) :=
      (c179_native_conj_boost_hasStrictDerivAt (p i)).hasStrictFDerivAt.continuousAt
    have coord : ContinuousAt (fun a : C179LocalParameters => a i) a₀ :=
      (continuous_apply i).continuousAt
    exact path.comp_of_eq coord rfl
  exact ((h 0).mul (h 1)).mul (h 2)

private theorem c179_lorentz_chart_box_open_raw :
    IsOpen {M : C179LocalEntries | c179LorentzChartBox M} := by
  have e (i j : Fin 3) : Continuous (fun M : C179LocalEntries => M i j) :=
    (continuous_apply j).comp (continuous_apply i)
  have h0 : IsOpen {M : C179LocalEntries | (1 / 2 : ℝ) < M 0 0} :=
    isOpen_lt continuous_const (e 0 0)
  have h1 : IsOpen {M : C179LocalEntries | (1 / 2 : ℝ) < M 1 1} :=
    isOpen_lt continuous_const (e 1 1)
  have h2 : IsOpen {M : C179LocalEntries | |M 0 1| < (1 / 4 : ℝ)} :=
    isOpen_lt (continuous_abs.comp (e 0 1)) continuous_const
  have h3 : IsOpen {M : C179LocalEntries | |M 1 0| < (1 / 4 : ℝ)} :=
    isOpen_lt (continuous_abs.comp (e 1 0)) continuous_const
  exact h0.inter (h1.inter (h2.inter h3))

private theorem c179_actual_three_boost_product_det_one
    (p : Fin 3 → PGL(2, ℝ)) (a : Fin 3 → ℝ) (ha : ∀ i, 0 < a i) :
    (c179ActualThreeBoostProduct p a).det = 1 := by
  let r (i : Fin 3) : ℝˣ := Units.mk0 (a i) (ha i).ne'
  have hd (i : Fin 3) : (c179NativeConjBoostPath (p i) (a i)).det = 1 := by
    have h := c179_native_conj_boost_path_at_unit (p i) (r i)
    change c179NativeConjBoostPath (p i) (a i) = _ at h
    rw [h]
    exact c179_native_conj_diagonal_label_det_one (p i) (r i)
  simp only [c179ActualThreeBoostProduct, Matrix.det_mul, hd, mul_one]

theorem c179_original_matched_local_full_lorentz_carrier
    (Γ Λ : Subgroup PGL(2, ℝ)) [ProperlyDiscontinuousSMul Λ ℍ]
    (u v u' v₀ : ℍ) {D : ℝ} (hΛ : DiamLe Λ D) (h0 : 0 ≤ D)
    (t : Λ) (T : CoverMatrix →ₗ[ℝ] CoverMatrix)
    (hMatch : ∀ g ∈ wordBall (alphabet Λ v₀ D) 85,
      ∃ a : Γ, dist u' ((g * t) • v₀) = dist u (a • v) ∧
        T (actualDeckMatrix (g : PGL(2, ℝ))) = actualDeckMatrix (a : PGL(2, ℝ))) :
    ∃ U : Set (Fin 3 → ℝ), U ∈ 𝓝 (0 : Fin 3 → ℝ) ∧
      ∀ M : CoverMatrix, c179LorentzChartBox M → c179LorentzChartRows M →
        M.det = 1 → c179LorentzChartProjection M ∈ U →
        ∀ x y : CoverVector, lorentzPair ((T M).mulVec x) ((T M).mulVec y) = lorentzPair x y := by
  obtain ⟨_, q, _, _, _, hWords⟩ :=
    c179_original_matched_same_T_actual_expanding_diagonal_words Γ Λ u v u' v₀ hΛ h0 t T hMatch
  obtain ⟨g, hg⟩ := c179_original_boost_chart_has_surjective_candidate_derivative Λ hΛ q
  let p (i : Fin 3) := (g i : PGL(2, ℝ)) * q
  let a₀ : C179LocalParameters := fun _ => 1
  let F (a : C179LocalParameters) : C179LocalEntries :=
    fun i j => c179ActualThreeBoostProduct p a i j
  let Pos : Set C179LocalParameters := {a | ∀ i, 0 < a i}
  let Box : Set C179LocalEntries := {M | c179LorentzChartBox M}
  let A : Set C179LocalParameters := Pos ∩ F ⁻¹' Box
  have hPosOpen : IsOpen Pos := by
    rw [show Pos = ⋂ i : Fin 3, {a : Fin 3 → ℝ | 0 < a i} by ext a; simp [Pos]]
    exact isOpen_iInter_of_finite (fun i => isOpen_lt continuous_const (continuous_apply i))
  have hPos : Pos ∈ 𝓝 a₀ := hPosOpen.mem_nhds (fun _ => zero_lt_one)
  have hF0 : F a₀ = fun i j : Fin 3 => (1 : CoverMatrix) i j := by
    funext i j
    change c179ActualThreeBoostProduct p (fun _ => 1) i j = (1 : CoverMatrix) i j
    simp only [c179ActualThreeBoostProduct, c179_conj_boost_at_one, mul_one]
  have hFB : F a₀ ∈ Box := by
    rw [hF0]
    change c179LorentzChartBox (1 : CoverMatrix)
    norm_num [c179LorentzChartBox, Matrix.one_apply]
  have hBox : Box ∈ 𝓝 (F a₀) := c179_lorentz_chart_box_open_raw.mem_nhds hFB
  have hCont : ContinuousAt F a₀ := c179_actual_three_boost_entries_continuousAt p
  have hA : A ∈ 𝓝 a₀ := Filter.inter_mem hPos (Filter.mem_map.1 (hCont hBox))
  let U := c179ActualThreeBoostChart p '' A
  have hU : U ∈ 𝓝 (0 : Fin 3 → ℝ) := by
    have hh := c179_actual_three_boost_chart_hasStrictFDerivAt p
    have hRange : (c179ActualThreeBoostChartDerivative p).range = ⊤ := by
      exact LinearMap.range_eq_top.2 hg
    have hi : U ∈ Filter.map (c179ActualThreeBoostChart p) (𝓝 a₀) := Filter.image_mem_map hA
    rw [hh.map_nhds_eq_of_surj hRange, c179_actual_three_boost_chart_center] at hi
    exact hi
  refine ⟨U, hU, ?_⟩
  intro M hMb hMr hMd hMu x y
  obtain ⟨a, ha, hPa⟩ := hMu
  have haPos : ∀ i, 0 < a i := ha.1
  have haBox : c179LorentzChartBox (c179ActualThreeBoostProduct p a) := ha.2
  obtain ⟨w, hw, hEq⟩ := c179_true_three_boost_product_is_native_word Λ q g a haPos
  have hWb : c179LorentzChartBox (actualDeckMatrix w.prod) := hEq ▸ haBox
  have hWr := c179_actual_deck_rows_for_chart w.prod
  have hWd : (actualDeckMatrix w.prod).det = 1 :=
    hEq ▸ c179_actual_three_boost_product_det_one p a haPos
  have hP : c179LorentzChartProjection M = c179LorentzChartProjection (actualDeckMatrix w.prod) :=
    hPa.symm.trans (congrArg c179LorentzChartProjection hEq)
  have hM := c179_raw_lorentz_chart_injective_on_local_box M (actualDeckMatrix w.prod)
    hMb hWb hMr hWr hMd hWd hP
  rw [hM]
  exact hWords w hw x y

end
end C179Cover
