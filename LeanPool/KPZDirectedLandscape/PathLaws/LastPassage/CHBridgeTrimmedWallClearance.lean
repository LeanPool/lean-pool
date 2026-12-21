/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianBridgeSurvivalContinuity
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.CHMeasurableWallClearanceEvents

/-! # CH bridge trimmed wall clearance -/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace PathLaws.DL

/-- The midpoint section argument of Corwin–Hammond Corollary 2.9, applied
 to the measurable difference between weak and uniform clearance. -/
private theorem clearance_section_subsingleton {α : Type*} (D : Set α)
    (f r g : α → ℝ) (c : ℝ) (hc : 0 < c)
    (hg : ∀ t ∈ D, c ≤ g t) :
    Set.Subsingleton {z : ℝ | (∀ t ∈ D, f t ≤ r t + z * g t) ∧
      ¬ ∃ δ : ℝ, 0 < δ ∧ ∀ t ∈ D, f t + δ ≤ r t + z * g t} := by
  intro a ha b hb
  -- A larger coefficient gains a uniform margin over any weakly feasible one.
  by_contra hne
  rcases lt_or_gt_of_ne hne with hab | hba
  · apply hb.2
    refine ⟨(b - a) * c, mul_pos (sub_pos.mpr hab) hc, ?_⟩
    intro t ht
    have hmul := mul_le_mul_of_nonneg_left (hg t ht) (sub_nonneg.mpr hab.le)
    have hw := ha.1 t ht
    nlinarith only [hmul, hw]
  · apply ha.2
    refine ⟨(a - b) * c, mul_pos (sub_pos.mpr hba) hc, ?_⟩
    intro t ht
    have hmul := mul_le_mul_of_nonneg_left (hg t ht) (sub_nonneg.mpr hba.le)
    have hw := hb.1 t ht
    nlinarith only [hmul, hw]

/-- On an interior trim, weak and uniform wall clearance agree almost surely
under the free bridge, by the midpoint argument of Corwin–Hammond
Corollary 2.9. The floor is arbitrary. -/
theorem ch_bridge_trimmed_wall_clearance_ae (T : ℝ≥0) (hT : (0 : ℝ) < T)
    (x y : ℝ) (D : Set (Set.Icc (0 : ℝ) (T : ℝ)))
    (f : Set.Icc (0 : ℝ) (T : ℝ) → ℝ)
    (htrim : ∃ η : ℝ, 0 < η ∧
      ∀ t ∈ D, η ≤ (t : ℝ) ∧ (t : ℝ) ≤ (T : ℝ) - η) :
    let μ := (brownianBridgeLaw hT x y standardWienerPathLaw :
      Measure C(Set.Icc (0 : ℝ) (T : ℝ), ℝ))
    {p : C(Set.Icc (0 : ℝ) (T : ℝ), ℝ) | ∀ t ∈ D, f t ≤ p t} =ᵐ[μ]
    {p : C(Set.Icc (0 : ℝ) (T : ℝ), ℝ) |
      ∃ δ : ℝ, 0 < δ ∧ ∀ t ∈ D, f t + δ ≤ p t} := by
  classical
  obtain ⟨η, hη, htrim⟩ := htrim
  -- Split the centered bridge into its midpoint and independent residual.
  let m : Set.Icc (0 : ℝ) (T : ℝ) := ⟨(T : ℝ) / 2, by constructor <;> linarith⟩
  let B := brownianBridgePath hT 0 0
  let g : C(Set.Icc (0 : ℝ) (T : ℝ), ℝ) :=
    ⟨fun u => 2 * min (u : ℝ) ((T : ℝ) - u) / T, by fun_prop⟩
  let Z := fun w => B w m
  let R := fun w => B w - Z w • g
  let W := (standardWienerPathLaw : Measure NonnegativePath)
  let drift : C(Set.Icc (0 : ℝ) (T : ℝ), ℝ) :=
    ⟨fun u => x + (u : ℝ) / T * (y - x), by fun_prop⟩
  let F : C(Set.Icc (0 : ℝ) (T : ℝ), ℝ) × ℝ →
      C(Set.Icc (0 : ℝ) (T : ℝ), ℝ) := fun q => drift + q.1 + q.2 • g
  let A : Set C(Set.Icc (0 : ℝ) (T : ℝ), ℝ) :=
    {p | ∀ t ∈ D, f t ≤ p t} \ {p | ∃ δ : ℝ, 0 < δ ∧ ∀ t ∈ D, f t + δ ≤ p t}
  -- The arbitrary floor still gives a Borel weak-minus-uniform event.
  have hA : MeasurableSet A :=
    (isClosed_continuousMap_weak_wall_clearance D f).measurableSet.diff
      (measurableSet_continuousMap_uniform_wall_clearance D f)
  have hF : Measurable F := by fun_prop
  have hB : Measurable B := measurable_brownianBridgePath hT 0 0
  have hZ : Measurable Z := (ContinuousMap.measurable_eval m).comp hB
  have hR : Measurable R := hB.sub (hZ.smul measurable_const)
  have hI : IndepFun R Z W := by
    have hi := indepFun_centered_bridge_midpoint_residual T hT
    convert hi using 1
    funext w
    ext u
    exact congrArg (fun a => B w u - a) (mul_comm _ _)
  have : NullSingletonClass (W.map Z) := centered_bridge_midpoint_atomless T hT
  -- The trim gives one strictly positive lower bound for the tent.
  have hg : ∀ t ∈ D, 2 * η / T ≤ g t := by
    intro t ht
    change 2 * η / T ≤ 2 * min (t : ℝ) ((T : ℝ) - t) / T
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (le_min (htrim t ht).1 (by linarith [(htrim t ht).2])) (by norm_num)) hT.le
  -- Every height section is subsingleton; Tonelli and atomlessness give nullity.
  have hn : (W.map R).prod (W.map Z) (F ⁻¹' A) = 0 := by
    apply Measure.measure_prod_null_of_ae_null (hF hA)
    filter_upwards with r
    apply (clearance_section_subsingleton D f (fun t => drift t + r t) g
      (2 * η / T) (by positivity) hg).measure_zero
  -- Independence transports the product-law null event back to Wiener paths.
  have hj := hI.map_prod_eq_prod_map_map hR.aemeasurable hZ.aemeasurable
  rw [← hj, Measure.map_apply (hR.prodMk hZ) (hF hA)] at hn
  -- Reconstruct the actual bridge, retaining its endpoint drift.
  have he (w : NonnegativePath) : F (R w, Z w) = brownianBridgePath hT x y w := by
    ext t
    change (x + (t : ℝ) / T * (y - x)) + (B w t - Z w * g t) + Z w * g t = _
    simp only [B, brownianBridgePath, ContinuousMap.coe_mk, sub_zero,
      sub_self, mul_zero, add_zero]
    ring
  have hn' : W ((brownianBridgePath hT x y) ⁻¹' A) = 0 := by
    have hs : (brownianBridgePath hT x y) ⁻¹' A = (fun w => (R w, Z w)) ⁻¹' (F ⁻¹' A) := by
      ext w
      simp only [Set.mem_preimage, he]
    rw [hs]
    exact hn
  have hμ : (brownianBridgeLaw hT x y standardWienerPathLaw :
      Measure C(Set.Icc (0 : ℝ) (T : ℝ), ℝ)) A = 0 := by
    change (W.map (brownianBridgePath hT x y)) A = 0
    rw [Measure.map_apply (measurable_brownianBridgePath hT x y) hA]
    exact hn'
  -- Uniform clearance implies weak clearance, so the reverse difference is empty.
  apply ae_eq_set.mpr
  constructor
  · exact hμ
  · apply measure_mono_null _ (measure_empty : (brownianBridgeLaw hT x y standardWienerPathLaw :
    Measure C(Set.Icc (0 : ℝ) (T : ℝ), ℝ)) ∅ = 0)
    intro p hp
    obtain ⟨δ, hδ, hpδ⟩ := hp.1
    exact False.elim (hp.2 (fun t ht => le_trans (by linarith) (hpδ t ht)))

end PathLaws.DL
