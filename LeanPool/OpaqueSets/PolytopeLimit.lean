/-
Copyright (c) 2026 The-Anh Vu-Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The-Anh Vu-Le
-/

/-
Modified from vltanh/lean4-opaque-sets for Lean Pool.
-/

module

public import LeanPool.OpaqueSets.FiniteHaarLower
public import LeanPool.OpaqueSets.FiniteInfimum
public import LeanPool.OpaqueSets.CenteredPolytopes
public import LeanPool.OpaqueSets.JohnEnclosure

/-! Transfer of the finite polytope inequality to every convex body and every
rectifiable all-line barrier. The inner ellipsoid is shrunk while the outer
diameter estimate retains the original penultimate John axis. -/

@[expose] public section

namespace OpaqueSets

open MeasureTheory Set Metric Filter
open scoped ENNReal Pointwise Topology BigOperators

/-- Keep the penultimate axis for the enclosing diameter estimate and shrink
every axis used in projected volume or width. This comparison array need
not be the John axes of the inner polytope. -/
private def comparisonAxes {m : ℕ} (t : ℝ) (a : Fin (m + 2) → ℝ) (i : Fin (m + 2)) :=
  if i.val = m then a i else t * a i

private theorem comparison_axes_formulas {m : ℕ} (t : ℝ) (a : Fin (m + 2) → ℝ) :
    longProduct (comparisonAxes t a) = longProduct (fun i => t * a i) ∧
    shortest (comparisonAxes t a) = shortest (fun i => t * a i) ∧
    penultimate (comparisonAxes t a) = penultimate a ∧
    shape (comparisonAxes t a) = t ^ (m + 2) * shape a := by
  have hl : longProduct (comparisonAxes t a) = longProduct (fun i => t * a i) := by
    unfold longProduct
    apply Finset.prod_congr rfl
    intro i _
    simp [comparisonAxes, i.isLt.ne]
  have hs : shortest (comparisonAxes t a) = shortest (fun i => t * a i) :=
    by simp [shortest, comparisonAxes]
  have hp : penultimate (comparisonAxes t a) = penultimate a := by simp [penultimate,
    comparisonAxes]
  refine ⟨hl, hs, hp,?_⟩
  rw [shape, hl, hs, hp]
  simp only [longProduct, shortest, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, shape, pow_add, mul_pow]
  ring

private theorem geometry_between {m : ℕ} {K P : Set (Space (m + 2))} (hP : FullBody P)
    (a : Fin (m + 2) → ℝ) (ha : ∀ i, 0 < a i) (hord : Antitone a)
    (c : Space (m + 2)) (U : Space (m + 2) ≃ₗᵢ[ℝ] Space (m + 2)) {t : ℝ} (ht : 0 < t)
    (hsmall : AffineMap.homothety c t '' K ⊆ P) (hbig : P ⊆ K)
    (hin : {x : Space (m + 2) | ∑ i, ((U (x - c) i) / a i) ^ 2 ≤ 1} ⊆ K)
    (hout : ∀ x ∈ K, ‖(baseEquiv a ha).symm (U (x - c))‖ ≤ (m : ℝ) + 2) :
    ∃ G : HaarSectionGeometry P (comparisonAxes t a), G.chart = haarPlaneChart c U := by
  let v i := t * a i
  have hv (i) : 0 < v i := mul_pos ht (ha i)
  have ho : Antitone v := fun _ _ hij => mul_le_mul_of_nonneg_left (hord hij) ht.le
  have hE : {x : Space (m + 2) | ∑ i, ((U (x - c) i) / v i) ^ 2 ≤ 1} ⊆ P := by
    intro x hx
    let z := t⁻¹ • (x - c) + c
    have hz : z ∈ K := by
      apply hin
      change ∑ i, ((U (z - c) i) / a i) ^ 2 ≤ 1
      have hf (i) : U (z - c) i / a i = U (x - c) i / v i := by
        simp only [z, add_sub_cancel_right, map_smul, PiLp.smul_apply, smul_eq_mul, v]
        field_simp [ht.ne', (ha i).ne']
      simp only [hf]
      exact hx
    refine hsmall ⟨z, hz,?_⟩
    change t • (z - c) + c = x
    simp [z, smul_smul, ht.ne']
  obtain ⟨hl, hs, hp, _⟩ := comparison_axes_formulas t a
  refine ⟨{
    chart := haarPlaneChart c U
    gauge := fun Q => (haarGauge Q v hv).gauge
    projected_volume := ae_of_all _ fun Q => by
      rw [hl]; exact haarGauge_projected_volume Q v hv
    width := ae_of_all _ fun Q => ae_of_all _ fun y hy => by
      rw [hs]; exact haarSection_width hP v hv ho c U hE Q y hy
    diameter := ae_of_all _ fun Q => ae_of_all _ fun y _ => by
      rw [hp]; exact haarSection_diameter a ha hord c U (fun x hx => hout x (hbig hx)) Q y
    }, rfl⟩

/-- The all-dimensional lower bound follows from the planar width estimate,
using finite rectangular competitors and inner polytopes without assuming
a coarea theorem for arbitrary rectifiable sets. -/
theorem sharpLower_of_planarWidth (hplane : PlanarWidthEstimate (1 / 10 ^ 700)) : SharpLowerClaim :=
  by
  classical
  intro m K a hK hJ
  obtain ⟨hord, ha, c, U, hin, hmax⟩ := hJ
  have hout (x : Space (m + 2)) (hx : x ∈ K) :
      ‖(baseEquiv a ha).symm (U (x - c))‖ ≤ (m : ℝ) + 2 := by
    convert john_enclosure_of_maximality (k := m + 1) hK a ha c U hin hmax x hx using 1;
      push_cast; ring
  let φ (x : Space (m + 2)) := ∑ i, ((U (x - c) i) / a i) ^ 2
  have hφ : Continuous φ := by unfold φ; fun_prop
  have hsub : {x | φ x < 1} ⊆ K := fun x hx =>
    hin (show φ x ≤ 1 from (show φ x < 1 from hx).le)
  have hc : c ∈ interior K :=
    interior_maximal hsub (isOpen_lt hφ continuous_const) (show φ c < 1 by simp [φ])
  rw [← rectangleInf_eq_barrierInf hK.1]
  apply le_sInf
  rintro M ⟨ι, I, F, hop, hF, rfl⟩
  let : Fintype ι := I
  let g := coefficient m (1 / 10 ^ 700) * shape a
  let S := (hmeasure (m + 1)).real (frontier K)
  let B := ∑ i, (hmeasure (m + 1)).real (F i)
  have hstep (t : ℝ) (ht : 0 < t) (ht1 : t < 1) : t ^ (m + 2) * g + t ^ (m + 1) * S / 2 ≤ B := by
    obtain ⟨V, hsmall, hbig⟩ := polytope_at_center hK c hc t ht ht1
    let P := convexHull ℝ (V : Set (Space (m + 2)))
    have hP : FullBody P := fullBody_of_contracted_subset hK V c ht hsmall
    have hb (i) : 0 < comparisonAxes t a i := by
      unfold comparisonAxes
      split <;> first | exact ha i | exact mul_pos ht (ha i)
    obtain ⟨G, hchart⟩ := geometry_between hP a ha hord c U ht hsmall hbig hin hout
    have h := finite_polytope_haar_bound hplane V hP (comparisonAxes t a) hb c U G hchart F hF
      (fun p hp => hop p (hbig hp))
    rw [(comparison_axes_formulas t a).2.2.2] at h
    have hS := contracted_surface hK hP c ht hsmall
    dsimp only [B, S, g]
    linarith only [h, hS]
  have hlim : Tendsto (fun t : ℝ => t ^ (m + 2) * g + t ^ (m + 1) * S / 2) (𝓝[<] 1) (𝓝
    (g + S / 2)) := by
    have hc' : Continuous (fun t : ℝ => t ^ (m + 2) * g + t ^ (m + 1) * S / 2) := by fun_prop
    have hvalue : (1 : ℝ) ^ (m + 2) * g + (1 : ℝ) ^ (m + 1) * S / 2 = g + S / 2 := by simp
    rw [← hvalue]
    exact hc'.continuousAt.continuousWithinAt
  have hreal : g + S / 2 ≤ B := by
    apply le_of_tendsto hlim
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (lt_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with t ht hpos
    exact hstep t hpos ht
  by_cases ht : (∑ i, hmeasure (m + 1) (F i)) = ∞
  · rw [ht]; exact le_top
  have hfinite (i) : hmeasure (m + 1) (F i) ≠ ∞ := by
    apply ne_top_of_le_ne_top ht
    exact Finset.single_le_sum (fun j _ => bot_le (a := hmeasure (m + 1) (F j))) (Finset.mem_univ i)
  have hhs := fullBody_surface_finite hK
  have hhalf : hmeasure (m + 1) (frontier K) / 2 ≠ ∞ := by finiteness
  have hnon : 0 ≤ g := by
    have hprod : 0 ≤ longProduct a := Finset.prod_nonneg (fun i _ => (ha _).le)
    have hp : 0 < penultimate a := ha _
    have hv := (unitVolume_pos m).le
    unfold g coefficient shape
    positivity
  apply (ENNReal.toReal_le_toReal (ENNReal.add_ne_top.mpr ⟨hhalf, ENNReal.ofReal_ne_top⟩) ht).mp
  rw [ENNReal.toReal_add hhalf ENNReal.ofReal_ne_top, ENNReal.toReal_div, ENNReal.toReal_ofNat,
    ENNReal.toReal_ofReal hnon, ENNReal.toReal_sum (fun i _ => hfinite i)]
  change S / 2 + g ≤ B
  rw [add_comm]
  exact hreal

end OpaqueSets
