/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Profile.Defs.Cover
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.LocallyConvex.Separation

/-! Finite fractional cover and packing duality. The convex hull of the incidence vectors
is the set of loads of packings of total weight one. Strong separation from the coordinatewise
capacity bounds yields nonnegative prices when those bounds are infeasible. -/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology BigOperators
open CurvatureVariance FPPLattice

namespace FPPCurvature

private theorem lpDual_convexHull_weights {ι κ : Type*} [Fintype κ]
    (loads : κ → ι → ℝ) {z : ι → ℝ} (hz : z ∈ convexHull ℝ (range loads)) :
    ∃ p : κ → ℝ, (∀ j, 0 ≤ p j) ∧ (∑ j, p j) = 1 ∧
      ∀ i, (∑ j, p j * loads j i) = z i := by
  classical
  rw [convexHull_range_eq_exists_affineCombination] at hz
  obtain ⟨s, w, hw, htotal, hload⟩ := hz
  let p : κ → ℝ := fun j => if j ∈ s then w j else 0
  refine ⟨p, fun j => ?_, ?_, fun i => ?_⟩
  · by_cases hj : j ∈ s
    · simpa only [p, ite_eq_left hj] using hw j hj
    · simp only [p, ite_eq_right hj, le_refl]
  · rw [← htotal]
    exact (Finset.sum_subset (Finset.subset_univ s) (fun j _ hj => ite_eq_right hj)).symm.trans
      (Finset.sum_congr rfl fun j hj => ite_eq_left hj)
  · rw [Finset.affineCombination_eq_linear_combination _ _ _ htotal] at hload
    have hi := congrFun hload i
    rw [Finset.sum_apply] at hi
    rw [← hi]
    refine (Finset.sum_subset (Finset.subset_univ s) (fun j _ hj => ?_)).symm.trans ?_
    · simp only [p, ite_eq_right hj, zero_mul]
    · refine Finset.sum_congr rfl fun j hj => ?_
      simp only [p, ite_eq_left hj, Pi.smul_apply, smul_eq_mul]

private theorem lpDual_separate_loads {ι κ : Type*} [Fintype ι] [Finite κ]
    (loads : κ → ι → ℝ) (k : ℝ) (hk : 0 < k)
    (hdisj : Disjoint (convexHull ℝ (range loads)) (Iic fun _ : ι => 1 / k)) :
    ∃ a : ι → ℝ, (∀ i, 0 ≤ a i) ∧ (∑ i, a i) < k ∧
      ∀ j, 1 ≤ ∑ i, loads j i * a i := by
  classical
  let := Fintype.ofFinite κ
  let bound : ι → ℝ := fun _ => 1 / k
  obtain ⟨f, u, v, hu, huv, hv⟩ :=
    geometric_hahn_banach_closed_compact (convex_Iic bound) isClosed_Iic
      (convex_convexHull ℝ (range loads)) ((finite_range loads).isCompact_convexHull ℝ) hdisj.symm
  have hbound : f bound < u := hu bound (show bound ≤ bound from le_rfl)
  let price : ι → ℝ := fun i => f (Pi.single i 1)
  have hprice (i : ι) : 0 ≤ price i := by
    by_contra! hneg
    have hfi : f (Pi.single i 1) < 0 := hneg
    -- A sufficiently long downward coordinate ray contradicts the upper separator bound.
    let t := (u - f bound + 1) / (-f (Pi.single i 1))
    have ht : 0 < t := div_pos (by linarith only [hbound]) (neg_pos.mpr hfi)
    let z := bound - t • Pi.single i 1
    have hz : z ∈ Iic bound := by
      intro j
      refine sub_le_self _ (mul_nonneg ht.le ?_)
      by_cases hj : j = i <;> simp [hj]
    have hupper := hu z hz
    have ht_mul : t * (-f (Pi.single i 1)) = u - f bound + 1 :=
      div_mul_cancel₀ _ (neg_pos.mpr hfi).ne'
    change f (bound - t • Pi.single i 1) < u at hupper
    rw [map_sub, map_smul, smul_eq_mul] at hupper
    rw [mul_neg] at ht_mul
    linarith only [hupper, ht_mul]
  have hrepr (z : ι → ℝ) : f z = ∑ i, z i * price i := by
    have hz : (∑ i, z i • Pi.single i (1 : ℝ)) = z := by
      calc
        (∑ i, z i • Pi.single i (1 : ℝ)) = ∑ i, Pi.single i (z i) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← Pi.single_smul, smul_eq_mul, mul_one]
        _ = z := Finset.univ_sum_single z
    calc
      f z = f (∑ i, z i • Pi.single i (1 : ℝ)) := congrArg f hz.symm
      _ = ∑ i, z i * price i := by
        simp only [map_sum, map_smul, smul_eq_mul, price]
  have htotal : f bound = (1 / k) * ∑ i, price i := by
    rw [hrepr, Finset.mul_sum]
  have hthreshold : 0 < v := by
    have hsum : 0 ≤ ∑ i, price i := Finset.sum_nonneg fun i _ => hprice i
    have hnonneg : 0 ≤ f bound := by
      rw [htotal]
      exact mul_nonneg (one_div_nonneg.mpr hk.le) hsum
    exact hnonneg.trans_lt (hbound.trans huv)
  let a : ι → ℝ := fun i => price i / v
  refine ⟨a, fun i => div_nonneg (hprice i) hthreshold.le, ?_, ?_⟩
  · change (∑ i, price i / v) < k
    rw [← Finset.sum_div, div_lt_iff₀ hthreshold]
    have hmass : (∑ i, price i) / k < v := by
      rw [div_eq_mul_inv, mul_comm, ← one_div, ← htotal]
      exact hbound.trans huv
    simpa only [mul_comm k] using (div_lt_iff₀ hk).mp hmass
  · intro j
    have hcol : v < f (loads j) := hv _ (subset_convexHull ℝ _ (mem_range_self j))
    calc
      1 ≤ f (loads j) / v := by
        rw [le_div_iff₀ hthreshold, one_mul]
        exact hcol.le
      _ = ∑ i, loads j i * a i := by
        rw [hrepr, Finset.sum_div]
        exact Finset.sum_congr rfl fun i _ => mul_div_assoc _ _ _

private theorem lpDual_sum_extend {α : Type*} [DecidableEq α] (s t : Finset α) (ht : t ⊆ s)
    (a : s → ℝ) :
    (∑ i : s, if (i : α) ∈ t then a i else 0) =
      ∑ x ∈ t, if h : x ∈ s then a ⟨x, h⟩ else 0 := by
  let A (x : α) := if h : x ∈ s then a ⟨x, h⟩ else 0
  calc
    (∑ i : s, if (i : α) ∈ t then a i else 0) =
        ∑ i : s, if (i : α) ∈ t then A i else 0 := by
      exact Finset.sum_congr rfl fun i _ => by simp only [A, dite_eq_left i.property]
    _ = ∑ x ∈ s, if x ∈ t then A x else 0 :=
      Finset.sum_coe_sort s (fun x => if x ∈ t then A x else 0)
    _ = ∑ x ∈ t, A x := by
      rw [← Finset.sum_filter]
      congr 1
      ext x
      exact Finset.mem_filter.trans ⟨And.right, fun hx => ⟨ht hx, hx⟩⟩

/-- Finite LP duality for fractional vertex covers and packings (k:dual, first sentence). -/
theorem exists_fracVertexCover_lt_or_packing (V : Finset (Vertex 1))
    (fam : Finset (Finset (Vertex 1))) (hfam : ∀ U ∈ fam, U.Nonempty ∧ U ⊆ V) (k : ℝ) :
    (∃ A : Vertex 1 → ℝ, IsFracVertexCover V (fam : Set (Finset (Vertex 1))) A ∧
        ∑ x ∈ V, A x < k) ∨
      ∃ w : Finset (Vertex 1) → ℝ, (∀ U, 0 ≤ w U) ∧
        (∀ x ∈ V, ∑ U ∈ fam.filter (fun U => x ∈ U), w U ≤ 1) ∧ k ≤ ∑ U ∈ fam, w U := by
  classical
  by_cases hk : k ≤ 0
  · exact Or.inr ⟨fun _ => 0, fun _ => le_rfl, fun _ _ => by simp, by simpa using hk⟩
  have hkpos : 0 < k := lt_of_not_ge hk
  let loads (U : fam) (x : V) : ℝ := if (x : Vertex 1) ∈ (U : Finset (Vertex 1)) then 1 else 0
  let bound : V → ℝ := fun _ => 1 / k
  by_cases hd : Disjoint (convexHull ℝ (range loads)) (Iic bound)
  · obtain ⟨a, ha, hamass, hacover⟩ := lpDual_separate_loads loads k hkpos hd
    let A (x : Vertex 1) := if h : x ∈ V then a ⟨x, h⟩ else 0
    refine Or.inl ⟨A, ⟨fun x => ?_, fun x hx => dite_eq_right hx, fun U hU => ?_⟩, ?_⟩
    · by_cases hx : x ∈ V
      · simpa only [A, dite_eq_left hx] using ha ⟨x, hx⟩
      · simp only [A, dite_eq_right hx, le_refl]
    · have hUV := (hfam U hU).2
      have h := hacover ⟨U, hU⟩
      simp only [loads, ite_mul, one_mul, zero_mul] at h
      rw [lpDual_sum_extend V U hUV a] at h
      exact h
    · rw [← lpDual_sum_extend V V (fun _ hx => hx) a]
      simpa only [Subtype.property, ite_true] using hamass
  · obtain ⟨z, hz, hzbound⟩ := Set.not_disjoint_iff.mp hd
    obtain ⟨p, hp, hptotal, hpload⟩ := lpDual_convexHull_weights loads hz
    let w (U : Finset (Vertex 1)) := if h : U ∈ fam then k * p ⟨U, h⟩ else 0
    refine Or.inr ⟨w, fun U => ?_, fun x hx => ?_, ?_⟩
    · by_cases hU : U ∈ fam
      · simpa only [w, dite_eq_left hU] using mul_nonneg hkpos.le (hp ⟨U, hU⟩)
      · simp only [w, dite_eq_right hU, le_refl]
    · have hsub : fam.filter (fun U => x ∈ U) ⊆ fam := Finset.filter_subset _ _
      change (∑ U ∈ fam.filter (fun U => x ∈ U),
        if h : U ∈ fam then k * p ⟨U, h⟩ else 0) ≤ 1
      rw [← lpDual_sum_extend fam _ hsub (fun U => k * p U)]
      have hsum : (∑ U : fam, if U.val ∈ fam.filter (fun U => x ∈ U)
          then k * p U else 0) = k * z ⟨x, hx⟩ := by
        rw [← hpload ⟨x, hx⟩, Finset.mul_sum]
        refine Finset.sum_congr rfl fun U _ => ?_
        simp only [Finset.mem_filter, U.property, true_and, loads, mul_ite, mul_one, mul_zero]
      rw [hsum]
      calc
        k * z ⟨x, hx⟩ ≤ k * (1 / k) := mul_le_mul_of_nonneg_left (hzbound ⟨x, hx⟩) hkpos.le
        _ = 1 := mul_one_div_cancel hkpos.ne'
    · change k ≤ ∑ U ∈ fam, if h : U ∈ fam then k * p ⟨U, h⟩ else 0
      rw [← lpDual_sum_extend fam fam (fun _ hU => hU) (fun U => k * p U)]
      simp only [Subtype.property, ite_true, ← Finset.mul_sum, hptotal, mul_one, le_refl]

end FPPCurvature
