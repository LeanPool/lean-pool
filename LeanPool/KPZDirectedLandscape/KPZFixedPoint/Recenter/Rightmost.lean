/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.Frozen.Defs.MqrCdf
public import LeanPool.KPZDirectedLandscape.TASEP.Pack.Wedge

/-! At the rightmost anchor, a right hit occurs only at the common height. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace KPZDirectedLandscape.KPZFixedPoint

private theorem gridBrownian_at_zero (J : Finset ℝ) (w : J → ℝ)
    (i : J) (hi : i.val = 0) : gridBrownian J w i = 0 := by
  simp [gridBrownian, hi]

private theorem isProbabilityMeasure_rootGrid (J : Finset ℝ) :
    IsProbabilityMeasure (gridGaussian J) := by
  unfold gridGaussian
  infer_instance

private theorem hittingAiryKernel_of_anchor_hit (h : FiniteWedge) (left : Bool)
    (r : TASEP.Positive) (x z v : ℝ) (i : h.sites) (hi : i.val = 0) (hz : z ≤ h.height i) :
    hittingAiryKernel h left r x z v = airyKernel r x z v := by
  classical
  let : IsProbabilityMeasure (gridGaussian h.sites) := isProbabilityMeasure_rootGrid h.sites
  have ht : sideDistance left i = 0 := by cases left <;> simp [sideDistance, hi]
  have hrow (w : h.sites → ℝ) : hittingAiryIntegrand h left r x z v i w = airyKernel r x z v := by
    unfold hittingAiryIntegrand
    dsimp only
    have hearlier (j : h.sites) (hj : 0 ≤ sideDistance left j)
        (hji : sideDistance left j < sideDistance left i) :
        h.height j < z + gridBrownian h.sites w j :=
      (not_lt_of_ge hj (ht ▸ hji)).elim
    rw [ite_eq_left ⟨ht ▸ le_rfl, by simpa [gridBrownian_at_zero _ _ _ hi] using hz, hearlier⟩]
    rw [ht, sub_zero, gridBrownian_at_zero _ _ _ hi, add_zero]
  rw [hittingAiryKernel, Finset.sum_eq_single i]
  · simp [hrow]
  · intro j _ hji
    have htne : sideDistance left j ≠ 0 := by
      intro hj
      apply hji
      apply Subtype.ext
      rw [hi]
      cases left <;> simpa [sideDistance] using hj
    have hzero (w : h.sites → ℝ) : hittingAiryIntegrand h left r x z v j w = 0 := by
      unfold hittingAiryIntegrand
      dsimp only
      split_ifs with hj
      · have hlt : sideDistance left i < sideDistance left j :=
          ht ▸ lt_of_le_of_ne hj.1 (Ne.symm htne)
        have hbad := hj.2.2 i (ht ▸ le_rfl) hlt
        rw [gridBrownian_at_zero _ _ _ hi, add_zero] at hbad
        exact (not_lt_of_ge hz hbad).elim
      · rfl
    simp [hzero]
  · simp

private theorem hittingAiryKernel_right_of_no_anchor_hit (h : FiniteWedge)
    (hh : ∀ i : h.sites, i.val ≤ 0) (r : TASEP.Positive) (x z v : ℝ)
    (hz : ¬ ∃ i : h.sites, i.val = 0 ∧ z ≤ h.height i) :
    hittingAiryKernel h false r x z v = 0 := by
  have hzero (i : h.sites) (w : h.sites → ℝ) :
      hittingAiryIntegrand h false r x z v i w = 0 := by
    unfold hittingAiryIntegrand
    dsimp only
    split_ifs with hi
    · have hnonneg : 0 ≤ i.val := hi.1
      have h0 := le_antisymm (hh i) hnonneg
      have hhit := hi.2.1
      rw [gridBrownian_at_zero _ _ _ h0, add_zero] at hhit
      exact (hz ⟨i, h0, hhit⟩).elim
    · rfl
  simp [hittingAiryKernel, hzero]

theorem mqrHeightIntegrand_eq_left_of_nonpos {m : ℕ} (h : FiniteWedge)
    (hh : ∀ y : h.sites, y.val ≤ 0) (r : TASEP.Positive)
    (ξ : Fin m → ℝ) (u v : Fin m × ℝ) (z : ℝ) :
    mqrHeightIntegrand h r ξ u v z =
      hittingAiryKernel h true r (-ξ u.1) z u.2 * airyKernel r (ξ v.1) z v.2 := by
  by_cases hz : ∃ i : h.sites, i.val = 0 ∧ z ≤ h.height i
  · obtain ⟨i, hi, hhit⟩ := hz
    unfold mqrHeightIntegrand
    dsimp only
    rw [hittingAiryKernel_of_anchor_hit h true r _ _ _ i hi hhit]
    exact add_sub_cancel_right _ _
  · simp [mqrHeightIntegrand, hittingAiryKernel_right_of_no_anchor_hit h hh r _ _ _ hz]

/-- The finite-wedge CDF for one observation. -/
noncomputable def mqrCdfOne (h : FiniteWedge) (r : TASEP.Positive) (x a : ℝ) : ℝ :=
  mqrCdf h r (fun _ : Fin 1 => x) (fun _ _ hij => (hij.ne (Subsingleton.elim _ _)).elim)
    (fun _ => a)

end KPZDirectedLandscape.KPZFixedPoint
