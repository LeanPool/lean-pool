/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.PatchSmooth

/-! # Bounding a signed pairing by comparison at a future time -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric
namespace LiYau.FormData
noncomputable section
variable {X F : Type*} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {D : FormData μ F} {a b c d t ε : ℝ} {U : Set X} {u : Lp ℝ 2 μ} {f : ℝ → F}

open IsDirichlet
variable [LocallyCompactSpace X] [SecondCountableTopology X] [BorelSpace X] [μ.Regular]

theorem SmoothPatch.signed_compare {J : Set ℝ} (q : D.SmoothPatch J U f)
    (h : D.IsDirichlet) (o : IsOpen U) (ab : a < b) (i : Icc a b ⊆ J) (p : 0 ≤ ε)
    (test : ∀ s ∈ Ioc 0 (b - a), ∃ w, D.j w = excess p (h.heat s u) ∧ D.Test U w)
    (n : ∀ᵐ x ∂μ, 0 ≤ u x) (l : ∀ᵐ x ∂μ, x ∉ U → u x = 0)
    {w : Lp ℝ 2 μ} {C : ℝ} (hc : 0 ≤ C)
    (e : ∀ᵐ x ∂μ, |w x| ≤ C * excess p (h.heat (b - a) u) x) :
    inner ℝ (D.j (f a)) w ≤ C * inner ℝ (D.j (f b)) u := by
  obtain ⟨v,j,K,_,m,y⟩ := test (b-a) ⟨sub_pos.mpr ab,le_rfl⟩
  rw [← j] at e
  have E := q.compare h o ab i p test
  rw [← j] at E
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left E hc).trans
    (mul_le_mul_of_nonneg_left ?_ hc))
  · rw [L2.inner_def,L2.inner_def,← integral_const_mul]
    apply integral_mono_ae (L2.integrable_inner (𝕜 := ℝ) _ _)
      ((L2.integrable_inner (𝕜 := ℝ) _ _).const_mul _)
    filter_upwards [e,y,(q.2 a (i (left_mem_Icc.mpr ab.le))).1] with x hx hy hz
    change w x * D.j (f a) x ≤ C * (D.j v x * D.j (f a) x)
    by_cases h : x ∈ U
    · rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans hx) (hz h)
    · rw [hy (mt (@m _) h),mul_zero,abs_nonpos_iff] at hx
      simp [hx,hy (mt (@m _) h)]
  · rw [L2.inner_def,L2.inner_def]
    apply integral_mono_ae (L2.integrable_inner (𝕜 := ℝ) _ _) (L2.integrable_inner (𝕜 := ℝ) _ _)
    filter_upwards [l,excess_ae p u,n,(q.2 b (i (right_mem_Icc.mpr ab.le))).1] with x hx he hn hz
    change excess p u x * D.j (f b) x ≤ u x * D.j (f b) x
    rw [he,Function.comp_apply]
    by_cases h : x ∈ U
    · exact mul_le_mul_of_nonneg_right (max_le (sub_le_self _ p) hn) (hz h)
    · rw [hx h,above_zero p]

theorem one_sided_mvt {g : ℝ → ℝ} (ab : a < b) (C : ℝ)
    (q : ∀ t ∈ Icc a b, ∃ d, HasDerivAt g d t ∧ d ≤ C) :
    g b - g a ≤ C * (b-a) := by
  have H (t : ℝ) (ht : t ∈ Icc a b) : HasDerivAt g (deriv g t) t := by
    obtain ⟨d,h,_⟩ := q t ht
    rwa [h.deriv]
  obtain ⟨t,ht,E⟩ := exists_hasDerivAt_eq_slope g (deriv g) ab
    (fun t ht => (H t ht).continuousAt.continuousWithinAt)
    (fun t ht => H t (Ioo_subset_Icc_self ht))
  obtain ⟨d,h,k⟩ := q t (Ioo_subset_Icc_self ht)
  rw [h.deriv] at E
  exact (div_le_iff₀ (sub_pos.mpr ab)).mp (E.symm.le.trans k)
end
end LiYau.FormData
