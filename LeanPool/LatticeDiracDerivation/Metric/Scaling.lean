/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/-
Adapted from gpartin/LeanMetricDerivation at commit
8b01b216ff3f9ea58f01e04bce61d60f05f3f103.
The upstream source is licensed under the MIT License and is used here under
the permission granted by that license.
-/

module

public import LeanPool.LatticeDiracDerivation.NativeVariation
public import LeanPool.LatticeDiracDerivation.Metric.Dispersion

/-! # Rescaling the rotating determinant -/

@[expose] public section
namespace LeanMetric
open LeanGauge LeanDirac
noncomputable section
open Filter Topology

/-- Leading determinant after the phase increment and spatial scale tend to zero together. -/
def leading (a b : ℂ) (r p y : ℝ) :=
  (2 * a.im * y - m11 p) * (2 * b.im * y - m22 r) - mix r p ^ 2

theorem rescale (a b : ℂ) (r p y : ℝ) :
    Tendsto (fun t => (t⁻¹ : ℝ) ^ 2 * det a b r p t (t * y)) (𝓝[>] 0)
      (𝓝 (leading a b r p y)) := by
  have one (c : ℂ) (m : ℝ) : Tendsto (fun t : ℝ => t⁻¹*(shift c (t*y)-t*m))
      (𝓝[>] 0) (𝓝 (2*c.im*y-m)) := by
    have h : HasDerivAt (fun t : ℝ => t*y) y 0 := by
      simpa using (hasDerivAt_id' (0:ℝ)).mul_const y
    have d := shift_slope c _ _ h (by simp)
    simpa [smul_eq_mul,show shift c 0 = 0 by simp [shift]] using
      (d.sub ((hasDerivAt_id' (0:ℝ)).mul_const m)).tendsto_slope_zero_right
  unfold leading
  apply (((one a (m11 p)).mul (one b (m22 r))).sub
    (tendsto_const_nhds (x := mix r p ^ 2))).congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  have hn : t ≠ 0 := ne_of_gt (show 0 < t from ht)
  unfold det
  field_simp

theorem windows (a b : ℂ) (r p : ℝ) (hr : r ≠ 0) (hp : p ≠ 0)
    (ha : 0 < a.im) (hb : 0 < b.im) :
    ∃ l m u : ℝ, 0 < l ∧ l < m ∧ m < u ∧ 0 < leading a b r p l ∧
      leading a b r p m < 0 ∧ 0 < leading a b r p u := by
  let m := m11 p/(2*a.im)
  let n := m22 r/(2*b.im)
  have hm : 0 < m := by unfold m m11; positivity
  have hn : 0 < n := by unfold n m22; positivity
  have h0 : 0 < leading a b r p 0 := by
    have eq : leading a b r p 0 = r^2/361 := by unfold leading m11 m22 mix; ring
    rw [eq]
    positivity
  have hc : Continuous (leading a b r p) := by unfold leading; fun_prop
  have e : ∀ᶠ l in 𝓝[>] (0:ℝ), l < m ∧ 0 < leading a b r p l :=
    ((eventually_lt_nhds hm).and (hc.continuousAt.eventually (lt_mem_nhds h0))).filter_mono
      nhdsWithin_le_nhds
  obtain ⟨l,⟨hl,hl'⟩,h⟩ := (e.and self_mem_nhdsWithin).exists
  refine ⟨l,m,m+n,h,hl,by linarith,hl',?_,?_⟩
  · have em : 2*a.im*m = m11 p := by unfold m; field_simp
    unfold leading
    rw [em, sub_self, zero_mul, zero_sub]
    unfold mix
    exact neg_neg_of_pos (by positivity)
  · have eq : leading a b r p (m+n) = leading a b r p 0 := by
      unfold leading m n
      field_simp
      ring
    rwa [eq]

/-- Two positive roots at order t, separated by m*t. No regularity of
a selected branch and no enumeration of the remaining roots are required. -/
theorem two_scales (a b : ℂ) (r p : ℝ) (hr : r ≠ 0) (hp : p ≠ 0)
    (ha : 0 < a.im) (hb : 0 < b.im) :
    ∃ l m u : ℝ, 0 < l ∧ l < m ∧ m < u ∧
      ∀ᶠ t in 𝓝[>] (0 : ℝ), ∃ x z, t * l < x ∧ x < t * m ∧ t * m < z ∧ z < t * u ∧
        det a b r p t x = 0 ∧ det a b r p t z = 0 := by
  obtain ⟨l,m,u,hl,lm,mu,el,em,eu⟩ := windows a b r p hr hp ha hb
  refine ⟨l,m,u,hl,lm,mu,?_⟩
  filter_upwards [(rescale a b r p l).eventually (lt_mem_nhds el),
    (rescale a b r p m).eventually (gt_mem_nhds em),
    (rescale a b r p u).eventually (lt_mem_nhds eu),
    self_mem_nhdsWithin] with t L M U ht
  have pos : 0 < t := ht
  have dl := pos_of_mul_pos_right L (sq_nonneg _)
  have du := pos_of_mul_pos_right U (sq_nonneg _)
  have dm : det a b r p t (t*m) < 0 := by
    by_contra! h
    exact (not_lt_of_ge (mul_nonneg (sq_nonneg _) h)) M
  have hc : Continuous (det a b r p t) := by unfold det shift; fun_prop
  obtain ⟨x,⟨hx,xm⟩,ex⟩ := intermediate_value_Ioo' (mul_le_mul_of_nonneg_left lm.le pos.le)
    hc.continuousOn (show (0:ℝ) ∈ Set.Ioo (det a b r p t (t*m)) (det a b r p t (t*l)) from ⟨dm,dl⟩)
  obtain ⟨z,⟨mz,zu⟩,ez⟩ := intermediate_value_Ioo (mul_le_mul_of_nonneg_left mu.le pos.le)
    hc.continuousOn (show (0:ℝ) ∈ Set.Ioo (det a b r p t (t*m)) (det a b r p t (t*u)) from ⟨dm,du⟩)
  exact ⟨x,z,hx,xm,mz,zu,ex,ez⟩

end
end LeanMetric
