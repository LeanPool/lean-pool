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

public import LeanPool.LatticeDiracDerivation.Metric.Dispersion

/-! # Nonzero coupled amplitudes at a determinant zero -/

@[expose] public section
namespace LeanMetric
open LeanGauge LeanDirac
noncomputable section
open Filter Topology

/-- Sufficiency for the two amplitude equations whenever the mixing is nonzero. -/
theorem amplitudes (a b : ℂ) (r p x h L : ℝ)
    (ha : a + star a = 2 - (h : ℂ) ^ 2 * massA r p)
    (hb : b + star b = 2 - (h : ℂ) ^ 2 * massB r p)
    (nz : h ^ 2 * L * mix r p ≠ 0) (e : det a b r p (h ^ 2 * L) x = 0) :
    ∃ U V : ℂ, U ≠ 0 ∧ V ≠ 0 ∧
      a * (circle x * U) = 2 * U - star a * (star (circle x) * U) +
        (h : ℂ) ^ 2 * (-(massA r p : ℂ) * U - L * ((m11 p : ℂ) * U - mix r p * V)) ∧
      b * (circle x * V) = 2 * V - star b * (star (circle x) * V) +
        (h : ℂ) ^ 2 * (-(massB r p : ℂ) * V - L * ((m22 r : ℂ) * V - mix r p * U)) := by
  unfold det at e
  have nz' : shift a x - h^2*L*m11 p ≠ 0 := by
    intro q
    rw [q, zero_mul] at e
    nlinarith [sq_pos_of_ne_zero nz]
  refine ⟨↑(h^2*L*mix r p), -↑(shift a x-h^2*L*m11 p),
    Complex.ofReal_ne_zero.mpr nz, neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr nz'), ?_, ?_⟩
  · rw [row a _ _ x h L _ _ _ ha]
    ring
  · rw [row b _ _ x h L _ _ _ hb]
    have c := congrArg Complex.ofReal e
    push_cast at c ⊢
    linear_combination -c

theorem roots (a b : ℂ) (r p t y : ℝ) (hr : r ≠ 0) (hp : p ≠ 0)
    (ht : 0 < t) (hy : 0 < y) (ha : t * m11 p < shift a y)
    (he : 0 < det a b r p t y) :
    ∃ x z : ℝ, 0 < x ∧ x < z ∧ z < y ∧ det a b r p t x = 0 ∧ det a b r p t z = 0 := by
  have h0 : 0 < det a b r p t 0 := by
    have e : det a b r p t 0 = t^2*r^2/361 := by
      simp [det, shift, m11, m22, mix]
      ring
    rw [e]
    positivity
  have hc : Continuous (shift a) := by unfold shift; fun_prop
  have hD : Continuous (det a b r p t) := by unfold det shift; fun_prop
  have q : shift a 0 < t*m11 p := by
    rw [show shift a 0 = 0 by simp [shift]]
    exact mul_pos ht (by unfold m11; positivity)
  obtain ⟨m,⟨hm,my⟩,em⟩ := intermediate_value_Ioo hy.le hc.continuousOn
    (show t*m11 p ∈ Set.Ioo (shift a 0) (shift a y) from ⟨q,ha⟩)
  have neg : det a b r p t m < 0 := by
    unfold det
    rw [em, sub_self, zero_mul, zero_sub]
    unfold mix
    exact neg_neg_of_pos (by positivity)
  obtain ⟨x,⟨hx,xm⟩,ex⟩ := intermediate_value_Ioo' hm.le hD.continuousOn
    (show (0:ℝ) ∈ Set.Ioo (det a b r p t m) (det a b r p t 0) from ⟨neg,h0⟩)
  obtain ⟨z,⟨mz,zy⟩,ez⟩ := intermediate_value_Ioo my.le hD.continuousOn
    (show (0:ℝ) ∈ Set.Ioo (det a b r p t m) (det a b r p t y) from ⟨neg,he⟩)
  exact ⟨x,z,hx,xm.trans mz,zy,ex,ez⟩

theorem near_zero (a b : ℂ) (r p : ℝ) (hr : r ≠ 0) (hp : p ≠ 0)
    (ha : 0 < a.im) (hb : 0 < b.im) :
    ∀ᶠ y in 𝓝[>] (0 : ℝ), ∀ᶠ t in 𝓝[>] (0 : ℝ),
      ∃ x z : ℝ, 0 < x ∧ x < z ∧ z < y ∧ det a b r p t x = 0 ∧ det a b r p t z = 0 := by
  have pos (c : ℂ) (hc : 0 < c.im) : ∀ᶠ y in 𝓝[>] (0:ℝ), 0 < shift c y := by
    have l := (shift_slope c id 1 (hasDerivAt_id _) rfl).tendsto_slope_zero_right
    filter_upwards [l.eventually (lt_mem_nhds (show 0 < 2*c.im*1 by positivity)),
      self_mem_nhdsWithin] with y e hy
    have h : 0 < y := hy
    have e' : 0 < y⁻¹ * shift c y := by
      simpa [smul_eq_mul, show shift c 0 = 0 by simp [shift]] using e
    exact pos_of_mul_pos_right e' (by positivity)
  filter_upwards [pos a ha, pos b hb, self_mem_nhdsWithin] with y ay by' hy
  have ha' : Continuous (fun t : ℝ => t*m11 p) := by fun_prop
  have hb' : Continuous (fun t => det a b r p t y) := by unfold det; fun_prop
  have e : 0 < det a b r p 0 y := by simpa [det] using mul_pos ay by'
  filter_upwards [(ha'.continuousWithinAt (s := Set.Ioi 0) (x := 0)).eventually
    (gt_mem_nhds (show (0:ℝ)*m11 p < shift a y by simpa using ay)),
    (hb'.continuousWithinAt (s := Set.Ioi 0) (x := 0)).eventually (lt_mem_nhds e),
    self_mem_nhdsWithin] with t h1 h2 ht
  exact roots a b r p t y hr hp ht hy h1 h2

end
end LeanMetric
