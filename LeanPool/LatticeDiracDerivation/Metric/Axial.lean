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
public import LeanPool.LatticeDiracDerivation.Metric.Scaling

/-! # Spatial multipliers for axial waves -/

@[expose] public section
namespace LeanMetric
open LeanGauge LeanDirac
noncomputable section
variable {S : Type}
open Filter Topology

/-- Phase multiplier for a C19 bond with axial displacement in {-1, 0, 1}. -/
def multiplier (k : ℝ) (m : ℤ) : ℂ :=
  if m = 0 then 1 else if m = 1 then circle k else star (circle k)

/-- Assumes a compatible wave on this grid. Its wavenumber need not be
available on every finite torus. -/
theorem axial_eigen (G : C19Lattice S) (f : S → ℂ) (k : ℝ)
    (hf : ∀ i n, f (G.neighbor i n) = multiplier k (c19Coord 2 n) * f i) :
    Eigen G f (24 * (1 - Real.cos k)) := by
  intro i
  have h : circle k + star (circle k) = 2 * (Real.cos k : ℂ) := by
    rw [two_mul]
    apply Complex.ext <;> simp only [circle, Complex.add_re, Complex.add_im, Complex.star_def,
      Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  simp only [Complex.star_def, Complex.ofReal_cos] at h
  unfold lap
  simp only [hf]
  norm_num [Fin.sum_univ_succ, c19Weight, c19Coord, multiplier]
  linear_combination 12 * f i * h

theorem axial_limit (h : ℝ) :
    Tendsto (fun k => axial h k / k ^ 2) (𝓝[>] 0) (𝓝 (12 * h ^ 2)) := by
  have d : HasDerivAt (fun x : ℝ => Real.sin (x/2)) (1/2) 0 := by
    simpa using! ((hasDerivAt_id' (0:ℝ)).div_const 2).sin
  have l : Tendsto (fun k => k⁻¹ * Real.sin (k/2)) (𝓝[>] 0) (𝓝 (1/2)) := by
    simpa [smul_eq_mul] using d.tendsto_slope_zero_right
  have e : (fun k => axial h k / k^2) =
      fun k => 48*h^2*(k⁻¹*Real.sin (k/2))^2 := by
    funext k
    have q := Real.cos_two_mul_eq_one_sub (k/2)
    rw [show 2*(k/2) = k by ring] at q
    unfold axial
    rw [q, div_eq_mul_inv, ← inv_pow]
    ring
  rw [e]
  convert (l.pow 2).const_mul (48*h^2) using 2
  ring

theorem axial_quadratic (a b : ℂ) (r p h : ℝ) (hr : r ≠ 0) (hp : p ≠ 0)
    (ha : 0 < a.im) (hb : 0 < b.im) (hh : h ≠ 0) :
    ∃ c C : ℝ, 0 < c ∧ ∀ᶠ k in 𝓝[>] (0 : ℝ), ∃ x z,
      c * k ^ 2 < x ∧ x < z ∧ z < C * k ^ 2 ∧
      det a b r p (axial h k) x = 0 ∧ det a b r p (axial h k) z = 0 := by
  obtain ⟨l,m,u,hl,lm,mu,e⟩ := two_scales a b r p hr hp ha hb
  have hu := (hl.trans lm).trans mu
  have hh' : 0 < h^2 := sq_pos_of_ne_zero hh
  have lo : 6*h^2 < 12*h^2 := by linarith
  have hi : 12*h^2 < 18*h^2 := by linarith
  have L := axial_limit h
  have bound : ∀ᶠ k in 𝓝[>] (0:ℝ), 6*h^2*k^2 < axial h k ∧ axial h k < 18*h^2*k^2 := by
    filter_upwards [L.eventually (lt_mem_nhds lo), L.eventually (gt_mem_nhds hi),
      self_mem_nhdsWithin] with k l' u' hk
    have hk' : 0 < k := hk
    exact ⟨(lt_div_iff₀ (by positivity : 0 < k^2)).mp l',
      (div_lt_iff₀ (by positivity : 0 < k^2)).mp u'⟩
  have t : Tendsto (axial h) (𝓝[>] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · have hc : Continuous (axial h) := by unfold axial; fun_prop
      simpa [axial] using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    · filter_upwards [bound] with k ek
      exact lt_of_le_of_lt (by positivity) ek.1
  refine ⟨6*h^2*l,18*h^2*u,by positivity,?_⟩
  filter_upwards [bound, t.eventually e] with k hk ek
  obtain ⟨x,z,hx,xm,mz,zu,ex,ez⟩ := ek
  refine ⟨x,z,?_,xm.trans mz,?_,ex,ez⟩
  · linarith [mul_lt_mul_of_pos_right hk.1 hl]
  · linarith [mul_lt_mul_of_pos_right hk.2 hu]

end
end LeanMetric
