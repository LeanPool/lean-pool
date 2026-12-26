/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C179Clock.C179Analytic.FourGeneratorRecurrence
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # Principal Complex Host

Support for the physical clock synchronization theorem. -/

@[expose] public section
noncomputable section
namespace C179Analytic.PrincipalComplexHost
open Set Filter Topology Matrix UpperHalfPlane RecurrenceCountableAtlas NativeUpperHalfClock
  FourGeneratorRecurrence
open scoped UpperHalfPlane MatrixGroups

-- Original two defining expressions, in a deliberately disjoint namespace:
-- joining these to a particular historical owner will be a definitional check,
-- not an unverified duplicate declaration in the owner's namespace.
/-- Complex rational continuation of the hyperbolic distance cosh in the receiver height. -/
def b1NativeHeightCosh (x : ℝ) (p : ℍ) (z : ℂ) : ℂ :=
  (((x - p.re : ℝ) : ℂ)^2 + z^2 + (p.im : ℂ)^2)/(2*z*(p.im : ℂ))

/-- The principal logarithmic inverse of cosh used for the complexified receiver height. -/
def b1NativeHeightLog (x : ℝ) (p : ℍ) (z : ℂ) : ℂ :=
  Complex.log (b1NativeHeightCosh x p z + (b1NativeHeightCosh x p z ^ 2 - 1) ^ (1/2 : ℂ))

private theorem heightCosh_read (w p : ℍ) :
    b1NativeHeightCosh w.re p (w.im : ℂ) = (Real.cosh (dist w p) : ℂ) := by
  rw [UpperHalfPlane.cosh_dist']
  simp only [b1NativeHeightCosh, Complex.ofReal_div, Complex.ofReal_add,
    Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_ofNat]

private theorem complex_pos_sqrt_read {t : ℝ} (ht : 0 ≤ t) :
    (Real.sqrt t : ℂ) = (t : ℂ) ^ (1/2 : ℂ) := by
  rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow ht]
  norm_num

private theorem heightLog_inside {z : ℂ} {c : ℝ} (hz : z = (c : ℂ)) (hc : 1 ≤ c) :
    z + (z^2 - 1) ^ (1/2 : ℂ) = ((c + Real.sqrt (c^2 - 1) : ℝ) : ℂ) := by
  have hr : (c : ℂ)^2 - 1 = ((c^2 - 1 : ℝ) : ℂ) := by
    simp only [Complex.ofReal_sub, Complex.ofReal_pow, Complex.ofReal_one]
  have hreal : 0 ≤ c^2 - 1 := sub_nonneg.mpr (one_le_pow₀ hc)
  rw [hz, hr, ← complex_pos_sqrt_read hreal, Complex.ofReal_add]

private theorem heightLog_read (w p : ℍ) :
    b1NativeHeightLog w.re p (w.im : ℂ) = (dist w p : ℂ) := by
  let c := Real.cosh (dist w p)
  have hc : 1 ≤ c := Real.one_le_cosh _
  have hpos : 0 < c + Real.sqrt (c^2 - 1) :=
    add_pos_of_pos_of_nonneg (lt_of_lt_of_le zero_lt_one hc) (Real.sqrt_nonneg _)
  unfold b1NativeHeightLog
  rw [heightLog_inside (heightCosh_read w p) hc, ← Complex.ofReal_log hpos.le]
  change (Real.arcosh (Real.cosh (dist w p)) : ℂ) = _
  rw [Real.arcosh_cosh dist_nonneg]

private theorem heightLog_analytic (w p : ℍ) (hne : w ≠ p) :
    AnalyticAt ℂ (b1NativeHeightLog w.re p) (w.im : ℂ) := by
  let z₀ : ℂ := w.im
  let C := b1NativeHeightCosh w.re p
  let c := Real.cosh (dist w p)
  have hZ : AnalyticAt ℂ (fun z : ℂ => z) z₀ := analyticAt_id
  have hn : 2*z₀*(p.im : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr w.im_ne_zero))
      (Complex.ofReal_ne_zero.mpr p.im_ne_zero)
  have hC : AnalyticAt ℂ C z₀ :=
    ((analyticAt_const.fun_add (hZ.pow 2)).fun_add analyticAt_const).div
      ((analyticAt_const.fun_mul hZ).fun_mul analyticAt_const) hn
  have hCread : C z₀ = (c : ℂ) := heightCosh_read w p
  have hc : 1 < c := Real.one_lt_cosh.mpr (dist_ne_zero.mpr hne)
  have hrad : C z₀ ^ 2 - 1 ∈ Complex.slitPlane := by
    rw [hCread, ← show ((c^2 - 1 : ℝ) : ℂ) = (c : ℂ)^2 - 1 by
      simp only [Complex.ofReal_sub, Complex.ofReal_pow, Complex.ofReal_one]]
    exact Complex.ofReal_mem_slitPlane.mpr (sub_pos.mpr (one_lt_pow₀ hc (by decide)))
  have hInside : C z₀ + (C z₀ ^ 2 - 1) ^ (1/2 : ℂ) ∈ Complex.slitPlane := by
    rw [heightLog_inside hCread hc.le]
    exact Complex.ofReal_mem_slitPlane.mpr
      (add_pos_of_pos_of_nonneg (zero_lt_one.trans hc) (Real.sqrt_nonneg _))
  exact (hC.fun_add (((hC.pow 2).fun_sub analyticAt_const).cpow analyticAt_const hrad)).clog hInside


private theorem sigma_norm (A : GL (Fin 2) ℝ) (z : ℂ) : ‖UpperHalfPlane.σ A z‖ = ‖z‖ := by
  unfold UpperHalfPlane.σ
  split_ifs <;> simp

private theorem fractional_difference (A : GL (Fin 2) ℝ) (u v : ℍ) :
    UpperHalfPlane.num A u / UpperHalfPlane.denom A u - UpperHalfPlane.num A v /
      UpperHalfPlane.denom A v =
      (A.det.val : ℂ)*((u:ℂ)-(v:ℂ))/(UpperHalfPlane.denom A u*UpperHalfPlane.denom A v) := by
  field_simp [UpperHalfPlane.denom_ne_zero A u,UpperHalfPlane.denom_ne_zero A v]
  simp only [UpperHalfPlane.num,UpperHalfPlane.denom,GeneralLinearGroup.val_det_apply,
    A.val.det_fin_two,Complex.ofReal_sub,Complex.ofReal_mul]
  ring

private theorem moved_plane_dist (A : GL (Fin 2) ℝ) (u v : ℍ) :
    dist ((A•u:ℍ):ℂ) ((A•v:ℍ):ℂ) =
      |A.det.val| * dist (u:ℂ) (v:ℂ)/(‖UpperHalfPlane.denom A u‖*‖UpperHalfPlane.denom A v‖) := by
  rw [Complex.dist_eq,UpperHalfPlane.coe_smul,UpperHalfPlane.coe_smul,← map_sub,
    fractional_difference, sigma_norm, norm_div, norm_mul, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, Complex.dist_eq]

/-- Isometry for all projective representatives, including negative determinant. -/
theorem projective_distance (g : PGL(2, ℝ)) (u v : ℍ) : dist (g • u) (g • v) = dist u v := by
  obtain ⟨A,rfl⟩ := ProjGenLinGroup.mk_surjective g
  rw [UpperHalfPlane.pglMk_smul,UpperHalfPlane.pglMk_smul]
  apply Real.cosh_injOn dist_nonneg dist_nonneg
  rw [UpperHalfPlane.cosh_dist,UpperHalfPlane.cosh_dist,moved_plane_dist,
    UpperHalfPlane.im_smul_eq_div_normSq,UpperHalfPlane.im_smul_eq_div_normSq]
  rw [Complex.normSq_eq_norm_sq,Complex.normSq_eq_norm_sq]
  have hu := norm_ne_zero_iff.mpr (UpperHalfPlane.denom_ne_zero A u)
  have hv := norm_ne_zero_iff.mpr (UpperHalfPlane.denom_ne_zero A v)
  have hA := abs_ne_zero.mpr A.det.ne_zero
  field_simp [hu,hv,hA,u.im_ne_zero,v.im_ne_zero]

private def atHeight (w : ℍ) (t : ℝ) (ht : 0 < t) : ℍ := ⟨⟨w.re,t⟩,ht⟩

private theorem dist_at_height (g : PGL(2, ℝ)) (u w : ℍ) (t : ℝ) (ht : 0 < t) :
    nativeDist g (height u w t) = dist (atHeight w t ht) (g⁻¹ • u) := by
  have hp : positive (height u w t) := ⟨u.im_pos,ht⟩
  have hU : point 0 1 (height u w t) hp.1 = u := by
    apply UpperHalfPlane.ext
    change (u.re : ℂ)+(u.im : ℂ)*Complex.I=(u:ℂ)
    exact Complex.re_add_im u
  have hW : point 2 3 (height u w t) hp.2 = atHeight w t ht := by
    apply UpperHalfPlane.ext
    change (w.re : ℂ)+(t : ℂ)*Complex.I=(⟨w.re,t⟩ : ℂ)
    exact Complex.re_add_im (⟨w.re,t⟩ : ℂ)
  rw [nativeDist,dite_eq_left hp,hU,hW,← projective_distance g (atHeight w t ht) (g⁻¹ • u),
    smul_inv_smul,dist_comm]

/-- The same host of the four-generator height-line theorem, not a new
analytic selection, is the exact principal complex height logarithm at
the physical inverse site as a real germ and is holomorphic at the base. -/
theorem physical_inverse_site_principal (g : PGL(2, ℝ)) (u w : ℍ)
    (hx : 0 < nativeDist g (height u w w.im)) :
    AnalyticAt ℂ (b1NativeHeightLog w.re (g⁻¹ • u)) (w.im:ℂ) ∧
    (fun t : ℝ => b1NativeHeightLog w.re (g⁻¹ • u) (t:ℂ)) =ᶠ[𝓝 w.im]
      (fun t => (nativeDist g (height u w t) : ℂ)) := by
  have hcenter : atHeight w w.im w.im_pos = w := by
    exact UpperHalfPlane.ext_re_im rfl rfl
  have hd := dist_at_height g u w w.im w.im_pos
  rw [hcenter] at hd
  have hne : w ≠ g⁻¹ • u := dist_pos.mp (hd ▸ hx)
  refine ⟨heightLog_analytic _ _ hne,?_⟩
  filter_upwards [lt_mem_nhds w.im_pos] with t ht
  change b1NativeHeightLog (atHeight w t ht).re (g⁻¹ • u) ((atHeight w t ht).im:ℂ) = _
  rw [heightLog_read,dist_at_height g u w t ht]

end C179Analytic.PrincipalComplexHost
