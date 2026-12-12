/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module
public import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Right-side Banach second coefficient from the native first word rule -/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology
namespace C173.Call47

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

private theorem positive_nhdsWindow {d : ℝ} (hd : 0 < d) :
    ∀ᶠ u in 𝓝[Ioi (0:ℝ)] 0, u ∈ Icc 0 d := by
  filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hd)] with u hu hu'
  exact ⟨hu.le,hu'.le⟩

/-- Native right difference quotient of a physical affine path word.
No values on the negative quartic half-line enter the differentiation. -/
theorem nativeProfile_right_first_column {f : ℝ → F} {u : F} {d : ℝ} (hd : 0 < d)
    (h : HasDerivWithinAt f u (Icc (0 : ℝ) d) 0) :
    Tendsto (fun t : ℝ ↦ t⁻¹ • (f t-f 0)) (𝓝[Ioi 0] 0) (𝓝 u) := by
  have h' := h.mono_of_mem_nhdsWithin (positive_nhdsWindow hd)
  have hs := (hasDerivWithinAt_iff_tendsto_slope' (not_lt.mpr (le_rfl : (0:ℝ) ≤ 0))).1 h'
  have he : slope f 0 = fun t ↦ t⁻¹ • (f t-f 0) := funext fun t ↦ by rw [slope_def_module,sub_zero]
  simpa only [he] using hs

/-- Right-side second coefficient of a genuinely differentiable physical
path word. A first-order error bound for its derivative is integrated
by the norm mean-value bound on each positive segment; the exact
coefficient is divided by two. -/
theorem nativeProfile_right_second_column {f f₁ : ℝ → F} {f₂ : F} {d : ℝ} (hd : 0 < d)
    (h₁ : ∀ t ∈ Icc (0 : ℝ) d, HasDerivWithinAt f (f₁ t) (Icc 0 d) t)
    (h₂ : HasDerivWithinAt f₁ f₂ (Icc (0 : ℝ) d) 0) :
    Tendsto (fun g : ℝ ↦ (g^2)⁻¹ • (f g-f 0-g • f₁ 0))
      (𝓝[Ioi 0] 0) (𝓝 ((1/2:ℝ) • f₂)) := by
  have hLim := nativeProfile_right_first_column hd h₂
  let r (t : ℝ) := f t - (f 0+t • f₁ 0+((1/2:ℝ)*t^2) • f₂)
  have hR0 : r 0 = 0 := by simp [r]
  rw [Metric.tendsto_nhds]
  intro ε hε
  have he : 0 < ε/2 := by positivity
  have hEv : ∀ᶠ t in 𝓝[Ioi (0:ℝ)] 0, ‖t⁻¹ • (f₁ t-f₁ 0)-f₂‖ < ε/2 := by
    simpa only [dist_eq_norm] using (Metric.tendsto_nhds.mp hLim) (ε/2) he
  obtain ⟨S,hS,hSE⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hEv
  obtain ⟨b,hb,hbs⟩ := Metric.mem_nhds_iff.mp hS
  have hp (t : ℝ) : HasDerivAt (fun u : ℝ ↦ f 0+u • f₁ 0+((1/2:ℝ)*u^2) • f₂)
      (f₁ 0+t • f₂) t := by
    have hP := (((hasDerivAt_id t).pow 2).const_mul (1/2:ℝ)).smul_const f₂
    have hL := ((hasDerivAt_id t).smul_const (f₁ 0)).const_add (f 0)
    have h := hL.fun_add hP
    apply h.congr_deriv
    simp only [id_eq,one_smul,Nat.cast_ofNat,Nat.reduceSub,pow_one,mul_one]
    congr 2
    ring
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hb),
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hd)] with g hg hgb hgd
  change 0 < g at hg
  have ha (t : ℝ) (ht : t ∈ Icc (0:ℝ) g) :
      HasDerivWithinAt r (f₁ t-(f₁ 0+t • f₂)) (Icc 0 g) t :=
    (((h₁ t ⟨ht.1,ht.2.trans hgd.le⟩).sub (hp t).hasDerivWithinAt).mono
      (Icc_subset_Icc_right hgd.le))
  have hB (t : ℝ) (ht : t ∈ Ico (0:ℝ) g) :
      ‖f₁ t-(f₁ 0+t • f₂)‖ ≤ (ε/2)*g := by
    rcases eq_or_lt_of_le ht.1 with h | h
    · subst t
      simp only [zero_smul,add_zero,sub_self,norm_zero]
      positivity
    · have htS : t ∈ S := hbs (by
        rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos h]
        exact ht.2.trans hgb)
      have hSmall : ‖t⁻¹ • (f₁ t-f₁ 0)-f₂‖ < ε/2 := hSE ⟨htS,h⟩
      have hEq : f₁ t-(f₁ 0+t • f₂) = t • (t⁻¹ • (f₁ t-f₁ 0)-f₂) := by
        rw [smul_sub,smul_smul,mul_inv_cancel₀ h.ne',one_smul]
        abel
      rw [hEq,norm_smul,Real.norm_eq_abs,abs_of_pos h,mul_comm t]
      exact (mul_le_mul_of_nonneg_right hSmall.le h.le).trans
        (mul_le_mul_of_nonneg_left ht.2.le he.le)
  have hR : ‖r g‖ ≤ (ε/2)*g^2 := by
    have h := norm_image_sub_le_of_norm_deriv_le_segment' ha hB g ⟨hg.le,le_rfl⟩
    rw [hR0,sub_zero,sub_zero] at h
    convert h using 1; ring
  have hEq : (g^2)⁻¹ • (f g-f 0-g • f₁ 0)-(1/2:ℝ) • f₂ = (g^2)⁻¹ • r g := by
    unfold r
    simp only [smul_sub,smul_add,smul_smul]
    have hc : (g^2)⁻¹*((1/2:ℝ)*g^2) = 1/2 := by field_simp [hg.ne']
    rw [hc]
    abel
  rw [dist_eq_norm,hEq,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  have h := mul_le_mul_of_nonneg_left hR (by positivity : 0 ≤ (g^2)⁻¹)
  have heq : (g^2)⁻¹*(ε/2*g^2) = ε/2 := by field_simp [hg.ne']
  rw [heq] at h
  exact h.trans_lt (by linarith)

end C173.Call47
