/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.A62U12.ZZBIntegratedCrossing

/-! At the finest level there is no positive exclusion margin. The threshold
neighborhood is paid by its actual width, not by a divergent fourth-moment bound. -/

@[expose] public section
noncomputable section
namespace A62U12.Accuracy
open MeasureTheory Set Filter Real
/-- Indicator of the closed interval of radius `a` around `z`. -/
def near (z a : ℝ) := (Icc (z-a) (z+a)).indicator (fun _ => (1:ℝ))
theorem near_area (z : ℝ) {a : ℝ} (ha : 0 ≤ a) : ∫ t : ℝ, near z a t = 2*a := by
  rw [near,integral_indicator measurableSet_Icc,setIntegral_const,smul_eq_mul,mul_one,
      volume_real_Icc_of_le (by linarith)]; ring

theorem last_point (R n : ℕ) {t : ℝ} (ht : 0 ≤ t) (z : ℝ) {a : ℝ} (ha : 0 < a)
    (hn : 0 < n) (hR : 0 < R) :
    wt t*crossing R n t.toNNReal z 0 ≤ near z a t+
      ((3600/(n:ℝ)^2)*profile z a t+(3*(n:ℝ)/R)*(wt t*t)) := by
  have w := wt_bounds ht
  by_cases close : |t-z| ≤ a
  · have c := (crossing_range R n t.toNNReal z 0).2
    obtain ⟨l,r⟩ := abs_le.mp close
    have mem : t∈Icc (z-a) (z+a) := ⟨by linarith,by linarith⟩
    have p : 0≤(3600/(n:ℝ)^2)*profile z a t := by unfold profile; positivity
    have q : 0≤3*(n:ℝ)/R*(wt t*t) := mul_nonneg (by positivity) (mul_nonneg w.1 ht)
    rw [near,Set.indicator_of_mem mem]
    linarith only [p,q,(mul_le_of_le_one_right w.1 c).trans w.2]
  · have sep : a < |t-z| := lt_of_not_ge close
    have pos : 0 < |t-z| := ha.trans sep
    have base := weighted_point R n ht z 0 hn hR (by simpa using pos)
    have cap : profile z 0 t ≤ 16*profile z a t := by
      unfold profile
      simp only [add_zero]
      rw [mul_one_div,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
      have p := pow_le_pow_left₀ (by positivity : 0 ≤ |t-z|+a) (by linarith : |t-z|+a≤2*|t-z|) 4
      linarith only [p]
    have p := mul_le_mul_of_nonneg_left cap (show 0≤225/(n:ℝ)^2 by positivity)
    have q : 0≤near z a t := by unfold near; apply Set.indicator_nonneg; norm_num
    rw [show 225/(n:ℝ)^2*(16*profile z a t)=3600/(n:ℝ)^2*profile z a t by ring] at p
    linarith only [base,p,q]

theorem last_error (R n : ℕ) (z : ℝ) {a : ℝ} (ha : 0 < a) (hn : 0 < n) (hR : 0 < R) :
    error R n z 0 ≤ 2*a+2400/((n:ℝ)^2*a^3)+9*(n:ℝ)/R := by
  have hi : Integrable (near z a) := by
    by_contra h; have q := near_area z ha.le; rw [integral_undef h] at q; linarith
  have j0 := hi.integrableOn (s:=Ioi (0:ℝ))
  have j1 := (profile_integrable z ha).integrableOn (s:=Ioi (0:ℝ)) |>.const_mul (3600/(n:ℝ)^2)
  have j2 := age_integr.const_mul (3*(n:ℝ)/R)
  have b := integral_mono_ae (error_integrable R n z 0) (j0.add (j1.add j2)) (by
    filter_upwards [ae_restrict_mem (μ:=volume) (s:=Ioi (0:ℝ)) measurableSet_Ioi] with t ht
    exact last_point R n ht.out.le z ha hn hR)
  have p := setIntegral_le_integral (s:=Ioi (0:ℝ)) (profile_integrable z ha)
    (ae_of_all _ (fun x => by unfold profile; positivity))
  have q := setIntegral_le_integral (s:=Ioi (0:ℝ)) hi
    (ae_of_all _ (fun x => by unfold near; apply Set.indicator_nonneg; norm_num))
  rw [profile_area z ha] at p; rw [near_area z ha.le] at q
  calc
    _ ≤ _ := b
    _ = (∫ t : ℝ in Ioi 0, near z a t) + ((3600/(n:ℝ)^2)*(∫ t : ℝ in Ioi 0,
      profile z a t)+(3*(n:ℝ)/R)*3) := by
      rw [integral_add' j0 (j1.add j2),integral_add' j1
        j2,integral_const_mul,integral_const_mul,biased_age]
    _ ≤ 2*a + ((3600/(n:ℝ)^2)*(2/(3*a^3))+(3*(n:ℝ)/R)*3) := by gcongr
    _ = _ := by ring
end A62U12.Accuracy
