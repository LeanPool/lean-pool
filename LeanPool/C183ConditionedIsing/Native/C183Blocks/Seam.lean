/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.C183ConditionedIsing.Native.C183Blocks.ProductLaw

/-! Exact variance of all omitted plaquette origins, including the wrap
and incomplete strips. It uses the cubic field, not the local full score. -/

@[expose] public section

namespace C183Blocks
noncomputable section

variable {L b : ℕ} [NeZero L]

open Classical Finset Filter Topology MeasureTheory C183Fair C183Gradient C183Dipole C183Screened in
/-- The plaquette origins omitted by the full-block decomposition. -/
def seamOrigins (L b : ℕ) [NeZero L] : Finset (Site L) := univ \ keptOrigins L b

open Classical Finset Filter Topology MeasureTheory C183Fair C183Gradient C183Dipole C183Screened in
theorem exact_actual_seam_origin_count (L b : ℕ) [NeZero L] :
    (seamOrigins L b).card=L^2-(L/b)^2*(b-1)^2 := by
  unfold seamOrigins
  rw [card_sdiff_of_subset (subset_univ _),card_univ,grid_card,exact_actual_kept_origin_count]

open Classical Finset Filter Topology MeasureTheory C183Fair C183Gradient C183Dipole C183Screened in
theorem native_full_vertical_is_retained_plus_seam (L3 : 3 ≤ L) (a : Site L → Bool) :
    verticalCurrent (curryMarks a)=cubicSubsetSum (keptOrigins L b) a+
      cubicSubsetSum (seamOrigins L b) a := by
  rw [actual_vertical_current_is_sum_cubics L3]
  unfold cubicSubsetSum seamOrigins
  rw [add_comm,sum_sdiff (subset_univ _)]

open Classical Finset Filter Topology MeasureTheory C183Fair C183Gradient C183Dipole C183Screened in
theorem actual_native_seam_centered_and_exact_second_moment (L3 : 3 ≤ L) :
    fairMean (cubicSubsetSum (seamOrigins L b))=0 ∧
      fairMean (fun a=>(cubicSubsetSum (seamOrigins L b) a)^2)=
        ((L:ℝ)^2-((L/b:ℕ):ℝ)^2*((b-1:ℕ):ℝ)^2)/16 := by
  have le : (L/b)^2*(b-1)^2≤L^2 := by
    rw [←exact_actual_kept_origin_count,←grid_card,←card_univ]
    exact card_le_univ _
  refine ⟨cubic_subset_exact_fair_center L3 _,?_⟩
  rw [exact_actual_cubic_subset_variance L3,exact_actual_seam_origin_count,Nat.cast_sub le]
  push_cast
  rfl

open Classical Finset Filter Topology MeasureTheory C183Fair C183Gradient C183Dipole C183Screened in
/-- The omitted plaquettes' fair-law cubic variance after side-length normalization. -/
def seamRelativeVariance (L b : ℕ) : ℝ :=
  (1-((((L/b:ℕ):ℝ)/(L:ℝ))*((b-1:ℕ):ℝ))^2)/16

open Classical Finset Filter Topology MeasureTheory C183Fair C183Gradient C183Dipole C183Screened in
theorem normalized_native_seam_second_moment_exact (L3 : 3 ≤ L) :
    fairMean (fun a : Site L→Bool=>
      ((verticalCurrent (curryMarks a)-cubicSubsetSum (keptOrigins L b) a)/(L:ℝ))^2)=
      seamRelativeVariance L b := by
  have lp : (0:ℝ)<L := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne L)
  have e (a : Site L→Bool) : verticalCurrent (curryMarks a)-cubicSubsetSum (keptOrigins L b) a=
      cubicSubsetSum (seamOrigins L b) a := by
    rw [native_full_vertical_is_retained_plus_seam L3]
    ring
  simp_rw [e, div_pow,div_eq_mul_inv, mul_comm ((cubicSubsetSum (seamOrigins L b) _)^2)]
  rw [fair_mean_const_mul,(actual_native_seam_centered_and_exact_second_moment (L:=L) (b:=b) L3).2]
  unfold seamRelativeVariance
  field_simp [lp.ne']

open Classical Finset Filter Topology MeasureTheory C183Fair C183Gradient C183Dipole C183Screened in
theorem fixed_native_block_count_ratio {b : ℕ} (bp : 0 < b) :
    Tendsto (fun L : ℕ=>((L/b:ℕ):ℝ)/(L:ℝ)) atTop (𝓝 (1/(b:ℝ))) := by
  have br : (0:ℝ)<b := by exact_mod_cast bp
  have rem : Tendsto (fun L : ℕ=>((L%b:ℕ):ℝ)/((b:ℝ)*(L:ℝ))) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
    · exact Eventually.of_forall (fun n=>by positivity)
    · filter_upwards [eventually_ge_atTop (1:ℕ)] with n n1
      have nr : (0:ℝ)<n := by exact_mod_cast (lt_of_lt_of_le (by decide : 0<1) n1)
      have t : ((n%b:ℕ):ℝ)≤b := by exact_mod_cast (Nat.mod_lt n bp).le
      apply (div_le_iff₀ (mul_pos br nr)).mpr
      change ((n%b:ℕ):ℝ)≤(n:ℝ)⁻¹*((b:ℝ)*(n:ℝ))
      rw [mul_comm (b:ℝ) (n:ℝ),←mul_assoc,inv_mul_cancel₀ nr.ne',one_mul]
      exact t
  have c : Tendsto (fun L : ℕ=>1/(b:ℝ)-((L%b:ℕ):ℝ)/((b:ℝ)*(L:ℝ))) atTop (𝓝 (1/(b:ℝ))) := by
    simpa using (tendsto_const_nhds : Tendsto (fun _ : ℕ=>1/(b:ℝ)) atTop (𝓝 (1/(b:ℝ)))).sub rem
  apply c.congr'
  filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
  have nr : (0:ℝ)<n := by exact_mod_cast (lt_of_lt_of_le (by decide : 0<1) hn)
  have eq : (b:ℝ)*((n/b:ℕ):ℝ)+((n%b:ℕ):ℝ)=n := by
    exact_mod_cast Nat.div_add_mod n b
  field_simp [nr.ne',br.ne']
  linarith only [eq]

open Classical Finset Filter Topology MeasureTheory C183Fair C183Gradient C183Dipole C183Screened in
theorem true_seam_variance_limit {b : ℕ} (b2 : 2 ≤ b) :
    Tendsto (fun L : ℕ=>seamRelativeVariance L b) atTop
      (𝓝 ((1-(((b:ℝ)-1)/(b:ℝ))^2)/16)) := by
  have h := fixed_native_block_count_ratio (show 0<b by omega)
  have r := h.mul_const (((b-1:ℕ):ℝ))
  have u := (tendsto_const_nhds : Tendsto (fun _ : ℕ=>(1:ℝ)) atTop (𝓝 1)).sub (r.pow 2)
  have c : ((b-1:ℕ):ℝ)=(b:ℝ)-1 := by
    exact_mod_cast (Nat.cast_sub (by omega : 1≤b) : ((b-1:ℕ):ℝ)=(b:ℝ)-(1:ℕ))
  simpa [seamRelativeVariance,c,div_eq_mul_inv,mul_comm,mul_left_comm,
    mul_assoc] using u.div_const (16:ℝ)

open Classical Finset Filter Topology MeasureTheory C183Fair C183Gradient C183Dipole C183Screened in
theorem actual_seam_variance_limit_le {b : ℕ} (b2 : 2 ≤ b) :
    (1-(((b:ℝ)-1)/(b:ℝ))^2)/16≤1/(8*(b:ℝ)) := by
  have b0 : (0:ℝ)<b := by exact_mod_cast (show 0<b by omega)
  have h : (1-(((b:ℝ)-1)/(b:ℝ))^2)/16=1/(8*(b:ℝ))-1/(16*(b:ℝ)^2) := by
    field_simp [b0.ne']; ring
  rw [h]
  exact sub_le_self _ (by positivity)

end
end C183Blocks
