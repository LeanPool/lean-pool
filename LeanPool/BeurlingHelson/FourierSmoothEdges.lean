/-
Copyright (c) 2026 John Tripodo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John Tripodo
-/
-- Modified by Lean Pool for its public library.

module

public import LeanPool.BeurlingHelson.FourierSmoothGate
public import LeanPool.BeurlingHelson.FourierConcreteGates
public import LeanPool.BeurlingHelson.LogLift

/-! # Endpoints and differences along smoothing paths -/

@[expose] public section
namespace FourierBank

noncomputable section
namespace FourierSmoothEdges
open MeasureTheory FourierMeasureTransfer FourierMeasureGates FourierReverseGates FourierSmoothGate
open FourierHitCover FourierSmoothFloor
open scoped BigOperators
variable (ν : Measure ℝ) [IsFiniteMeasure ν]

theorem smoothPath_zero (w : ℝ → ℝ) (δ : ℝ) : smoothPath w δ 0=fun _=>1 := by
  funext x
  unfold smoothPath smoothPow
  rw [ite_eq_left (by norm_num : (0:ℝ)≤1),Real.rpow_zero]

theorem smoothPath_two (w : ℝ → ℝ) (δ : ℝ) : smoothPath w δ 2=w := by
  funext x
  unfold smoothPath
  norm_num

theorem smoothPath_one_mask (δ t : ℝ) (hd : 0 < δ) : smoothPath (fun _=>1) δ t=fun _=>1 := by
  have h1 : regularize δ 1=1 := by unfold regularize; exact div_self (by positivity)
  funext x
  unfold smoothPath smoothPow smoothBase
  rw [h1]
  split
  · exact Real.one_rpow _
  · ring

theorem smoothSkipped_difference (θ : ℝ → ℂ) (x : ℝ) (U V w : ℝ → ℝ) (δ t γ : ℝ)
    (hθm : Measurable θ) (hθ : ∀ x, ‖θ x‖ ≤ 1)
    (hUm : Measurable U) (hVm : Measurable V) (hwm : Measurable w)
    (hU : unitBound U) (hV : unitBound V) (hw : unitBound w)
    (hd : 0 < δ) (ht : 0 ≤ t) (ht2 : t ≤ 2)
    (hdrop : (∫ x, U x * (1 - w x) ∂ν) ≤ γ) :
    ‖maskedFourier ν θ (fun y=>(U y*V y*smoothPath w δ t y:ℝ)) x -
      maskedFourier ν θ (fun y=>(U y*V y:ℝ)) x‖≤γ :=
  discarded_factor_difference ν θ x U V w (smoothPath w δ t) γ hθm hθ hUm hVm hwm
    (smoothPath_measurable w δ t hwm hw hd ht) hU hV hw
    (smoothPath_bounds w δ t hw hd ht ht2) (fun y=>(smoothPath_properties w δ t hw hd ht ht2 y).1)
        hdrop

theorem smoothSkipped_mixed_square (θ : ℝ → ℂ) (x : ℝ) (U w z : ℝ → ℝ) (δ r s γ : ℝ)
    (hθm : Measurable θ) (hθ : ∀ x, ‖θ x‖ ≤ 1)
    (hUm : Measurable U) (hwm : Measurable w) (hzm : Measurable z)
    (hU : unitBound U) (hw : unitBound w) (hz : unitBound z)
    (hd : 0 < δ) (hr : 0 ≤ r) (hr2 : r ≤ 2) (hs : 0 ≤ s) (hs2 : s ≤ 2)
    (hγ : γ ≤ 1 / 20)
    (hdrop : (∫ y, U y * (1 - w y) ∂ν) ≤ γ)
    (hgate : 9 / 10 < ‖maskedFourier ν θ (fun y => (U y * smoothPath z δ s y : ℝ)) x‖) :
    4/5<‖maskedFourier ν θ (fun y=>(U y*smoothPath w δ r y*smoothPath z δ s y:ℝ)) x‖ := by
  have H:=smoothSkipped_difference ν θ x U (smoothPath z δ s) w δ r γ hθm hθ hUm
    (smoothPath_measurable z δ s hzm hz hd hs) hwm hU (smoothPath_bounds z δ s hz hd hs hs2) hw hd
        hr hr2 hdrop
  have he : (fun y => ((U y*smoothPath z δ s y*smoothPath w δ r y:ℝ):ℂ)) =
      (fun y => ((U y*smoothPath w δ r y*smoothPath z δ s y:ℝ):ℂ)) := by funext y;congr 1;ring
  rw [he] at H
  have htri := norm_sub_norm_le
    (maskedFourier ν θ (fun y=>(U y*smoothPath z δ s y:ℝ)) x)
    (maskedFourier ν θ (fun y=>(U y*smoothPath w δ r y*smoothPath z δ s y:ℝ)) x)
  rw [norm_sub_rev] at htri
  linarith

theorem smoothSkipped_double_square (θ : ℝ → ℂ) (x : ℝ) (U w z : ℝ → ℝ) (δ r s γ : ℝ)
    (hθm : Measurable θ) (hθ : ∀ x, ‖θ x‖ ≤ 1)
    (hUm : Measurable U) (hwm : Measurable w) (hzm : Measurable z)
    (hU : unitBound U) (hw : unitBound w) (hz : unitBound z)
    (hd : 0 < δ) (hr : 0 ≤ r) (hr2 : r ≤ 2) (hs : 0 ≤ s) (hs2 : s ≤ 2)
    (hγ : γ ≤ 1 / 20)
    (hwDrop : (∫ y, U y * (1 - w y) ∂ν) ≤ γ)
    (hzDrop : (∫ y, U y * (1 - z y) ∂ν) ≤ γ)
    (hgood : 3 / 4 ≤ ‖maskedFourier ν θ (fun y => (U y : ℂ)) x‖) :
    1/2<‖maskedFourier ν θ (fun y=>(U y*smoothPath w δ r y*smoothPath z δ s y:ℝ)) x‖ := by
  have H1 := smoothSkipped_difference ν θ x U (fun _=>1) w δ r γ hθm hθ hUm measurable_const
    hwm hU (fun _=>by norm_num) hw hd hr hr2 hwDrop
  simp only [mul_one] at H1
  have H2 := smoothSkipped_difference ν θ x U (smoothPath w δ r) z δ s γ hθm hθ hUm
    (smoothPath_measurable w δ r hwm hw hd hr) hzm hU (smoothPath_bounds w δ r hw hd hr hr2) hz hd
        hs hs2 hzDrop
  have htri1 := norm_sub_norm_le (maskedFourier ν θ (fun y=>(U y:ℂ)) x)
    (maskedFourier ν θ (fun y=>(U y*smoothPath w δ r y:ℝ)) x)
  rw [norm_sub_rev] at htri1
  have htri2 := norm_sub_norm_le (maskedFourier ν θ (fun y=>(U y*smoothPath w δ r y:ℝ)) x)
    (maskedFourier ν θ (fun y=>(U y*smoothPath w δ r y*smoothPath z δ s y:ℝ)) x)
  rw [norm_sub_rev] at htri2
  linarith

theorem smoothPath_formula (w : ℝ → ℝ) (δ t : ℝ) (x : ℝ) :
    smoothPath w δ t x=smoothBase w δ x^(min t 1)+max (t-1) 0*(w x-smoothBase w δ x) := by
  by_cases ht : t≤1
  · rw [smoothPath,ite_eq_left ht,min_eq_left ht,max_eq_right (sub_nonpos.mpr ht),zero_mul,add_zero]
    rfl
  · rw [smoothPath,ite_eq_right ht,min_eq_right (le_of_not_ge ht),
      Real.rpow_one,max_eq_left (sub_nonneg.mpr (le_of_not_ge ht))]
    ring

theorem smoothPath_time_lipschitz (w : ℝ → ℝ) (δ r s : ℝ) (hw : unitBound w)
    (hd : 0 < δ) (hr : 0 ≤ r) (hs : 0 ≤ s) (x : ℝ) :
    |smoothPath w δ r x-smoothPath w δ s x|≤(1-Real.log (smoothEps δ))*|r-s| := by
  have hlog : 0≤-Real.log (smoothEps δ) :=
      neg_nonneg.mpr (Real.log_nonpos (smoothEps_pos δ hd).le (smoothEps_le_one δ hd))
  have hpow := real_power_time_lipschitz (smoothBase w δ x) (smoothEps δ) (min r 1) (min s 1)
    (smoothEps_pos δ hd) (smoothBase_lower w δ hw hd x) (smoothBase_bound w δ hw hd x).2
    (le_min hr (by norm_num)) (le_min hs (by norm_num))
  have hmin : |min r 1-min s 1|≤|r-s| := by
    rcases le_total r 1 with h1|h1 <;> rcases le_total s 1 with h2|h2
    · simp [min_eq_left h1,min_eq_left h2]
    · rw [min_eq_left h1,min_eq_right h2,abs_of_nonpos (by linarith : r-1≤0),abs_of_nonpos
          (by linarith : r-s≤0)]
      linarith
    · rw [min_eq_right h1,min_eq_left h2,abs_of_nonneg (by linarith : 0≤1-s),abs_of_nonneg
          (by linarith : 0≤r-s)]
      linarith
    · simp [min_eq_right h1,min_eq_right h2]
  have hmax : |max (r-1) 0-max (s-1) 0|≤|r-s| := by
    rcases le_total r 1 with h1|h1 <;> rcases le_total s 1 with h2|h2
    · simp [max_eq_right (sub_nonpos.mpr h1),max_eq_right (sub_nonpos.mpr h2)]
    · rw [max_eq_right (sub_nonpos.mpr h1),max_eq_left (sub_nonneg.mpr h2),
        abs_of_nonpos (by linarith : (0:ℝ)-(s-1)≤0),abs_of_nonpos (by linarith : r-s≤0)]
      linarith
    · rw [max_eq_left (sub_nonneg.mpr h1),max_eq_right (sub_nonpos.mpr h2),
        abs_of_nonneg (by linarith : 0≤r-1-0),abs_of_nonneg (by linarith : 0≤r-s)]
      linarith
    · rw [max_eq_left (sub_nonneg.mpr h1),max_eq_left (sub_nonneg.mpr h2),show r-1-(s-1)=r-s by
          ring]
  have hb : |w x-smoothBase w δ x|≤1 := by
    exact unitBound_abs_sub w (smoothBase w δ) hw (smoothBase_bound w δ hw hd) x
  rw [smoothPath_formula,smoothPath_formula]
  rw [show smoothBase w δ x ^ min r 1 + max (r-1) 0*(w x-smoothBase w δ x) -
      (smoothBase w δ x ^ min s 1 + max (s-1) 0*(w x-smoothBase w δ x)) =
      (smoothBase w δ x ^ min r 1-smoothBase w δ x ^ min s 1) +
      (max (r-1) 0-max (s-1) 0)*(w x-smoothBase w δ x) by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul]
  have hA := hpow.trans (mul_le_mul_of_nonneg_left hmin hlog)
  have hB : |max (r-1) 0-max (s-1) 0| *|w x-smoothBase w δ x|≤|r-s| := by
    exact (mul_le_mul_of_nonneg_left hb (abs_nonneg _)).trans (by simpa using hmax)
  linarith

theorem smoothEdge_time_lipschitz (θ : ℝ → ℂ) (x : ℝ) (U w : ℝ → ℝ) (δ M r s : ℝ)
    (hν : ν.real Set.univ ≤ M) (_hM : 0 ≤ M) (hθm : Measurable θ) (hθ : ∀ x, ‖θ x‖ ≤ 1)
    (hUm : Measurable U) (hwm : Measurable w) (hU : unitBound U) (hw : unitBound w)
    (hd : 0 < δ) (hr : 0 ≤ r) (hr2 : r ≤ 2) (hs : 0 ≤ s) (hs2 : s ≤ 2) :
    ‖maskedFourier ν θ (fun y=>(U y*smoothPath w δ r y:ℝ)) x -
      maskedFourier ν θ (fun y=>(U y*smoothPath w δ s y:ℝ)) x‖≤
        M*(1-Real.log (smoothEps δ))*|r-s| := by
  have hlog : 0≤-Real.log (smoothEps δ) :=
      neg_nonneg.mpr (Real.log_nonpos (smoothEps_pos δ hd).le (smoothEps_le_one δ hd))
  have hp (y : ℝ) : |U y*smoothPath w δ r y-U y*smoothPath w δ s
      y|≤(1-Real.log (smoothEps δ))*|r-s| := by
    rw [←mul_sub,abs_mul,abs_of_nonneg (hU y).1]
    exact (mul_le_mul_of_nonneg_right (hU y).2 (abs_nonneg _)).trans
      (by simpa using smoothPath_time_lipschitz w δ r s hw hd hr hs y)
  have he : 0≤(1-Real.log (smoothEps δ))*|r-s| := mul_nonneg (by linarith) (abs_nonneg _)
  have H:=fourier_mask_uniform_difference ν θ x (fun y=>U y*smoothPath w δ r y)
    (fun y=>U y*smoothPath w δ s y) M _ hν he hθm hθ
    (hUm.mul (smoothPath_measurable w δ r hwm hw hd hr))
        (hUm.mul (smoothPath_measurable w δ s hwm hw hd hs))
    (unitBound_mul _ _ hU (smoothPath_bounds w δ r hw hd hr hr2))
    (unitBound_mul _ _ hU (smoothPath_bounds w δ s hw hd hs hs2)) hp
  simpa [mul_assoc] using H

theorem phase_increment_small (p q : ℝ) (hpq : |p - q| ≤ Real.pi) :
    |p-q|≤(Real.pi/2)*‖phaseExp p-phaseExp q‖ := by
  rw [phase_chord,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  have hs : |(p-q)/2|≤Real.pi/2 := by rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]; linarith
  have H := Real.mul_abs_le_abs_sin hs
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)] at H
  rw [show 2/Real.pi*(|p-q|/2)=|p-q|/Real.pi by ring] at H
  have H' := (div_le_iff₀ Real.pi_pos).mp H
  nlinarith

-- The argument lift itself need only be continuous, not differentiable.
theorem lifted_path_length (F : ℝ → ℂ) (p : ℝ → ℝ) (A : ℝ)
    (_hA : 0 ≤ A) (hp : ContinuousOn p (Set.Icc (0 : ℝ) 2))
    (hn : ∀ t ∈ Set.Icc (0 : ℝ) 2, 1 / 2 ≤ ‖F t‖)
    (he : ∀ t ∈ Set.Icc (0 : ℝ) 2, phaseExp (p t) = F t / (‖F t‖ : ℂ))
    (hLip : ∀ t ∈ Set.Icc (0 : ℝ) 2, ∀ s ∈ Set.Icc (0 : ℝ) 2, ‖F t - F s‖ ≤ A * |t - s|) :
    |p 2-p 0|≤4*Real.pi*A := by
  obtain ⟨d,hd,huc⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hp) Real.pi Real.pi_pos
  obtain ⟨N,hN⟩ := exists_nat_gt (2/d)
  have hNp : 0<(N:ℝ) := (div_pos (by norm_num) hd).trans hN
  have hδ : 2/(N:ℝ)<d := (div_lt_iff₀ hNp).mpr (by
    have h := (div_lt_iff₀ hd).mp hN
    nlinarith)
  let g : ℕ→ℝ := fun i=>2*(i:ℝ)/(N:ℝ)
  have hg (i : ℕ) (hi : i≤N) : g i∈Set.Icc (0:ℝ) 2 := by
    constructor
    · dsimp [g]; positivity
    · dsimp [g]
      apply (div_le_iff₀ hNp).mpr
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast hi) (by norm_num)
  have hg0 : g 0=0 := by simp [g]
  have hgN : g N=2 := by dsimp [g]; field_simp
  have hdg (i : ℕ) : |g (i+1)-g i|=2/(N:ℝ) := by
    rw [show g (i+1)-g i=2/(N:ℝ) by dsimp [g]; push_cast; ring]
    exact abs_of_nonneg (by positivity)
  have hstep (i : ℕ) (hi : i<N) : |p (g (i+1))-p (g i)|≤(4*Real.pi*A)/(N:ℝ) := by
    have hgi := hg i hi.le
    have hgj := hg (i+1) (Nat.succ_le_of_lt hi)
    have hsmall := huc _ hgj _ hgi (by rw [Real.dist_eq,hdg]; exact hδ)
    rw [Real.dist_eq] at hsmall
    have H := phase_increment_small (p (g (i+1))) (p (g i)) hsmall.le
    rw [he _ hgj,he _ hgi] at H
    have hD := normalized_dist (F (g (i+1))) (F (g i)) (1/2) (by norm_num) (hn _ hgj) (hn _ hgi)
    have hL := hLip _ hgj _ hgi
    rw [hdg] at hL
    have hD' : ‖F (g (i+1))/(‖F (g (i+1))‖:ℂ)-F (g i)/(‖F (g i)‖:ℂ)‖≤4*(A*(2/(N:ℝ))) := by
      norm_num at hD
      nlinarith
    exact H.trans ((mul_le_mul_of_nonneg_left hD' (by positivity : 0≤Real.pi/2)).trans_eq (by ring))
  have ht : ∑ i∈Finset.range N,(p (g (i+1))-p (g i))=p 2-p 0 := by
    rw [Finset.sum_range_sub (fun i=>p (g i)),hgN,hg0]
  rw [←ht]
  calc
    _ ≤ ∑ i∈Finset.range N,|p (g (i+1))-p (g i)|:=Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i∈Finset.range N,(4*Real.pi*A)/(N:ℝ):=Finset.sum_le_sum
        (fun i hi=>hstep i (Finset.mem_range.mp hi))
    _ = _ := by simp; field_simp

theorem actual_smooth_edge_phase_length (θ : ℝ → ℂ) (x : ℝ) (U w : ℝ → ℝ) (δ M : ℝ) (p : ℝ → ℝ)
    (hν : ν.real Set.univ ≤ M) (hM : 0 ≤ M) (hθm : Measurable θ) (hθ : ∀ x, ‖θ x‖ ≤ 1)
    (hUm : Measurable U) (hwm : Measurable w) (hU : unitBound U) (hw : unitBound w) (hd : 0 < δ)
    (hp : ContinuousOn p (Set.Icc (0 : ℝ) 2))
    (hn : ∀ t ∈ Set.Icc (0 : ℝ) 2,
        1 / 2 ≤ ‖maskedFourier ν θ (fun y => (U y * smoothPath w δ t y : ℝ)) x‖)
    (he : ∀ t ∈ Set.Icc (0 : ℝ) 2, phaseExp (p t) =
      maskedFourier ν θ (fun y => (U y * smoothPath w δ t y : ℝ)) x /
      (‖maskedFourier ν θ (fun y => (U y * smoothPath w δ t y : ℝ)) x‖ : ℂ)) :
    |p 2-p 0|≤4*Real.pi*M*(1-Real.log (smoothEps δ)) := by
  have hlog := Real.log_nonpos (smoothEps_pos δ hd).le (smoothEps_le_one δ hd)
  have hA : 0≤M*(1-Real.log (smoothEps δ)) := mul_nonneg hM (by linarith)
  have H := lifted_path_length (fun t=>maskedFourier ν θ (fun y=>(U y*smoothPath w δ t y:ℝ)) x)
    p (M*(1-Real.log (smoothEps δ))) hA hp hn he
    (fun t ht s hs=>smoothEdge_time_lipschitz ν θ x U w δ M t s hν hM hθm hθ hUm hwm hU hw hd ht.1
        ht.2 hs.1 hs.2)
  simpa [mul_assoc] using H

end FourierSmoothEdges


end
end FourierBank
