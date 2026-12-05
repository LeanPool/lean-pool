/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C187.C187MehlerRoughUniformBounds

/-! The differentiated, weighted Mehler kernel is absolutely summable
against the mollification error, uniformly on compact displacements. -/

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace C187.PassB

theorem katoMollification_absolute_response_limit
    {w : KatoPlane → ℝ} (hw : Measurable w)
    (hKato : Tendsto (planarKato w) (𝓝[>] (0 : ℝ)) (𝓝 0))
    (k : ℕ) (hk : 2 ≤ k) {ωx ωy δ : ℝ}
    (hx : 0 < ωx) (hy : 0 < ωy) (hδ : 0 < δ)
    {K : Set KatoPlane} (hK : IsCompact K) :
    Tendsto (fun n => ⨆ a : K, ∫⁻ t in Ioi (0 : ℝ),
      absoluteMehlerResponseIntegrand ωx ωy δ k (fun x => katoMollification w n x - w x) t a)
      atTop (𝓝 0) := by
  let d (n : ℕ) (x : KatoPlane) := katoMollification w n x - w x
  have hm (n : ℕ) : Measurable (katoMollification w n) :=
    measurable_probabilityTranslateAverage (katoBumpMeasure n) hw
  have hd (n : ℕ) : Measurable (d n) := (hm n).sub hw
  have hdk (n : ℕ) (T : ℝ) : planarKato (d n) T ≤ planarKato w T + planarKato w T :=
    (planarKato_sub_le (hm n) hw T).trans (add_le_add (katoMollification_kato_bound hw n T) le_rfl)
  obtain ⟨C, hC, hShort⟩ := absoluteMehlerResponse_short_tail_le_kato k hk hx hy hδ.le hK
  obtain ⟨S, hS, A, hA, hLong⟩ := absoluteMehlerResponse_long_tail_of_heat_bound k hx hy
      hδ zero_lt_one
  obtain ⟨B, hB, hHeat⟩ := uniform_pairHeatAverage_at_positive_times hw hKato hS
  have hHeatS := hHeat S le_rfl
  have hHeatM (n : ℕ) (a : KatoPlane) : pairHeatAverage (katoMollification w n) S a ≤ B := by
    calc
      _ ≤ ∫⁻ x, pairHeatAverage w S (a-x) ∂katoBumpMeasure n :=
        pairHeatAverage_probabilityTranslate_le (katoBumpMeasure n) hw _ _
      _ ≤ ∫⁻ _, B ∂katoBumpMeasure n := lintegral_mono fun _ => hHeatS _
      _ = B := by simp
  have hHeatD (n : ℕ) (a : KatoPlane) : pairHeatAverage (d n) S a ≤ B+B :=
    (pairHeatAverage_sub_le (hm n) hw S a).trans (add_le_add (hHeatM n a) (hHeatS a))
  have hDilation : Tendsto (fun t : ℝ => 4*t) (𝓝[>] (0 : ℝ)) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · have hc : Continuous (fun t : ℝ => 4*t) := by fun_prop
      simpa only [mul_zero] using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with t ht
      exact mul_pos (by norm_num : (0 : ℝ) < 4) ht
  have hk4 := hKato.comp hDilation
  have hSmall : Tendsto (fun t => C * (planarKato w (4*t) + planarKato w (4*t)))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h := hk4.add hk4
    simp only [add_zero, Function.comp_def] at h
    simpa only [mul_zero] using ENNReal.Tendsto.const_mul (a := C) h (Or.inr hC.ne)
  have hBig : Tendsto (fun t : ℝ => (A*(B+B)) * ENNReal.ofReal (Real.exp (-δ*t)/δ)) atTop
      (𝓝 0) := by
    have hExp := Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hδ))
    have hR : Tendsto (fun t : ℝ => Real.exp (-δ*t)/δ) atTop (𝓝 0) := by
      simpa only [Function.comp_def, id, div_eq_mul_inv, zero_mul] using hExp.mul_const δ⁻¹
    have hE := (ENNReal.continuous_ofReal.tendsto (0 : ℝ)).comp hR
    simp only [ENNReal.ofReal_zero, Function.comp_def] at hE
    have hAB := (ENNReal.mul_lt_top hA (ENNReal.add_lt_top.mpr ⟨hB,hB⟩)).ne
    simpa only [mul_zero] using ENNReal.Tendsto.const_mul hE (Or.inr hAB)
  apply ENNReal.tendsto_nhds_zero.mpr
  intro ε hε
  let b := (ε/2)/2
  have hb : 0 < b := ENNReal.half_pos (ENNReal.half_pos hε.ne').ne'
  obtain ⟨l, hl, hlS⟩ := ((show ∀ᶠ l : ℝ in 𝓝[>] (0 : ℝ), l ∈ Ioo (0 : ℝ) 1 from
      Ioo_mem_nhdsGT zero_lt_one).and
    (ENNReal.tendsto_nhds_zero.mp hSmall b hb)).exists
  obtain ⟨u, hu, huL⟩ := ((eventually_ge_atTop (1 : ℝ)).and
    (ENNReal.tendsto_nhds_zero.mp hBig b hb)).exists
  have hlu : l ≤ u := hl.2.le.trans hu
  have hMid := katoMollification_absolute_response_middle_time hw hKato k
    (ε := l) (T := u) hx hy hδ.le hl.1 hK
  filter_upwards [ENNReal.tendsto_nhds_zero.mp hMid b hb] with n hn
  apply iSup_le
  intro a
  let F := fun t => absoluteMehlerResponseIntegrand ωx ωy δ k (d n) t a
  have hs : (∫⁻ t in Ioc 0 l, F t) ≤ b :=
    (hShort (d n) (hd n) l hl.2.le a a.property).trans ((mul_le_mul_right (hdk n (4*l))
        C).trans hlS)
  have hM : (∫⁻ t in Ioc l u, F t) ≤ b :=
    (le_iSup (fun a : K => ∫⁻ t in Ioc l u, absoluteMehlerResponseIntegrand ωx ωy δ k (d n) t
        a) a).trans hn
  have hL : (∫⁻ t in Ioi u, F t) ≤ b :=
    (hLong (d n) (hd n) (B+B) (hHeatD n) u hu a).trans huL
  calc
    _ = ∫⁻ t in (Ioc 0 l ∪ Ioc l u) ∪ Ioi u, F t := by
      rw [Ioc_union_Ioc_eq_Ioc hl.1.le hlu, Ioc_union_Ioi_eq_Ioi (hl.1.le.trans hlu)]
    _ ≤ (∫⁻ t in Ioc 0 l ∪ Ioc l u, F t) + ∫⁻ t in Ioi u, F t := lintegral_union_le _ _ _
    _ ≤ (∫⁻ t in Ioc 0 l, F t) + (∫⁻ t in Ioc l u, F t) + ∫⁻ t in Ioi u, F t :=
      add_le_add_left (lintegral_union_le _ _ _) _
    _ ≤ b+b+b := add_le_add (add_le_add hs hM) hL
    _ ≤ ε := by
      have hbb : b+b = ε/2 := ENNReal.add_halves _
      have hεb : b ≤ ε/2 := by rw [← hbb]; exact le_self_add
      exact (add_le_add hbb.le hεb).trans (ENNReal.add_halves ε).le

end C187.PassB
