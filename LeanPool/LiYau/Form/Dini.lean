/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.Excess
public import LeanPool.LiYau.HilbertRowOrder

/-! # Comparison against a truncated heat orbit by one-sided differentiation -/

@[expose] public section

open Set Filter Topology MeasureTheory
namespace LiYau.FormData.IsDirichlet
noncomputable section
variable {X F : Type*} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {D : FormData μ F} (h : D.IsDirichlet)
  [LocallyCompactSpace X] [SecondCountableTopology X] [BorelSpace X] [μ.Regular]
  {ε s t : ℝ} {U : Set X} {u : Lp ℝ 2 μ} {f : ℝ → F}

private theorem dini {m : ℝ → ℝ} (ht : 0 < t) (cm : ContinuousOn m (Icc 0 t))
    (q : ∀ s ∈ Ioo 0 t, ∀ r : ℝ, 0 < r →
      ∀ᶠ δ in 𝓝[>] (0:ℝ), (m (s+δ) - m s) / δ < r) :
    m t ≤ m 0 := by
  have l : Tendsto m (𝓝[>] 0) (𝓝 (m 0)) :=
    (cm.continuousWithinAt (left_mem_Icc.mpr ht.le)).mono_left
      (le_inf nhdsWithin_le_nhds (le_principal_iff.mpr (Icc_mem_nhdsGT ht)))
  apply ge_of_tendsto l
  filter_upwards [Ioo_mem_nhdsGT ht] with c hc
  refine image_le_of_liminf_slope_right_le_deriv_boundary
    (cm.mono (Icc_subset_Icc_left hc.1.le)) (B := fun _ => m c) (B' := fun _ => 0)
    le_rfl continuousOn_const (fun x _ => (hasDerivAt_const x _).hasDerivWithinAt)
    ?_ (right_mem_Icc.mpr hc.2.le)
  intro x hx r hr
  have e : Tendsto (fun z : ℝ => z-x) (𝓝[>] x) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa using (tendsto_nhdsWithin_of_tendsto_nhds
        (s := Ioi x) ((continuous_id.sub continuous_const).tendsto x) :
        Tendsto (fun z : ℝ => z-x) (𝓝[>] x) (𝓝 (x-x)))
    · filter_upwards [self_mem_nhdsWithin] with z hz using sub_pos.mpr (show x < z from hz)
  apply Eventually.frequently
  filter_upwards [e.eventually (q x ⟨hc.1.trans_le hx.1,hx.2⟩ r hr)] with z hz
  simpa [slope_def_field] using hz

omit [CompleteSpace F] [LocallyCompactSpace X] [SecondCountableTopology X] [BorelSpace X]
  [μ.Regular] in
private theorem test_replace {a z w : F} (tw : D.Test U w)
    (e : ∀ᵐ x ∂μ, x ∈ U → D.j z x = D.j a x) :
    inner ℝ (D.j a) (D.j w) = inner ℝ (D.j z) (D.j w) := by
  obtain ⟨K,_,j,b⟩ := tw
  rw [L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [e,b] with x hx hy
  by_cases k : x ∈ K
  · rw [hx (j k)]
  · simp [hy k]

theorem compare_excess (p : 0 ≤ ε) (o : IsOpen U) (ht : 0 < t)
    (test : ∀ s ∈ Ioc 0 t, ∃ w, D.j w = excess p (h.heat s u) ∧ D.Test U w)
    (cf : ContinuousOn f (Icc 0 t))
    (nn : ∀ s ∈ Ioo 0 t, ∀ᵐ x ∂μ, x ∈ U → 0 ≤ D.j (f s) x)
    (eq : ∀ s ∈ Ioo 0 t, ∃ v, HasDerivAt f v s ∧
      ∀ w, D.Test U w → D.mass w v = D.energy (f s) w) :
    inner ℝ (D.j (f t)) (excess p (h.heat t u)) ≤ inner ℝ (D.j (f 0)) (excess p u) := by
  let g := fun s => excess p (h.heat s u)
  have cg : Continuous g := (excess_continuous p).comp (h.heat_continuous u)
  have g0 : g 0 = excess p u := by simp [g,h.heat_zero]
  rw [← g0]
  refine dini (m := fun s => inner ℝ (D.j (f s)) (g s)) ht
    ((D.j.continuous.comp_continuousOn cf).inner cg.continuousOn) ?_
  intro s hs r hr
  obtain ⟨w,ew,tw⟩ := test s ⟨hs.1,hs.2.le⟩
  change D.j w = g s at ew
  obtain ⟨z,ez,_⟩ := h.pos_lift (f s)
  have e : ∀ᵐ x ∂μ, x ∈ U → D.j z x = D.j (f s) x := by
    rw [ez]
    filter_upwards [nn s hs,Lp.coeFn_posPart (D.j (f s))] with x hx hy hu
    exact hy.trans (max_eq_left (hx hu))
  have a := h.locality U o w tw (z-f s) (by
    rw [map_sub]
    filter_upwards [e,Lp.coeFn_sub (D.j z) (D.j (f s))] with x hx hy hu
    rw [hy,Pi.sub_apply,hx hu,sub_self])
  rw [map_sub] at a
  change D.energy z w - D.energy (f s) w = 0 at a
  obtain ⟨v,d,q⟩ := eq s hs
  have b : inner ℝ (D.j v) (g s) - D.energy z w = 0 := by
    rw [← ew,real_inner_comm,sub_eq_zero.mp a]
    exact sub_eq_zero.mpr (q w tw)
  have l := (D.j.hasFDerivAt.comp_hasDerivAt s d).tendsto_slope_zero.mono_left
    (show 𝓝[>] (0:ℝ) ≤ 𝓝[≠] 0 from nhdsGT_le_nhdsNE 0)
  have j : Tendsto (fun δ => g (s+δ)) (𝓝[>] (0:ℝ)) (𝓝 (g s)) := by
    simpa [Function.comp_def] using ((cg.comp (continuous_const.add continuous_id) :
      Continuous (fun δ => g (s+δ))).tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  have k := (l.inner (𝕜 := ℝ) j).sub (h.heat_form_limit z w)
  rw [b] at k
  filter_upwards [k.eventually (gt_mem_nhds hr),Ioo_mem_nhdsGT (sub_pos.mpr hs.2)]
    with δ hδ hd
  obtain ⟨y,ey,ty⟩ := test (s+δ) ⟨add_pos hs.1 hd.1,by linarith [hd.2]⟩
  change D.j y = g (s+δ) at ey
  have i : g (s+δ) ≤ h.heat δ (D.j w) := by
    rw [ew,add_comm]
    unfold g
    rw [h.heat_add hd.1.le hs.1.le]
    exact (Lp.coeFn_le _ _).mp (h.excess_heat p hd.1.le _)
  have c := inner_L2_mono (show 0 ≤ D.j z by rw [ez]; exact posPart_nonneg _) i
  rw [← ey,← test_replace ty e,h.heat_symm hd.1.le (D.j z) (D.j w) |>.symm] at c
  apply lt_of_le_of_lt _ hδ
  simp only [Function.comp_apply,real_inner_smul_left,inner_sub_left,← div_eq_inv_mul,
    ← sub_div,← ey,← ew,test_replace tw e]
  exact div_le_div_of_nonneg_right (by linarith) hd.1.le
end
end LiYau.FormData.IsDirichlet
