/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.Product

/-! # The bounded Lipschitz multiplier on the complete form domain -/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped NNReal ContDiff

namespace LiYau.FormData

variable {X F : Type*} [MetricSpace X] [MeasurableSpace X]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {G : EnergyStructure X}
  {D : FormData G.μ F} {φ : X → ℝ} {M : ℝ} {k : ℝ≥0}

private lemma product_limit {a b : F} {u w : ℕ → F}
    (hu : Tendsto u atTop (𝓝 a)) (hw : Tendsto w atTop (𝓝 b))
    (h : ∀ n, ∀ᵐ x ∂G.μ, D.j (w n) x = φ x * D.j (u n) x) :
    ∀ᵐ x ∂G.μ, D.j b x = φ x * D.j a x := by
  obtain ⟨p,hp,h1⟩ := (tendstoInMeasure_of_tendsto_Lp
    (D.j.continuous.continuousAt.tendsto.comp hu)).exists_seq_tendsto_ae
  obtain ⟨q,hq,h2⟩ := (tendstoInMeasure_of_tendsto_Lp
    (D.j.continuous.continuousAt.tendsto.comp (hw.comp hp.tendsto_atTop))).exists_seq_tendsto_ae
  filter_upwards [h1,h2,ae_all_iff.mpr h] with x hx hy he
  exact tendsto_nhds_unique_of_eventuallyEq hy
    ((hx.comp hq.tendsto_atTop).const_mul (φ x))
    (Eventually.of_forall fun i => he (p (q i)))

variable [CompleteSpace F]

lemma Compatible.product (hc : Compatible G D) (hd : D.IsDirichlet)
    (hl : LipschitzWith k φ) (hm : ∀ x, |φ x| ≤ M) (a : F) :
    ∃ b : F, (∀ᵐ x ∂G.μ, D.j b x = φ x * D.j a x) ∧
      D.energy b b ≤ 2*M^2*D.energy a a + 2*(k:ℝ)^2*‖D.j a‖^2 := by
  obtain ⟨u,hu,ha⟩ := mem_closure_iff_seq_limit.mp (hd.core a)
  choose f hf hs hj using hu
  choose w hw using fun n => hc.core_product hl hm (hf n) (hs n) (hj n)
  have he (n) : ∀ᵐ x ∂G.μ, D.j (w n) x = φ x * D.j (u n) x := by
    filter_upwards [hw n,hj n] with x h h'
    rw [h,h']
  let C := Real.sqrt (2*M^2+2*(k:ℝ)^2)
  have hdist (n m : ℕ) : dist (w n) (w m) ≤ C * dist (u n) (u m) := by
    have hu' : ⇑(D.j (u n - u m)) =ᵐ[G.μ] (f n - f m) := by
      rw [map_sub]
      exact (Lp.coeFn_sub _ _).trans ((hj n).sub (hj m))
    have hw' : ⇑(D.j (w n - w m)) =ᵐ[G.μ] (fun x => φ x * (f n - f m) x) := by
      rw [map_sub]
      filter_upwards [Lp.coeFn_sub (D.j (w n)) (D.j (w m)),hw n,hw m] with x h h' h''
      simp only [h,Pi.sub_apply,h',h'',mul_sub]
    obtain ⟨B,hB⟩ := ((hs n).sub (hs m)).exists_bound_of_continuous ((hf n).sub (hf m))
    rw [dist_eq_norm,dist_eq_norm]
    exact graph_product_bound hd hm (by
      filter_upwards [hu',hw'] with x h h'
      rw [h,h']) (hc.core_energy hl hm ⟨B,fun x => by simpa using hB x⟩ hu' hw')
  obtain ⟨r,_,hr,hr0⟩ := cauchySeq_iff_le_tendsto_0.mp ha.cauchySeq
  have hwc : CauchySeq w := cauchySeq_of_le_tendsto_0 (fun n => C*r n)
    (fun n m N hn hm' => (hdist n m).trans
      (mul_le_mul_of_nonneg_left (hr n m N hn hm') (Real.sqrt_nonneg _)))
    (by simpa using hr0.const_mul C)
  obtain ⟨b,hb⟩ := cauchySeq_tendsto_of_complete hwc
  refine ⟨b,product_limit ha hb he,?_⟩
  have hE : Continuous (fun z => D.energy z z) := by fun_prop
  have hR : Continuous (fun z => 2*M^2*D.energy z z + 2*(k:ℝ)^2*‖D.j z‖^2) := by fun_prop
  refine le_of_tendsto_of_tendsto (hE.continuousAt.tendsto.comp hb)
    (hR.continuousAt.tendsto.comp ha) (Eventually.of_forall fun n => ?_)
  obtain ⟨B,hB⟩ := (hs n).exists_bound_of_continuous (hf n)
  exact hc.core_energy hl hm ⟨B,fun x => by simpa using hB x⟩ (hj n) (hw n)

/-- Lemma Lipschitz-calculus (b), including the numerical energy bound. -/
theorem Compatible.multiplier (hc : Compatible G D) (hd : D.IsDirichlet)
    (hl : LipschitzWith k φ) (hm : ∀ x, |φ x| ≤ M) :
    ∃ L : F →L[ℝ] F, (∀ a, ∀ᵐ x ∂G.μ, D.j (L a) x = φ x * D.j a x) ∧
      ∀ a, D.energy (L a) (L a) ≤ 2*M^2*D.energy a a + 2*(k:ℝ)^2*‖D.j a‖^2 := by
  choose T ht he using hc.product hd hl hm
  let L : F →ₗ[ℝ] F := {
    toFun := T
    map_add' := by
      intro a b
      apply hd.injective
      rw [map_add]
      apply Lp.ext
      have hh := ht (a+b)
      rw [map_add] at hh
      filter_upwards [hh,ht a,ht b,Lp.coeFn_add (D.j a) (D.j b),
        Lp.coeFn_add (D.j (T a)) (D.j (T b))] with x h h1 h2 h3 h4
      simp only [h,h3,h4,Pi.add_apply,h1,h2,mul_add]
    map_smul' := by
      intro c a
      apply hd.injective
      rw [RingHom.id_apply,map_smul]
      apply Lp.ext
      have hh := ht (c • a)
      rw [map_smul] at hh
      filter_upwards [hh,ht a,Lp.coeFn_smul c (D.j a),Lp.coeFn_smul c (D.j (T a))] with x h h1 h2 h3
      simp only [h,h2,h3,Pi.smul_apply,smul_eq_mul,h1]
      ring }
  exact ⟨L.mkContinuous (Real.sqrt (2*M^2+2*(k:ℝ)^2))
    (fun a => graph_product_bound hd hm (ht a) (he a)),ht,he⟩

theorem SmoothLift.lipschitz_cutoff [BorelSpace X]
    (hc : Compatible G D) (hd : D.IsDirichlet) {I : Set ℝ} {O : Set X} {v : ℝ → X → ℝ}
    (hv : D.SmoothLift I O v) (ho : IsOpen O) (hl : LipschitzWith k φ)
    (hs : HasCompactSupport φ) (hsO : tsupport φ ⊆ O) :
    ∃ g : ℝ → F, ContDiff ℝ ∞ g ∧ ∀ t ∈ I, ∀ᵐ x ∂G.μ, D.j (g t) x = φ x * v t x := by
  obtain ⟨B,hB⟩ := hs.exists_bound_of_continuous hl.continuous
  obtain ⟨L,hL,_⟩ := hc.multiplier hd hl (M := B) (fun x => by simpa using hB x)
  exact hv.cutoff ho (subset_closure.trans hsO) L hL

end LiYau.FormData
