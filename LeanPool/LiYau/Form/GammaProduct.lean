/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.ProductCauchy

/-! # The sharp product rule throughout the bounded form domain -/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped CompactlySupported
namespace LiYau.FormData.IsDirichlet
noncomputable section
variable {X F : Type*} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup F] [NormedSpace ℝ F] {D : FormData μ F}
  [CompleteSpace F] [LocallyCompactSpace X] [SecondCountableTopology X]
  [BorelSpace X] [μ.Regular] (h : D.IsDirichlet)
variable [SigmaFinite μ] (d : h.EnergyDominant)


variable {u v w : F} {M N : ℝ}

omit [SigmaFinite μ] in
theorem bounded_core_ae_seq (b : ∀ᵐ x ∂μ, |D.j u x| ≤ M) :
    ∃ f : ℕ → D.coreSpace, (∀ i x, |(f i).val x| ≤ |M|+1) ∧
      Tendsto (fun i => h.coreLift (f i)) atTop (𝓝 u) ∧
      ∀ᵐ x ∂μ, Tendsto (fun i => (f i).val x) atTop (𝓝 (D.j u x)) := by
  obtain ⟨f,c,p⟩ := h.bounded_core_seq (show 0 < |M|+1 by positivity)
    (b.mono fun _ hx => hx.trans (by linarith [le_abs_self M]))
  obtain ⟨s,hs,r⟩ := (tendstoInMeasure_of_tendsto_Lp
    ((D.j.continuous.tendsto _).comp p)).exists_seq_tendsto_ae
  refine ⟨f ∘ s,fun i => c (s i),p.comp hs.tendsto_atTop,?_⟩
  filter_upwards [r,ae_all_iff.mpr (fun n => h.coreLift_ae (f n))] with x hx he
  exact hx.congr' (Eventually.of_forall fun i => he (s i))

include d in
theorem product_approx (b : ∀ᵐ x ∂μ, |D.j u x| ≤ M) (c : ∀ᵐ x ∂μ, |D.j v x| ≤ N)
    (e : ∀ᵐ x ∂μ, D.j w x = D.j u x * D.j v x) :
    ∃ f g : ℕ → D.coreSpace,
      Tendsto (fun i => h.coreLift (f i)) atTop (𝓝 u) ∧
      Tendsto (fun i => h.coreLift (g i)) atTop (𝓝 v) ∧
      Tendsto (fun i => h.coreLift (h.coreProd (f i) (g i))) atTop (𝓝 w) ∧
      (∀ᵐ x ∂μ, Tendsto (fun i => (f i).val x) atTop (𝓝 (D.j u x))) ∧
      ∀ᵐ x ∂μ, Tendsto (fun i => (g i).val x) atTop (𝓝 (D.j v x)) := by
  obtain ⟨f,bf,p,t⟩ := h.bounded_core_ae_seq b
  obtain ⟨g,bg,q,r⟩ := h.bounded_core_ae_seq c
  obtain ⟨a,l⟩ := cauchySeq_tendsto_of_complete (h.product_cauchy d bf bg t r p q)
  refine ⟨f,g,p,q,?_,t,r⟩
  obtain ⟨s,hs,j⟩ := (tendstoInMeasure_of_tendsto_Lp
    ((D.j.continuous.tendsto _).comp l)).exists_seq_tendsto_ae
  suffices z : a = w by rwa [← z]
  apply h.injective
  apply Lp.ext
  filter_upwards [e,t,r,j,ae_all_iff.mpr (fun i => h.coreLift_ae (h.coreProd (f i) (g i)))]
    with x he ht hr hj hk
  rw [he]
  exact tendsto_nhds_unique_of_eventuallyEq hj ((ht.mul hr).comp hs.tendsto_atTop)
    (Eventually.of_forall fun n => hk (s n))

theorem formGamma_product (b : ∀ᵐ x ∂μ, |D.j u x| ≤ M) (c : ∀ᵐ x ∂μ, |D.j v x| ≤ N)
    (e : ∀ᵐ x ∂μ, D.j w x = D.j u x * D.j v x) :
    ∀ᵐ x ∂μ, Real.sqrt (h.formGamma d w x) ≤
      |D.j u x| * Real.sqrt (h.formGamma d v x) + |D.j v x| * Real.sqrt (h.formGamma d u x) := by
  obtain ⟨f,g,p,q,l,t,r⟩ := h.product_approx d b c e
  obtain ⟨i,hi,A⟩ := h.formGamma_subseq d p
  obtain ⟨j,hj,B⟩ := h.formGamma_subseq d (q.comp hi.tendsto_atTop)
  have s := hi.tendsto_atTop.comp hj.tendsto_atTop
  obtain ⟨k,hk,C⟩ := h.formGamma_subseq d (l.comp s)
  filter_upwards [t,r,A,B,C,ae_all_iff.mpr (fun n => h.core_product_slope d (f n) (g n))]
    with x ht hr ha hb hc he
  have m := s.comp hk.tendsto_atTop
  refine le_of_tendsto_of_tendsto hc.sqrt
    (((ht.abs.comp m).mul (hb.sqrt.comp hk.tendsto_atTop)).add
      ((hr.abs.comp m).mul (ha.sqrt.comp (hj.tendsto_atTop.comp hk.tendsto_atTop)))) ?_
  filter_upwards with n
  simpa only [formGamma,Real.sqrt_sq_eq_abs,Function.comp_apply] using he (i (j (k n)))

end
end LiYau.FormData.IsDirichlet
