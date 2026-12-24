/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.ClassPatch
public import LeanPool.LiYau.Form.DaviesKernel

/-! # A local mean bound by backward comparison with a positive heat level -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric
namespace LiYau.FormData
noncomputable section
variable {X F : Type*} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {D : FormData μ F} {a b t ε : ℝ} {U : Set X} {u : Lp ℝ 2 μ} {f : ℝ → F}
  {I : Set ℝ} {v vt : ℝ → X → ℝ}
open IsDirichlet
variable [LocallyCompactSpace X] [SecondCountableTopology X] [BorelSpace X] [μ.Regular]
  (h : D.IsDirichlet) {p : ℝ → X → X → ℝ} (K : h.Kernel p)
  {E B H : Set X} {L : ℝ}
include K

theorem SmoothPatch.mean_bound [μ.IsOpenPosMeasure] (q : D.SmoothPatch (Icc a b) U f) (o : IsOpen U)
    (ab : a < b) (k : IsCompact H) (i : H ⊆ U)
    (e : MeasurableSet E) (j : E ⊆ H) (m : μ E < ⊤)
    (z : MeasurableSet B) (w : B ⊆ U) (l : μ B < ⊤)
    (r : 0 ≤ ε) (u : ∀ s ∈ Ioc 0 (b - a), ∀ x ∈ E, ∀ y ∉ H, p s x y ≤ ε)
    (d : ∀ x ∈ E, ∀ y ∈ B, 2 * ε ≤ p (b - a) x y)
    (hi : ∀ᵐ x ∂μ, x ∈ E → D.j (f b) x ≤ L) :
    (μ E).toReal * ε * (∫ y in B, D.j (f a) y ∂μ) ≤ (μ E).toReal * L := by
  let g := indicatorConstLp 2 e m.ne (1:ℝ)
  let A := (μ E).toReal * ε
  have ha : 0 ≤ A := by unfold A; positivity
  have test (s : ℝ) (hs : s ∈ Ioc 0 (b-a)) :
      ∃ w, D.j w = excess ha (h.heat s g) ∧ D.Test U w := by
    refine h.heat_excess_test ha g hs.1 k i ?_
    filter_upwards [K.heat_indicator h e m hs.1] with y hy hy'
    rw [hy]
    have v := setIntegral_mono_on (μ:=μ) (f:=fun x => p s x y) (g:=fun _ => ε)
      ((K.integrable hs.1 y).congr (Eventually.of_forall fun x => K.symm _ hs.1 y x)).integrableOn
      (integrableOn_const m.ne) e (fun x hx => u s hs x hx y hy')
    simpa [setIntegral_const,smul_eq_mul,Measure.real,A] using v
  have cmp := q.compare h o ab (Subset.refl _) ha test
  rw [L2.inner_def,L2.inner_def] at cmp
  refine le_trans ?_ (cmp.trans ?_)
  · let Q := fun x => A * D.j (f a) x
    have fq : IntegrableOn Q B μ := by
      have : IsFiniteMeasure (μ.restrict B) := isFiniteMeasure_restrict.mpr l.ne
      exact (((Lp.memLp (D.j (f a))).restrict B).integrable (by norm_num)).const_mul _
    change A * _ ≤ _
    rw [← integral_const_mul,← integral_indicator z]
    apply integral_mono_ae ((integrable_indicator_iff z).mpr fq) (L2.integrable_inner _ _)
    have ht := sub_pos.mpr ab
    filter_upwards [(q.2 a (left_mem_Icc.mpr ab.le)).1,excess_ae ha (h.heat (b-a) g),
      K.heat_indicator h e m ht] with y hy he hp
    change h.heat (b-a) g y = ∫ x in E, p (b-a) x y ∂μ at hp
    simp only [RCLike.inner_apply,conj_trivial,he,Function.comp_apply,above,hp]
    by_cases hB : y ∈ B
    · rw [indicator_of_mem hB]
      refine mul_le_mul_of_nonneg_right ((le_max_of_le_left ?_)) (hy (w hB))
      have v := setIntegral_mono_on (μ:=μ) (f:=fun _ => 2*ε) (g:=fun x => p (b-a) x y)
        (integrableOn_const m.ne)
        ((K.integrable ht y).congr (Eventually.of_forall fun x => K.symm _ ht y x)).integrableOn
        e (fun x hx => d x hx y hB)
      rw [setIntegral_const,smul_eq_mul,Measure.real] at v
      unfold A
      linarith
    rw [indicator_of_notMem hB]
    by_cases hU : y ∈ U
    · exact mul_nonneg (le_max_right _ _) (hy hU)
    have v := setIntegral_mono_on (μ:=μ) (f:=fun x => p (b-a) x y) (g:=fun _ => ε)
      ((K.integrable ht y).congr (Eventually.of_forall fun x => K.symm _ ht y x)).integrableOn
      (integrableOn_const m.ne) e (fun x hx => u _ ⟨ht,le_rfl⟩ x hx y (fun h => hU (i h)))
    rw [setIntegral_const,smul_eq_mul,Measure.real] at v
    rw [max_eq_right (sub_nonpos.mpr v),zero_mul]
  · have eg : ⇑g =ᵐ[μ] E.indicator (fun _ => (1:ℝ)) := indicatorConstLp_coeFn
    rw [← show (∫ _ in E, L ∂μ) = (μ E).toReal*L by rw [setIntegral_const,smul_eq_mul,Measure.real],
      ← integral_indicator e]
    apply integral_mono_ae (L2.integrable_inner _ _) ((integrable_indicator_iff e).mpr
      (integrableOn_const m.ne))
    filter_upwards [(q.2 b (right_mem_Icc.mpr ab.le)).1,hi,excess_ae ha g,eg] with x hx hy he hg
    simp only [RCLike.inner_apply,conj_trivial,he,Function.comp_apply,hg]
    by_cases hx' : x ∈ E
    · simp only [indicator_of_mem hx',above]
      exact (mul_le_of_le_one_left (hx (i (j hx'))) (max_le
        (sub_le_self _ ha) zero_le_one)).trans (hy hx')
    simp [indicator_of_notMem hx',above_zero ha]

end
end LiYau.FormData
