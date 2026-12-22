/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import Mathlib.Analysis.Calculus.Deriv.Slope
public import LeanPool.LiYau.Form.Weak

/-! # Differentiation of local representatives in L² -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric
open scoped ContDiff NNReal
namespace LiYau.FormData
noncomputable section
variable {X F : Type*} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup F] [NormedSpace ℝ F] {D : FormData μ F}

/-- The form-domain element represents the function almost everywhere on the patch. -/
def Matches (D : FormData μ F) (V : Set X) (a : F) (f : X → ℝ) : Prop :=
  ⇑(D.j a) =ᵐ[μ.restrict V] f

variable {V : Set X} {a b : F} {f g : X → ℝ}

omit [MetricSpace X] in
lemma Matches.add (ha : D.Matches V a f) (hb : D.Matches V b g) :
    D.Matches V (a+b) (fun x => f x + g x) := by
  unfold Matches
  rw [map_add]
  exact EventuallyEq.trans (ae_restrict_of_ae (Lp.coeFn_add _ _)) (EventuallyEq.add ha hb)

omit [MetricSpace X] in
lemma Matches.sub (ha : D.Matches V a f) (hb : D.Matches V b g) :
    D.Matches V (a-b) (fun x => f x - g x) := by
  unfold Matches
  rw [map_sub]
  exact EventuallyEq.trans (ae_restrict_of_ae (Lp.coeFn_sub _ _)) (EventuallyEq.sub ha hb)

omit [MetricSpace X] in
lemma Matches.smul (ha : D.Matches V a f) (c : ℝ) :
    D.Matches V (c • a) (fun x => c * f x) := by
  unfold Matches at *
  rw [map_smul]
  filter_upwards [ae_restrict_of_ae (Lp.coeFn_smul c (D.j a)),ha] with x h e
  rw [h,Pi.smul_apply,smul_eq_mul,e]

omit [MetricSpace X] in
lemma Matches.sum {A : ℕ → F} {v : ℕ → X → ℝ} (n : ℕ)
    (h : ∀ i ∈ Finset.range n, D.Matches V (A i) (v i)) :
    D.Matches V (∑ i ∈ Finset.range n, A i) (fun x => ∑ i ∈ Finset.range n, v i x) := by
  induction n with
  | zero =>
    simp only [Finset.range_zero,Finset.sum_empty,Matches,map_zero]
    exact ae_restrict_of_ae (Lp.coeFn_zero _ _ _)
  | succ n ih =>
    simp only [Finset.sum_range_succ]
    exact (ih (fun i hi => h i (Finset.range_mono (Nat.le_succ n) hi))).add
      (h n (Finset.mem_range.mpr (Nat.lt_succ_self _)))

/-- Identify the L² derivative by a subsequence of difference quotients. -/
lemma Matches.derivative [BorelSpace X] {I : Set ℝ} {a : ℝ → F} {v : ℝ → X → ℝ} {t : ℝ}
    (hi : IsOpen I) (hv : IsOpen V) (ht : t ∈ I)
    (hc : ContDiffOn ℝ ∞ a I) (h : ∀ r ∈ I, D.Matches V (a r) (v r))
    (hd : ∀ x ∈ V, HasDerivAt (fun r => v r x) (g x) t) :
    D.Matches V (deriv a t) g := by
  obtain ⟨r,hl⟩ := exists_seq_tendsto (𝓝[≠] t)
  have ha := ((hc.differentiableOn (by simp)).differentiableAt (hi.mem_nhds ht)).hasDerivAt
  have hj := D.j.continuous.continuousAt.tendsto.comp
    ((hasDerivAt_iff_tendsto_slope.mp ha).comp hl)
  obtain ⟨p,hp,he⟩ := (tendstoInMeasure_of_tendsto_Lp hj).exists_seq_tendsto_ae
  have hh : ∀ᵐ x ∂μ.restrict V, ∀ n : ℕ, r n ∈ I →
      D.j (slope a t (r n)) x = slope (fun s => v s x) t (r n) := by
    refine ae_all_iff.mpr fun n => ae_all_iff.mpr fun hn => ?_
    have hm := ((h _ hn).sub (h _ ht)).smul (r n - t)⁻¹
    simp only [slope_def_module,smul_eq_mul]
    exact hm
  unfold Matches
  filter_upwards [ae_restrict_mem hv.measurableSet,hh,ae_restrict_of_ae he] with x hx e l
  have H := hl.comp hp.tendsto_atTop
  exact tendsto_nhds_unique_of_eventuallyEq l ((hasDerivAt_iff_tendsto_slope.mp (hd x hx)).comp H)
    ((H.eventually (mem_nhdsWithin_of_mem_nhds (hi.mem_nhds ht))).mono fun n hn => e _ hn)

end
end LiYau.FormData
