/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.TwoHarmonicPrice.NativeCrossSumLimit

/-! A mixed compensated product survives an L² limit of its first coordinate. -/
@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Finset Set
open scoped NNReal ENNReal MeasureTheory Topology InnerProductSpace

namespace C201.AppendixB.Path
namespace Bridge

variable {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
  {F : Filtration ℝ≥0 mΩ}

omit [IsFiniteMeasure P] in
theorem mul_test {f : ℕ → Ω → ℝ} {g y : Ω → ℝ} (hf : ∀ n, MemLp (f n) 2 P) (hg : MemLp g 2 P)
    (hy : MemLp y 2 P) (ht : Tendsto (fun n => (hf n).toLp (f n)) atTop (𝓝 (hg.toLp g)))
    {s : Set Ω} (hs : MeasurableSet s) :
    Tendsto (fun n => ∫ ω in s, f n ω * y ω ∂P) atTop (𝓝 (∫ ω in s, g ω * y ω ∂P)) := by
  let Y := (hy.indicator hs.nullMeasurableSet).toLp (s.indicator y)
  have eq (x : Ω → ℝ) (hx : MemLp x 2 P) : ⟪Y, hx.toLp x⟫_ℝ = ∫ ω in s, x ω * y ω ∂P := by
    rw [L2.inner_def, ← integral_indicator hs]
    apply integral_congr_ae
    filter_upwards [(hy.indicator hs.nullMeasurableSet).coeFn_toLp, hx.coeFn_toLp] with ω h₁
      h₂
    unfold Y
    rw [Real.inner_apply, h₁, h₂]
    by_cases h : ω ∈ s <;> simp [h, mul_comm]
  simpa only [eq] using (tendsto_const_nhds (x := Y)).inner (𝕜 := ℝ) ht

theorem cross_closed {J B : ℕ → Proc Ω} {I Y A : Proc Ω} (mg : ∀ n, Martingale (J n) F P)
    (mi : Martingale I F P) (my : Martingale Y F P) (hy : ∀ t, MemLp (Y t) 2 P)
    (hj : ∀ n t, MemLp (J n t) 2 P) (hi : ∀ t, MemLp (I t) 2 P)
    (ht : ∀ t, Tendsto (fun n => (hj n t).toLp (J n t)) atTop (𝓝 ((hi t).toLp (I t))))
    (hc : ∀ n, Cross F P (J n) Y (B n))
    (lim : ∀ t ω, Tendsto (fun n => B n t ω) atTop (𝓝 (A t ω)))
    (bd : ∀ t, ∃ C : ℝ, ∀ n ω, ‖B n t ω‖ ≤ C) : Cross F P I Y A := by
  have bm (n : ℕ) (t : ℝ≥0) : StronglyMeasurable[F t] (B n t) := by
    have q :=
      (((mg n).stronglyMeasurable t).mul (my.stronglyMeasurable t)).sub
        (Martingale.stronglyMeasurable (hc n) t)
    convert q using 1
    ext ω
    simp only [Pi.sub_apply, Pi.mul_apply, sub_sub_cancel]
  have am (t : ℝ≥0) : StronglyMeasurable[F t] (A t) := by
    let : MeasurableSpace Ω := F t
    exact
      (measurable_of_tendsto_metrizable (fun n => (bm n t).measurable)
          (tendsto_pi_nhds.mpr (lim t))).stronglyMeasurable
  have ai (t : ℝ≥0) : Integrable (A t) P := by
    obtain ⟨C, h⟩ := bd t
    exact
      (integrable_const C).mono' ((am t).mono (F.le t)).aestronglyMeasurable
        (ae_of_all _ fun ω =>
          le_of_tendsto (lim t ω).norm (Eventually.of_forall fun n => h n ω))
  let Q := fun t ω => I t ω * Y t ω - A t ω
  have qi (t : ℝ≥0) : Integrable (Q t) P := ((hi t).integrable_mul (hy t)).sub (ai t)
  have qm (t : ℝ≥0) : StronglyMeasurable[F t] (Q t) :=
    ((mi.stronglyMeasurable t).mul (my.stronglyMeasurable t)).sub (am t)
  have e (t : ℝ≥0) {s : Set Ω} (hs : MeasurableSet s) :
    Tendsto (fun n => ∫ ω in s, J n t ω * Y t ω - B n t ω ∂P) atTop
      (𝓝 (∫ ω in s, Q t ω ∂P)) := by
    obtain ⟨C, h⟩ := bd t
    have mb (n : ℕ) := ((bm n t).mono (F.le t)).aestronglyMeasurable (μ := P.restrict s)
    have bi (n : ℕ) : Integrable (B n t) (P.restrict s) :=
      (integrable_const C).mono' (mb n) (ae_of_all _ (h n))
    have bl :=
      tendsto_integral_of_dominated_convergence (fun _ => C) mb (integrable_const _)
        (fun n => ae_of_all _ (h n)) (ae_of_all _ (lim t))
    have g := (mul_test (fun n => hj n t) (hi t) (hy t) (ht t) hs).sub bl
    unfold Q
    have hi' : Integrable (fun ω => I t ω * Y t ω) (P.restrict s) :=
      ((hi t).integrable_mul (hy t)).integrableOn
    rw [integral_sub hi' (ai t).integrableOn]
    refine g.congr fun n => ?_
    exact (integral_sub ((hj n t).integrable_mul (hy t)).integrableOn (bi n)).symm
  refine ⟨qm, fun s t st => ?_⟩
  apply Filter.EventuallyEq.symm
  refine
    ae_eq_condExp_of_forall_setIntegral_eq (F.le s) (qi t) (fun _ _ _ => (qi s).integrableOn)
      ?_ (qm s).aestronglyMeasurable
  intro U hU _
  have hu := F.le s U hU
  exact
    tendsto_nhds_unique (e s hu)
      ((e t hu).congr (fun n => (Martingale.setIntegral_eq (hc n) st hU).symm))

end Bridge
end C201.AppendixB.Path
