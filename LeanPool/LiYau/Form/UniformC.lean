/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.UniformLY

/-! # The uniform equivalence of conditions (i) and (iii)–(vi) on the original form -/

@[expose] public section

open Set Filter Topology MeasureTheory Real Metric
namespace LiYau.FormData.IsDirichlet
noncomputable section
variable {X F : Type*} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {D : FormData μ F} (h : D.IsDirichlet)
variable [LocallyCompactSpace X] [SecondCountableTopology X] [BorelSpace X]
  [μ.Regular] [SigmaFinite μ] (d : h.EnergyDominant)
variable {M N R C A δ c : ℝ} {p : ℝ → X → X → ℝ}
variable (m : h.Intrinsic d) [CompleteSpace X] [μ.IsOpenPosMeasure]
variable {S : Set ℝ}

omit [CompleteSpace X] [μ.IsOpenPosMeasure] in
theorem HasGGB.mono (u : h.HasGGB d p R c) (l : 0 < c) (j : c ≤ C) :
    h.HasGGB d p R C := by
  intro t ht i y
  have hC := l.trans_le j
  obtain ⟨dom, bound⟩ := u t ht i y
  refine ⟨dom, ?_⟩
  filter_upwards [bound] with x hx
  refine hx.trans (mul_le_mul (div_le_div_of_nonneg_right j (by positivity)) ?_
    (exp_pos _).le (by positivity))
  rw [exp_le_exp,neg_le_neg_iff]
  exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
    (mul_le_mul_of_nonneg_right j ht.le)

omit [CompleteSpace X] [μ.IsOpenPosMeasure] in
theorem HasQBE.mono (u : h.HasQBE d p R c) (j : c ≤ C) : h.HasQBE d p R C := by
  intro t ht i f l
  filter_upwards [u t ht i f l] with x hx
  exact hx.trans (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal j) zero_le)

namespace Kernel
variable (K : h.Kernel p)
include K m

theorem LY_iff_ggb : h.UniformLY d p S ↔ UniformGradient μ S (h.HasGGB d p) := by
  constructor
  · rintro ⟨A,δ,hA,hδ,L⟩
    obtain ⟨c,hc,w⟩ := K.LY_uniform_wbe h d m hA hδ
    obtain ⟨B,hB,g⟩ := K.LY_to_ggb h d m hA (by linarith : 0 < δ)
    exact ⟨max c B,hc.trans (le_max_left _ _),fun R i hr =>
      ⟨(w R hr (L R i hr)).1.mono (le_max_left _ _),
        (g R hr (L R i hr)).mono h d hB (le_max_right _ _)⟩⟩
  rintro ⟨C,hC,g⟩
  obtain ⟨B,_,w⟩ := K.ggb_to_wbe h d m hC (by linarith : 0 < C)
  exact (K.LY_iff_wbe h d m).mpr ⟨max C B,hC.trans (le_max_left _ _),fun R i hr =>
    ⟨(g R i hr).1.mono (le_max_left _ _),
      (w R hr (g R i hr).1 (g R i hr).2).mono h d (le_max_right _ _)⟩⟩

theorem LY_uniform_qbe (L : h.UniformLY d p S) : UniformGradient μ S (h.HasQBE d p) := by
  obtain ⟨A,δ,hA,hδ,u⟩ := L
  obtain ⟨c,hc,w⟩ := K.LY_uniform_wbe h d m hA hδ
  let B := CBmain A δ (thetaA A) * exp (CBmain A δ (thetaA A) * A)
  exact ⟨max c B,hc.trans (le_max_left _ _),fun R i hr =>
    ⟨(w R hr (u R i hr)).1.mono (le_max_left _ _),
      (K.LY_to_qbe h d m hA (by linarith) hr (u R i hr)).mono h d (le_max_right _ _)⟩⟩

theorem uniform_quadratic (u : UniformGradient μ S (h.HasQBE d p)) :
    UniformGradient μ S (h.HasQBE2 d p) := by
  obtain ⟨C,hC,g⟩ := u
  exact ⟨C,hC,fun R i hr =>
    ⟨(g R i hr).1,K.qbe_to_quadratic h d m (by linarith) (g R i hr).2⟩⟩

theorem LY_iff_quadratic : h.UniformLY d p S ↔ UniformGradient μ S (h.HasQBE2 d p) := by
  refine ⟨fun L => K.uniform_quadratic h d m (K.LY_uniform_qbe h d m L),?_⟩
  rintro ⟨C,hC,g⟩
  exact (K.LY_iff_wbe h d m).mpr ⟨max C (C/√2),hC.trans (le_max_left _ _),fun R i hr =>
    ⟨(g R i hr).1.mono (le_max_left _ _),
      (K.quadratic_to_wbe h d m (by linarith) (g R i hr).2).mono h d (le_max_right _ _)⟩⟩

theorem LY_iff_qbe : h.UniformLY d p S ↔ UniformGradient μ S (h.HasQBE d p) :=
  ⟨K.LY_uniform_qbe h d m,fun g => (K.LY_iff_quadratic h d m).mpr (K.uniform_quadratic h d m g)⟩

end Kernel
end
end LiYau.FormData.IsDirichlet
