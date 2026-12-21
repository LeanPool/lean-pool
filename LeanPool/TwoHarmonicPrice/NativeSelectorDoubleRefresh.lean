/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.TwoHarmonicPrice.NativeSelectorFreshBlocks

/-! # Native Selector Double Refresh -/

@[expose] public section

noncomputable section

open MeasureTheory Measure ProbabilityTheory Set Filter Metric
open scoped NNReal ENNReal BoundedContinuousFunction Topology ContDiff

namespace C201.AppendixB.Selector.Common
open SpeedChange.OneSided _root_.C201.AppendixB.Selector.Cells
variable {ι : Type} [Fintype ι]
namespace Restart
open _root_.C201.AppendixB.Path

theorem refresh_two (t : ℝ≥0) (g : Noise → Bank ι → Bank ι)
    (mg : Measurable (Function.uncurry g)) (f : Noise × Bank ι → Tail ι → ℝ≥0∞)
    (hf : Measurable (Function.uncurry f)) :
    (∫⁻ b,
        ∫⁻ x,
          ∫⁻ y,
            f (retain t b, g (retain t b) x)
              (halfLineIncrementShift t b, y) ∂blockNoiseLaw ∂blockNoiseLaw ∂W) =
      ∫⁻ b, ∫⁻ x, ∫⁻ z, f (retain t b, g (retain t b) x) z ∂fresh ι ∂blockNoiseLaw ∂W := by
  let N : Measure (Bank ι) := blockNoiseLaw
  let G (b u : Noise) := ∫⁻ x, ∫⁻ y, f (b, g b x) (u, y) ∂N ∂N
  have hG : Measurable (Function.uncurry G) := by
    have e :
      Measurable
        (fun z : ((Noise × Noise) × Bank ι) × Bank ι =>
          f (z.1.1.1, g z.1.1.1 z.1.2) (z.1.1.2, z.2)) :=
      hf.comp
        ((((measurable_fst.comp measurable_fst).comp measurable_fst).prodMk
              (mg.comp
                (((measurable_fst.comp measurable_fst).comp measurable_fst).prodMk
                  (measurable_snd.comp measurable_fst)))).prodMk
          (((measurable_snd.comp measurable_fst).comp measurable_fst).prodMk measurable_snd))
    exact (e.lintegral_prod_right' (ν := N)).lintegral_prod_right' (ν := N)
  refine (split_integral (split_W t) G hG).trans ?_
  apply lintegral_congr
  intro b
  have mb : Measurable (g (retain t b)) := mg.comp (measurable_const.prodMk measurable_id)
  have e :
    Measurable
      (fun z : (Noise × Bank ι) × Bank ι =>
        f (retain t b, g (retain t b) z.1.2) (z.1.1, z.2)) :=
    hf.comp
      ((measurable_const.prodMk (mb.comp (measurable_snd.comp measurable_fst))).prodMk
        ((measurable_fst.comp measurable_fst).prodMk measurable_snd))
  refine
    (lintegral_lintegral_swap (μ := W) (ν := N) (f := fun u x =>
          ∫⁻ y, f (retain t b, g (retain t b) x) (u, y) ∂N)
          (e.lintegral_prod_right' (ν := N)).aemeasurable).trans
      ?_
  apply lintegral_congr
  intro x
  exact (lintegral_prod _ (hf.comp (measurable_const.prodMk measurable_id)).aemeasurable).symm

theorem refresh (t : ℝ≥0) (c : Noise → ι → ℝ≥0) (mc : Measurable c)
    (hc : ∀ b, c (retain t b) = c b) (f : Noise × Bank ι → Tail ι → ℝ≥0∞)
    (hf : Measurable (Function.uncurry f)) :
    (∫⁻ b,
        ∫⁻ x,
          f (retain t b, keepB (c b) x)
            (halfLineIncrementShift t b, shiftB (c b) x) ∂blockNoiseLaw ∂W) =
      ∫⁻ b, ∫⁻ x, ∫⁻ z, f (retain t b, keepB (c b) x) z ∂fresh ι ∂blockNoiseLaw ∂W := by
  have e :=
    refresh_two t (fun b => keepB (c b))
      (keepB_cont.measurable.comp ((mc.comp measurable_fst).prodMk measurable_snd)) f hf
  simp only [hc] at e
  refine Eq.trans ?_ e
  apply lintegral_congr
  intro b
  exact
    split_integral (split_B (c b))
      (fun x y => f (retain t b, x) (halfLineIncrementShift t b, y))
      (hf.comp
        ((measurable_const.prodMk measurable_fst).prodMk
          (measurable_const.prodMk measurable_snd)))
end Restart
end C201.AppendixB.Selector.Common
