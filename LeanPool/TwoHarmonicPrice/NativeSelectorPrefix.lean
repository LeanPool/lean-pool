/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.TwoHarmonicPrice.NativeSelectorDoubleRefresh

/-! # Native Selector Prefix -/

@[expose] public section

noncomputable section

open MeasureTheory Measure ProbabilityTheory Set Filter Metric
open scoped NNReal ENNReal BoundedContinuousFunction Topology ContDiff

namespace C201.AppendixB.Selector.Common
open SpeedChange.OneSided _root_.C201.AppendixB.Selector.Cells
variable {ι : Type} [Fintype ι]
namespace Restart
open _root_.C201.AppendixB.Path
variable [Nonempty ι] (R : Recipe ι)

/-- The operational time accumulated by the weighted rate of the given cell. -/
def clock (t : ℝ≥0) (z : SelectorState) (i : ι) :=
  selectorClock R.γ R.B.a R.B.ha (R.D.w R.p) i t z

theorem clock_cont : Continuous (Function.uncurry (clock R)) :=
  continuous_pi fun i => selectorClock_continuous _ _ _ _ i

theorem clock_stop (s t : ℝ≥0) (h : s ≤ t) (q : SelectorCircle) (b : Noise) :
    clock R s (q, retain t b) = clock R s (q, b) := by
  funext i
  unfold clock selectorClock weightedOccupationClock
  congr 1
  apply NNReal.eq
  unfold occupationClock
  apply intervalIntegral.integral_congr
  intro u hu
  rw [uIcc_of_le s.coe_nonneg] at hu
  have l : u.toNNReal ≤ t := (Real.toNNReal_le_iff_le_coe).mpr (hu.2.trans h)
  change
    R.B.a i (q + ((Real.sqrt (2 * R.γ) * b.1 (min u.toNNReal t) : ℝ) : SelectorCircle)) = _
  rw [min_eq_left l]
  rfl

theorem clock_mono (s t : ℝ≥0) (h : s ≤ t) (z : SelectorState) : clock R s z ≤ clock R t z := by
  intro i
  unfold clock selectorClock weightedOccupationClock
  apply mul_le_mul_of_nonneg_left _ (bot_le : (0 : ℝ≥0) ≤ _)
  apply NNReal.coe_le_coe.mp
  let a := selectorRate (R.B.a i)
  let f (x : ℝ) := a (selectorFlow R.γ x.toNNReal z)
  have c : Continuous f :=
    a.continuous.comp
      ((selectorFlow R.γ).continuous continuous_real_toNNReal continuous_const)
  change (∫ x in 0..(s : ℝ), f x) ≤ ∫ x in 0..(t : ℝ), f x
  rw [←
    intervalIntegral.integral_add_adjacent_intervals (c.intervalIntegrable 0 (s : ℝ))
      (c.intervalIntegrable (s : ℝ) (t : ℝ))]
  exact
    le_add_of_nonneg_right
      (intervalIntegral.integral_nonneg_of_forall h (fun _ => R.B.ha i _))

/-- Retains the initial positions and freezes each noise path at its operational cutoff. -/
def past (t : ℝ≥0) (x : World ι) : World ι :=
  (x.1, (x.2.1.1, retain t x.2.1.2), keepB (clock R t x.2.1) x.2.2)
/-- The selector and cell noise increments after their respective operational cutoffs. -/
def tail (t : ℝ≥0) (x : World ι) : Tail ι :=
  (halfLineIncrementShift t x.2.1.2, shiftB (clock R t x.2.1) x.2.2)

theorem past_cont : Continuous (Function.uncurry (past R)) := by
  have hs : Continuous (fun z : ℝ≥0 × World ι => (z.1, z.2.2.1)) := by fun_prop
  have hb : Continuous (fun z : ℝ≥0 × World ι => (z.1, z.2.2.1.2)) := by fun_prop
  exact
    (continuous_fst.comp continuous_snd).prodMk
      (((continuous_fst.comp
                (continuous_fst.comp (continuous_snd.comp continuous_snd))).prodMk
            (retain_cont.comp hb)).prodMk
        (keepB_cont.comp
          (((clock_cont R).comp hs).prodMk
            (continuous_snd.comp (continuous_snd.comp continuous_snd)))))

theorem tail_cont : Continuous (Function.uncurry (tail R)) := by
  have hs : Continuous (fun z : ℝ≥0 × World ι => (z.1, z.2.2.1)) := by fun_prop
  have hb : Continuous (fun z : ℝ≥0 × World ι => (z.1, z.2.2.1.2)) := by fun_prop
  exact
    (continuous_halfLineIncrementShift.comp hb).prodMk
      (shiftB_cont.comp
        (((clock_cont R).comp hs).prodMk
          (continuous_snd.comp (continuous_snd.comp continuous_snd))))

omit [Fintype ι] [Nonempty ι] in
theorem retain_retain {s t : ℝ≥0} (h : s ≤ t) (b : Noise) :
    retain s (retain t b) = retain s b := by
  apply Subtype.ext
  apply ContinuousMap.ext
  intro r
  change b.1 (min (min r s) t) = b.1 (min r s)
  rw [min_eq_left ((min_le_right _ _).trans h)]

theorem past_past {s t : ℝ≥0} (h : s ≤ t) (x : World ι) :
    past R s (past R t x) = past R s x := by
  simp only [past, clock_stop R s t h, retain_retain h]
  congr 2
  funext i
  exact retain_retain (clock_mono R s t h _ i.1) _

end Restart
end C201.AppendixB.Selector.Common
