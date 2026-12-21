/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.TwoHarmonicPrice.NativePhysicalReverseClock

/-! # Native Physical Reverse Disp -/

@[expose] public section

noncomputable section

open MeasureTheory Measure ProbabilityTheory Set Filter Metric
open scoped NNReal ENNReal BoundedContinuousFunction Topology ContDiff ComplexConjugate

namespace C201.AppendixB.Selector.Common.Restart
open _root_.C201.AppendixB.Selector.Cells
open _root_.C201.AppendixB.Path
open scoped unitInterval

namespace Actual

variable {ι : Type} [Fintype ι] [Nonempty ι] (R : Recipe ι)

theorem dis_flip {s t : ℝ≥0} (h : s ≤ t) (x : World ι) :
    displacement (opposite R) s (rev R t x) = displacement R (t - s) x - displacement R t x := by
  apply Prod.ext
  · let z := x.2.1
    let b := x.2.2
    let block := fun (r : ℝ≥0) (i : ι) =>
      ((clock R r z i : ℝ) • R.J i + ∑ j, (b (i, j)).1 (clock R r z i) • R.σ i j)
    change
      (∑ i,
          ((clock R s (flipS R t z) i : ℝ) • -R.J i +
            ∑ j, (flipB R t z b (i, j)).1 (clock R s (flipS R t z) i) • R.σ i j)) =
        ∑ i, block (t - s) i - ∑ i, block t i
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    simp only [block, flipB_read R h, clock_flip R h, sub_smul, Finset.sum_sub_distrib,
      smul_neg]
    abel
  · change
      Real.sqrt (2 * R.γ) * (flipW t x.2.1.2).1 s =
        Real.sqrt (2 * R.γ) * x.2.1.2.1 (t - s) - Real.sqrt (2 * R.γ) * x.2.1.2.1 t
    rw [fw _ h, mul_sub]

theorem origin_rev (t : ℝ≥0) (x : World ι) : origin (rev R t x) = origin (op R t x) :=
  rfl

theorem pos_flip {s t : ℝ≥0} (h : s ≤ t) (x : World ι) :
    origin (op (opposite R) s (rev R t x)) = origin (op R (t - s) x) := by
  rw [op_pos, origin_rev, op_pos, op_pos, dis_flip R h, Smooth.proj_sub]
  abel

theorem rate_flip {s t : ℝ≥0} (h : s ≤ t) (x : World ι) :
    speed (opposite R) (op (opposite R) s (rev R t x)) = speed R (op R (t - s) x) := by
  rw [speed_eq, speed_eq, pos_flip R h]
  rfl

open SpeedChange.OneSided
/-- Integrates the local clock speed to convert operational time to physical time. -/
abbrev D (x : World ι) :=
  liftedIso (op R) (speed R) (mul_pos R.B.hp R.B.hl)
    (fun z => R.B.density_lower ((R.γ, R.p), z)) (0, x)
theorem Dapp (x : World ι) (t : ℝ) : D R x t = ∫ r in 0..t, speed R (op R r.toNNReal x) := by
  change (∫ r in 0..t, speed R (op R (r + 0).toNNReal x)) = _
  simp only [add_zero]
theorem Dzero (x : World ι) : D R x 0 = 0 :=
  liftedIso_zero _ _ _ _ _
theorem Dpos (x : World ι) (t : ℝ≥0) : 0 ≤ D R x t :=
  (Dzero R x).ge.trans ((D R x).monotone t.coe_nonneg)
theorem Dflip {s t : ℝ≥0} (h : s ≤ t) (x : World ι) :
    D (opposite R) (rev R t x) s = D R x t - D R x (t - s : ℝ≥0) := by
  rw [Dapp, Dapp, Dapp]
  exact
    backint h (f := fun u => speed R (op R u x)) (g := fun u =>
      speed (opposite R) (op (opposite R) u (rev R t x)))
      ((speed R).continuous.comp ((op R).continuous continuous_id continuous_const))
      (fun _ l => rate_flip R l x)
theorem Dend (t : ℝ≥0) (x : World ι) : D (opposite R) (rev R t x) t = D R x t := by
  rw [Dflip R le_rfl, tsub_self, NNReal.coe_zero, Dzero, sub_zero]

end Actual
end C201.AppendixB.Selector.Common.Restart
