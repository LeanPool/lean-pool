/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.AirySheetFiniteRankSeparation
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.RescaledBrownianMelon
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # Airy sheet source window -/

@[expose] public section

open Filter
open scoped Topology

namespace PathLaws.DL

/-- The physical clock in DOV T:airy-line is strictly increasing. -/
theorem rescaledMelonTime_strictMono (N : ℕ+) :
    StrictMono (rescaledMelonTime N) := by
  intro a b hab
  unfold rescaledMelonTime
  have hp : 0 < (N : ℝ) ^ (-(1 / 3 : ℝ)) := by positivity
  simpa only [add_comm] using add_lt_add_left
    (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hab (by norm_num : (0 : ℝ) < 2)) hp) 1

/-- DOV L:sheet-lem, before E:mono-mono: at each sufficiently large selected rank,
the physical observation lies in all three source intervals along the coupled
subsequence. The three terminating clocks may differ, with a common lower bound. -/
theorem eventually_airy_sheet_observation_source_windows
    (N : ℕ → ℕ+) (hN : Tendsto (fun m => (N m : ℝ)) atTop atTop)
    {x y : ℝ} (hx : 0 < x) (start finish : Fin 3 → ℝ)
    (hfinish : ∀ i, y ≤ finish i) :
    ∀ᶠ k : ℕ in atTop, ∀ᶠ m : ℕ in atTop, ∀ i : Fin 3,
      rescaledMelonTime (N m) (-Real.sqrt ((k : ℝ) / (2 * x))) ∈
        Set.Icc (2 * start i * (N m : ℝ) ^ (-(1 / 3 : ℝ)))
          (rescaledMelonTime (N m) (finish i)) := by
  -- First fix a source rank whose selected time lies before all three endpoints.
  filter_upwards [(airy_sheet_source_time_tendsto hx).eventually_lt_atBot y] with k hk
  let s := -Real.sqrt ((k : ℝ) / (2 * x))
  have hs : s < y := hk
  -- At this fixed rank the physical starts tend to zero and the cut tends to one.
  have hpow : Tendsto (fun m => (N m : ℝ) ^ (-(1 / 3 : ℝ))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (show (0 : ℝ) < 1 / 3 by norm_num)).comp hN
  have hstart (i : Fin 3) :
      Tendsto (fun m => 2 * start i * (N m : ℝ) ^ (-(1 / 3 : ℝ))) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_const_nhds (x := 2 * start i)).mul hpow
  have hobs : Tendsto (fun m => rescaledMelonTime (N m) s) atTop (𝓝 1) := by
    simpa only [rescaledMelonTime, mul_zero, add_zero] using
      (tendsto_const_nhds (x := (1 : ℝ))).add ((tendsto_const_nhds (x := 2 * s)).mul hpow)
  have hleft : ∀ᶠ m in atTop, ∀ i : Fin 3,
      2 * start i * (N m : ℝ) ^ (-(1 / 3 : ℝ)) < rescaledMelonTime (N m) s :=
    Filter.eventually_all.mpr (fun i => (hstart i).eventually_lt hobs (by norm_num))
  filter_upwards [hleft] with m hm i
  exact ⟨(hm i).le, (rescaledMelonTime_strictMono (N m)).monotone (hs.le.trans (hfinish i))⟩

/-- The explicit inverse of the affine clock in DOV T:airy-line restores the
source time in E:pi-tt and preserves the jump order. -/
theorem airy_sheet_observation_inverse (N : ℕ+) :
    let a : ℝ := 2 * (N : ℝ) ^ (-(1 / 3 : ℝ))
    StrictMono (fun u : ℝ => (u - 1) / a) ∧
      ∀ s : ℝ, (rescaledMelonTime N s - 1) / a = s := by
  intro a
  have ha : 0 < a := by dsimp [a]; positivity
  constructor
  · intro u v huv
    exact div_lt_div_of_pos_right (sub_lt_sub_right huv 1) ha
  · intro s
    apply (div_eq_iff (ne_of_gt ha)).2
    dsimp [a, rescaledMelonTime]
    ring

end PathLaws.DL

end
