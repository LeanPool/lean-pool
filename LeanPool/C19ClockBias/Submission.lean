/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/
module

public import LeanPool.C19ClockBias.Inference
public import LeanPool.C19ClockBias.Persistence
public import LeanPool.C19ClockBias.Pulse
public import LeanPool.C19ClockBias.Reconstruction
public import LeanPool.C19ClockBias.TransientResult
public import LeanPool.C19ClockBias.ClockTolerance
meta import LeanPoolLinters.Challenge

/-! # Material clocks and transient C19 inference -/

challenge_pair

open LeanEinstein LeanEinstein.Stage2 Filter Dent Dent.Inference
open scoped Topology

public theorem problem_scalar_read :
    ∀ (x y : Dent.Slice) (i : Dent.Site), y.p i ≠ 0 →
      clockFrom (pulses (x.p i) (y.p i) ((advance x y).p i)) =
        V37CycleClockLoad.clock (state y) i :=
  Dent.Inference.scalar_read

public theorem problem_material_window :
    ∀ᶠ s in 𝓝[>] (0 : ℝ), MaterialReadout s :=
  Dent.Inference.material_window

public theorem problem_scalar_witness :
    ∃ s : ℝ, 0 < s ∧ MaterialReadout s ∧
      0 < excess 5 s ∧ 2 * excess 5 s < source (path 5 s) O ∧
      source (path 5 s) O = source (path (-5) s) O ∧
      source (path (-5) s) O < excess (-5) s :=
  Dent.Inference.scalar_witness

public theorem problem_zero_tail :
    ∀ (q s : ℝ) (n : ℕ),
      Tendsto (fun i => latticeRadius i *
        (V37CycleClockLoad.clock (state (path q 0 n)) i -
          V37CycleClockLoad.clock (state (path q s n)) i)) cofinite (𝓝 0) :=
  Dent.Inference.zero_tail

public theorem problem_clocks :
    ∀ (x y : Dynamic.Duo) (i : Dent.Site),
      Dynamic.observed x y (Dynamic.tick x y) i =
        Dynamic.drive x.c y.c (Dynamic.tick x y).c i :=
  Dent.Dynamic.clocks

public theorem problem_audit :
    ∀ {w : ℕ → Dynamic.Duo}, Dynamic.calibrated w → ∀ (n : ℕ) (i : Dent.Site),
      Dynamic.account (Dynamic.logOf w) (fun j => Dynamic.beat (w j) (w (j + 1))) n i =
        nativeEnergy (Dynamic.fields (w n)) (Dynamic.fields (w (n + 1))) i :=
  Dent.Dynamic.audit

public theorem problem_local_balance :
    ∀ (x y : Dynamic.Duo) (i : Dent.Site),
      Dynamic.observed x y (Dynamic.tick x y) i -
        nativeEnergy (Dynamic.fields y) (Dynamic.fields (Dynamic.tick x y)) i =
      Dynamic.endpoint x y i - Dynamic.endpoint y (Dynamic.tick x y) i +
        Dynamic.edge y i - Dynamic.stored y (Dynamic.tick x y) i :=
  Dent.Dynamic.local_balance

public theorem problem_criterion :
    ∀ (k : ℕ) (a b : Dynamic.Duo) (N r : ℕ), k + N + 1 ≤ r →
      let w := Dynamic.whole k a b
      0 < (∑ n ∈ Finset.range N, Dynamic.sumAt r (Dynamic.excess w n)) ↔
        Dynamic.sumAt r (Dynamic.reserve w N) +
          (∑ n ∈ Finset.range N, Dynamic.sumAt r (Dynamic.chargeOff w n)) <
          Dynamic.sumAt r (Dynamic.reserve w 0) :=
  Dent.Dynamic.criterion

public theorem problem_opposite :
    ∀ (r : ℕ), 1 ≤ r →
      (∀ t, Stage1.FreelyEvolves h
        (fun n => Dynamic.fields (Dynamic.history (Dynamic.older t) Dynamic.crest n))) ∧
      (∀ i, Dynamic.observed (Dynamic.older 0) Dynamic.crest (Dynamic.after 0) i =
        Dynamic.observed (Dynamic.older (-1)) Dynamic.crest (Dynamic.after (-1)) i) ∧
      0 < Dynamic.sumAt r (Dynamic.gap 0) ∧ Dynamic.sumAt r (Dynamic.gap (-1)) < 0 :=
  Dent.Dynamic.opposite

public theorem problem_no_floor :
    ∀ (k : ℕ) (a b : Dynamic.Duo) (t : ℕ) (c : ℝ), 0 < c →
      ∃ n ≥ t, Dynamic.residual k a b n < c :=
  Dent.Dynamic.no_floor

open Dent.Transient

public theorem problem_compact_bias :
    ∀ᶠ t in 𝓝[>] (0 : ℝ),
      0 < t ∧ Stage1.FreelyEvolves h (fun n => Dent.Dynamic.fields (source t n)) ∧
      (∀ i, (track t 0).c i = 19 ∧ (track t 1).c i = 19) ∧
      (∀ i, i ∉ newsupportBox → (track t 0).p i = 0 ∧ (track t 1).p i = 0) ∧
      measuredEstimate t 35 < 0 ∧ measuredEstimate t 36 < 0 ∧
      measuredEnergy t 37 = (∑ i ∈ ball,
        Stage2.nativeEnergy (native (track t 37)) (native (track t 38)) i) ∧
      0 < measuredEnergy t 37 ∧
      49034 * measuredEnergy t 37 < measuredEstimate t 37 ∧
      measuredEstimate t 37 < 49035 * measuredEnergy t 37 :=
  Dent.Transient.compact_bias

open Dent.Inference.Timing

public theorem problem_timing_opposite :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ s in 𝓝[>] (0 : ℝ), MaterialReadout s ∧
      ∀ u v w z : ℝ, |u| ≤ c * s → |v| ≤ c * s → |w| ≤ c * s → |z| ≤ c * s →
        excess 5 s < timed (samples 5 s) u v ∧
        timed (samples (-5) s) w z < excess (-5) s :=
  _root_.Dent.Inference.Timing.opposite
