/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianBridgeTimeChange
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.RescaledBrownianMelon

import Mathlib.Analysis.Normed.Field.Lemmas
import Mathlib.Tactic

/-! The deterministic bridge-to-motion edge scaling in DOV §2 and `T:airy-line`. -/

@[expose] public section

namespace PathLaws.DL
open Filter
open scoped Topology

/-- The DOV §2 bridge clock at the `T:airy-line` edge time, including time zero. -/
theorem bridge_edge_clock (n : ℕ+) (y : ℝ)
    (hy : 0 ≤ rescaledMelonTime n y) :
    (bridgeMotionTime (show (0 : ℝ) < 1 by norm_num)
      ⟨rescaledMelonTime n y, hy⟩ : ℝ) =
      (1 + (y / (1 + y * (n : ℝ) ^ (-(1 / 3 : ℝ)))) *
        (n : ℝ) ^ (-(1 / 3 : ℝ))) / 2 := by
  -- Nonnegative motion time makes the denominator strictly positive.
  have hd : 0 < 1 + y * (n : ℝ) ^ (-(1 / 3 : ℝ)) := by
    dsimp [rescaledMelonTime] at hy
    linarith
  change (1 : ℝ) * rescaledMelonTime n y / (1 + rescaledMelonTime n y) = _
  dsimp [rescaledMelonTime]
  rw [show (1 : ℝ) + (1 + 2 * y * (n : ℝ) ^ (-(1 / 3 : ℝ))) =
    2 * (1 + y * (n : ℝ) ^ (-(1 / 3 : ℝ))) by ring]
  field_simp [ne_of_gt hd]
  ring

/-- The literal Brownian edge centering transforms under the DOV §2 bridge map
at every admissible `T:airy-line` time. -/
theorem bridge_edge_scaling (n : ℕ+) (y : ℝ)
    (hy : 0 ≤ rescaledMelonTime n y)
    (p : C(Set.Icc (0 : ℝ) 1, ℝ)) :
    rescaledMelonScale n *
      (bridgeToMotion (show (0 : ℝ) < 1 by norm_num) p
        ⟨rescaledMelonTime n y, hy⟩ - 2 * Real.sqrt (n : ℝ) -
          2 * y * rescaledMelonScale n) =
    (1 + y * (n : ℝ) ^ (-(1 / 3 : ℝ))) *
      (2 * rescaledMelonScale n *
        (p (bridgeMotionTime (show (0 : ℝ) < 1 by norm_num)
          ⟨rescaledMelonTime n y, hy⟩) - Real.sqrt (n : ℝ))) := by
  -- The powers in the time and height scales match the square-root centering.
  have hn : (0 : ℝ) < n := by positivity
  have hp : (n : ℝ) ^ (-(1 / 3 : ℝ)) * Real.sqrt (n : ℝ) =
      rescaledMelonScale n := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hn]
    congr 1
    norm_num
  -- Expand the bridge-to-motion multiplier and collect the centering terms.
  change rescaledMelonScale n *
    ((1 + rescaledMelonTime n y) / Real.sqrt 1 * _ - _ - _) = _
  rw [Real.sqrt_one, div_one]
  dsimp [rescaledMelonTime]
  rw [← hp]
  ring

/-- The DOV `T:airy-line` edge clock is admissible uniformly on compact
spatial sets eventually, by `rescaledMelonTime_guard_on_compact`. -/
theorem bridge_edge_guard_on_compact (K : Set ℝ) (hK : IsCompact K) :
    ∀ᶠ m : ℕ in Filter.atTop, ∀ y ∈ K,
      0 ≤ rescaledMelonTime ⟨m + 1, by omega⟩ y ∧
      0 < 1 + y * ((⟨m + 1, by omega⟩ : ℕ+) : ℝ) ^ (-(1 / 3 : ℝ)) := by
  -- The accepted uniform time guard also forces a positive clock denominator.
  filter_upwards [rescaledMelonTime_guard_on_compact K hK] with m hm y hy
  have ht := hm y hy
  refine ⟨ht, ?_⟩
  dsimp [rescaledMelonTime] at ht
  linarith

/-- The prefactor and transformed spatial coordinate converge locally uniformly
for the deterministic edge scaling in DOV `T:airy-line`. -/
theorem bridge_edge_locally_uniform :
    TendstoLocallyUniformly
      (fun m : ℕ => fun y : ℝ => 1 + y * (m + 1 : ℝ) ^ (-(1 / 3 : ℝ)))
      (fun _ => 1) atTop ∧
    TendstoLocallyUniformly
      (fun m : ℕ => fun y : ℝ => y / (1 + y * (m + 1 : ℝ) ^ (-(1 / 3 : ℝ))))
      (fun y => y) atTop := by
  -- The negative power of the row count tends to zero.
  have hn : Tendsto (fun m : ℕ => (m + 1 : ℝ)) atTop atTop :=
    Filter.tendsto_atTop_mono (fun m => by norm_num) tendsto_natCast_atTop_atTop
  have hp : Tendsto (fun m : ℕ => (m + 1 : ℝ) ^ (-(1 / 3 : ℝ))) atTop (𝓝 0) := by
    simpa only [neg_div, Function.comp_def] using
      (tendsto_rpow_neg_atTop (show (0 : ℝ) < 1 / 3 by norm_num)).comp hn
  have hid : TendstoLocallyUniformly (fun _ : ℕ => fun y : ℝ => y) (fun y => y) atTop := by
    have h : Tendsto (fun _ : ℕ => ContinuousMap.id ℝ) atTop
        (𝓝 (ContinuousMap.id ℝ)) := tendsto_const_nhds
    exact ContinuousMap.tendsto_iff_tendstoLocallyUniformly.mp h
  have hp' : TendstoLocallyUniformly
      (fun m : ℕ => fun _ : ℝ => (m + 1 : ℝ) ^ (-(1 / 3 : ℝ)))
      (fun _ => 0) atTop := hp.tendstoUniformly_const.tendstoLocallyUniformly
  -- Products and sums preserve local uniform convergence with continuous limits.
  have hmul := hid.mul₀ hp' continuous_id continuous_const
  have hone : TendstoLocallyUniformly (fun _ : ℕ => fun _ : ℝ => (1 : ℝ))
      (fun _ => 1) atTop := tendsto_const_nhds.tendstoUniformly_const.tendstoLocallyUniformly
  have hpre : TendstoLocallyUniformly
      (fun m : ℕ => fun y : ℝ => 1 + y * (m + 1 : ℝ) ^ (-(1 / 3 : ℝ)))
      (fun _ => 1) atTop := by
    have h := hone.add hmul
    change TendstoLocallyUniformly
      (fun m : ℕ => fun y : ℝ => 1 + y * (m + 1 : ℝ) ^ (-(1 / 3 : ℝ)))
      (fun y => 1 + y * 0) atTop at h
    simpa only [mul_zero, add_zero] using h
  refine ⟨hpre, ?_⟩
  -- Division is locally uniform because the limiting denominator is one.
  have h := hid.div₀ hpre continuous_id continuous_const (fun _ => one_ne_zero)
  change TendstoLocallyUniformly
    (fun m : ℕ => fun y : ℝ => y / (1 + y * (m + 1 : ℝ) ^ (-(1 / 3 : ℝ))))
    (fun y => y / 1) atTop at h
  simpa only [div_one] using h

/-- Composition by the DOV `T:airy-line` clock and multiplication by its
prefactor preserve a locally uniform limit of continuous bridge lines. -/
theorem bridge_edge_transfer (F : ℕ → ℝ → ℝ) (f : ℝ → ℝ)
    (hf : Continuous f) (hF : TendstoLocallyUniformly F f atTop) :
    TendstoLocallyUniformly
      (fun (m : ℕ) y => (1 + y * (m + 1 : ℝ) ^ (-(1 / 3 : ℝ))) *
        F m (y / (1 + y * (m + 1 : ℝ) ^ (-(1 / 3 : ℝ)))))
      f atTop := by
  -- Uniform convergence on a compact window holds on a larger interval
  -- containing all eventual clock images.
  have hcomp : TendstoLocallyUniformly
      (fun (m : ℕ) y => F m (y / (1 + y * (m + 1 : ℝ) ^ (-(1 / 3 : ℝ))))) f atTop := by
    apply tendstoLocallyUniformly_iff_forall_isCompact.mpr
    intro K hK
    obtain ⟨R, hR, hbound⟩ := hK.isBounded.exists_pos_norm_le
    let I : Set ℝ := Set.Icc (-R - 1) (R + 1)
    have hIc : IsCompact I := isCompact_Icc
    have hKsub : K ⊆ I := by
      intro y hy
      have hb : |y| ≤ R := by simpa only [Real.norm_eq_abs] using hbound y hy
      have hh := abs_le.mp hb
      exact ⟨by linarith [hh.1], by linarith [hh.2]⟩
    have hclock := (tendstoLocallyUniformly_iff_forall_isCompact.mp
      bridge_edge_locally_uniform.2) K hK
    have hunif := (tendstoLocallyUniformly_iff_forall_isCompact.mp hF) I hIc
    have hcont := hIc.uniformContinuousOn_of_continuous hf.continuousOn
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    obtain ⟨η, hη, hηf⟩ := Metric.uniformContinuousOn_iff.mp hcont (ε / 2) (by linarith)
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hclock (min η 1) (lt_min hη zero_lt_one),
      Metric.tendstoUniformlyOn_iff.mp hunif (ε / 2) (by linarith)] with m hm hfm y hy
    let z : ℝ := y / (1 + y * (m + 1 : ℝ) ^ (-(1 / 3 : ℝ)))
    have hdist : dist z y < min η 1 := by simpa only [dist_comm] using hm y hy
    have hyI : y ∈ I := hKsub hy
    have hzI : z ∈ I := by
      have hdy : |z - y| < 1 := by
        have := lt_of_lt_of_le hdist (min_le_right η 1)
        simpa only [Real.dist_eq] using this
      have hb : |y| ≤ R := by simpa only [Real.norm_eq_abs] using hbound y hy
      have hyb := abs_le.mp hb
      have hzb := abs_lt.mp hdy
      change -R - 1 ≤ z ∧ z ≤ R + 1
      exact ⟨by linarith [hyb.1, hzb.1],
        by linarith [hyb.2, hzb.2]⟩
    have hfirst : dist (F m z) (f z) < ε / 2 := by
      simpa only [dist_comm] using hfm z hzI
    have hsecond : dist (f z) (f y) < ε / 2 :=
      hηf z hzI y hyI (lt_of_lt_of_le hdist (min_le_left η 1))
    have htotal : dist (F m z) (f y) < ε :=
      lt_of_le_of_lt (dist_triangle (F m z) (f z) (f y)) (by linarith)
    simpa only [dist_comm] using htotal
  -- Multiply the composed line by the convergent prefactor.
  have h := bridge_edge_locally_uniform.1.mul₀ hcomp continuous_const hf
  change TendstoLocallyUniformly
    (fun (m : ℕ) y => (1 + y * (m + 1 : ℝ) ^ (-(1 / 3 : ℝ))) *
      F m (y / (1 + y * (m + 1 : ℝ) ^ (-(1 / 3 : ℝ)))))
    (fun y => 1 * f y) atTop at h
  simpa only [one_mul] using h

/-- The centered DOV `T:airy-line` identity with the bridge evaluated at the
explicit §2 clock, including the endpoint at zero motion time. -/
theorem bridge_edge_scaling_explicit (n : ℕ+) (y : ℝ)
    (hy : 0 ≤ rescaledMelonTime n y)
    (p : C(Set.Icc (0 : ℝ) 1, ℝ)) :
    rescaledMelonScale n *
      (bridgeToMotion (show (0 : ℝ) < 1 by norm_num) p
        ⟨rescaledMelonTime n y, hy⟩ - 2 * Real.sqrt (n : ℝ) -
          2 * y * rescaledMelonScale n) =
    (1 + y * (n : ℝ) ^ (-(1 / 3 : ℝ))) *
      (2 * rescaledMelonScale n *
        (p ⟨(1 + (y / (1 + y * (n : ℝ) ^ (-(1 / 3 : ℝ)))) *
          (n : ℝ) ^ (-(1 / 3 : ℝ))) / 2, by
            rw [← bridge_edge_clock n y hy]
            exact (bridgeMotionTime (show (0 : ℝ) < 1 by norm_num)
              ⟨rescaledMelonTime n y, hy⟩).property⟩ - Real.sqrt (n : ℝ))) := by
  -- Equality of the real clock values identifies the interval subtypes.
  have htime : bridgeMotionTime (show (0 : ℝ) < 1 by norm_num)
      ⟨rescaledMelonTime n y, hy⟩ =
      (⟨(1 + (y / (1 + y * (n : ℝ) ^ (-(1 / 3 : ℝ)))) *
        (n : ℝ) ^ (-(1 / 3 : ℝ))) / 2, by
          rw [← bridge_edge_clock n y hy]
          exact (bridgeMotionTime (show (0 : ℝ) < 1 by norm_num)
            ⟨rescaledMelonTime n y, hy⟩).property⟩ : Set.Icc (0 : ℝ) 1) := by
    apply Subtype.ext
    exact bridge_edge_clock n y hy
  -- Substitute the clock into the established centering identity.
  simpa only [htime] using bridge_edge_scaling n y hy p

/-- On every compact window, the DOV `T:airy-line` transfer has an eventually
admissible clock and converges uniformly, by `bridge_edge_transfer` and
`bridge_edge_guard_on_compact`. -/
theorem bridge_edge_transfer_on_compact (F : ℕ → ℝ → ℝ) (f : ℝ → ℝ)
    (hf : Continuous f) (hF : TendstoLocallyUniformly F f atTop)
    (K : Set ℝ) (hK : IsCompact K) :
    (∀ᶠ m : ℕ in atTop, ∀ y ∈ K,
      0 ≤ rescaledMelonTime ⟨m + 1, by omega⟩ y ∧
      0 < 1 + y * ((⟨m + 1, by omega⟩ : ℕ+) : ℝ) ^ (-(1 / 3 : ℝ))) ∧
    TendstoUniformlyOn
      (fun (m : ℕ) y => (1 + y * (m + 1 : ℝ) ^ (-(1 / 3 : ℝ))) *
        F m (y / (1 + y * (m + 1 : ℝ) ^ (-(1 / 3 : ℝ))))) f atTop K := by
  -- The time guard and convergence use the same eventual compact window.
  exact ⟨bridge_edge_guard_on_compact K hK,
    (tendstoLocallyUniformly_iff_forall_isCompact.mp
      (bridge_edge_transfer F f hf hF)) K hK⟩

end PathLaws.DL
