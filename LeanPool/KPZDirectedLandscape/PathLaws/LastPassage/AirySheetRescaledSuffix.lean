/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.RescaledBrownianMelon
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianContinuumFixedSlabScaling
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.AiryBackwardReadoutLimit

import Mathlib.Tactic

/-! # Airy sheet rescaled suffix -/

@[expose] public section

open scoped Topology NNReal

namespace PathLaws.DL

/-- DOV L:sheet-lem and E:Sn to E:SS: the last passage value of the actual
rescaled finite suffix is its physical last passage value times the height
scale, with the common centering drift recorded explicitly. The identity
uses the existing continuous extensions of both profiles. On a window with
nonnegative physical start they agree with the source profiles throughout. -/
theorem lastPassage_rescaled_suffix {k : ℕ} (N : ℕ+)
    (w : Fin (k + 1) → NonnegativePath) (I : TimeInterval) :
    lastPassage (fun i => rescaledBrownianMelonRow N (w i)) I =
      rescaledMelonScale N * lastPassage
        (fun i => (w i).comp ⟨Real.toNNReal, continuous_real_toNNReal⟩)
        (affineTimeInterval 1 (2 * (N : ℝ) ^ (-(1 / 3 : ℝ)))
          (by positivity) I) -
        2 * (rescaledMelonScale N) ^ 2 * (I.val.2 - I.val.1) := by
  let p := rescaledMelonScale N
  let a := 2 * (N : ℝ) ^ (-(1 / 3 : ℝ))
  let phys : RowProfiles k := fun i =>
    (w i).comp ⟨Real.toNNReal, continuous_real_toNNReal⟩
  let clock : C(ℝ, ℝ) := ⟨fun s => 1 + a * s, by fun_prop⟩
  let base : RowProfiles k := fun i => p • (phys i).comp clock
  have hp : 0 < p := by dsimp [p, rescaledMelonScale]; positivity
  have ha : 0 < a := by dsimp [a]; positivity
  have htime (s : ℝ) : rescaledMelonTime N s = 1 + a * s := by
    simp only [rescaledMelonTime, a]
    ring
  -- Apply the spatial clock and positive scale before subtracting the common drift.
  have hscaled := brownian_fixed_slab_lastPassage_affine phys base
    1 a I.val.1 I.val.2 (1 / p) ha (by positivity) I.property
    (fun _ => 0) (by
      intro i s
      change p * phys i (1 + a * s) = phys i (1 + a * s) / (1 / p) - 0
      rw [div_div_eq_mul_div, sub_zero, div_one]
      ring)
  have hscale : lastPassage base I = p * lastPassage phys
      (affineTimeInterval 1 a ha I) := by
    have hrecip : p * (1 / p) = 1 := by field_simp
    have hscaled' : lastPassage phys (affineTimeInterval 1 a ha I) =
        (1 / p) * lastPassage base I := by
      exact hscaled
    have hmul := congrArg (fun x : ℝ => p * x) hscaled'
    rw [← mul_assoc, hrecip, one_mul] at hmul
    exact hmul.symm
  have hrows : (fun i => rescaledBrownianMelonRow N (w i)) =
      fun i => base i + ⟨fun s => -p * (2 * Real.sqrt (N : ℝ)) - 2 * s * p ^ 2,
        by fun_prop⟩ := by
    funext i
    ext s
    change p *
        ((w i) (Real.toNNReal (rescaledMelonTime N s)) -
          2 * Real.sqrt (N : ℝ) - 2 * s * p) =
        p * w i (Real.toNNReal (1 + a * s)) +
          (-p * (2 * Real.sqrt (N : ℝ)) - 2 * s * p ^ 2)
    rw [htime]
    ring
  have hcommon := lastPassage_common_affine base
      (fun i => base i + ⟨fun s => -p * (2 * Real.sqrt (N : ℝ)) - 2 * s * p ^ 2,
        by fun_prop⟩) (-2 * p ^ 2) (-2 * p * Real.sqrt (N : ℝ)) I (by
      intro i s
      change base i s + (-p * (2 * Real.sqrt (N : ℝ)) - 2 * s * p ^ 2) = _
      ring)
  -- A common drift telescopes to its increment across the window.
  rw [← hrows] at hcommon
  rw [hcommon, hscale]
  change p * lastPassage phys (affineTimeInterval 1 a ha I) +
      (-2 * p ^ 2) * (I.val.2 - I.val.1) =
    p * lastPassage phys (affineTimeInterval 1 a ha I) -
      2 * p ^ 2 * (I.val.2 - I.val.1)
  ring

/-- On two suffix windows with the same start, the actual rescaled rows give
the centered difference on the right side of DOV E:Sn. -/
theorem lastPassage_rescaled_suffix_difference {k : ℕ} (N : ℕ+)
    (w : Fin (k + 1) → NonnegativePath) {s y z : ℝ}
    (hsy : s ≤ y) (hsz : s ≤ z) :
    let f : RowProfiles k := fun i => (w i).comp
      ⟨Real.toNNReal, continuous_real_toNNReal⟩
    let g : RowProfiles k := fun i => rescaledBrownianMelonRow N (w i)
    let a := 2 * (N : ℝ) ^ (-(1 / 3 : ℝ))
    let ha : 0 < a := by dsimp [a]; positivity
    lastPassage g ⟨(s, z), hsz⟩ - lastPassage g ⟨(s, y), hsy⟩ =
      rescaledMelonScale N *
        (lastPassage f (affineTimeInterval 1 a ha ⟨(s, z), hsz⟩) -
          lastPassage f (affineTimeInterval 1 a ha ⟨(s, y), hsy⟩)) -
        2 * (z - y) * (N : ℝ) ^ (1 / 3 : ℝ) := by
  intro f g a ha
  have hz := lastPassage_rescaled_suffix N w ⟨(s, z), hsz⟩
  have hy := lastPassage_rescaled_suffix N w ⟨(s, y), hsy⟩
  change lastPassage g _ = _ at hz hy
  rw [hz, hy]
  -- Subtracting cancels the drift at the common starting time.
  have hscale : rescaledMelonScale N ^ 2 = (N : ℝ) ^ (1 / 3 : ℝ) := by
    unfold rescaledMelonScale
    rw [pow_two, ← Real.rpow_add (by positivity : 0 < (N : ℝ))]
    norm_num
  rw [hscale]
  dsimp only [f, a]
  ring

/-- The difference of finite suffix readouts passes to the limit under
profile convergence, the continuity step in DOV E:SS. -/
theorem tendsto_lastPassage_suffix_difference {k : ℕ}
    (f : ℕ → RowProfiles k) (g : RowProfiles k)
    (hf : Filter.Tendsto f Filter.atTop (nhds g)) {s y z : ℝ}
    (hsy : s ≤ y) (hsz : s ≤ z) :
    Filter.Tendsto
      (fun n => lastPassage (f n) ⟨(s, z), hsz⟩ - lastPassage (f n) ⟨(s, y), hsy⟩)
      Filter.atTop
      (nhds (lastPassage g ⟨(s, z), hsz⟩ - lastPassage g ⟨(s, y), hsy⟩)) := by
  -- Apply joint profile and endpoint continuity at the two fixed endpoints.
  have hread (J : TimeInterval) :
      Filter.Tendsto (fun n => lastPassage (f n) J) Filter.atTop
        (nhds (lastPassage g J)) := by
    have hc : Continuous (fun h : RowProfiles k => lastPassage h J) :=
      (continuous_lastPassage (k := k)).comp
        (continuous_id.prodMk continuous_const : Continuous (fun h : RowProfiles k => (h, J)))
    have hcg : ContinuousAt (fun h : RowProfiles k => lastPassage h J) g :=
      hc.continuousAt
    exact hcg.tendsto.comp hf
  exact (hread ⟨(s, z), hsz⟩).sub (hread ⟨(s, y), hsy⟩)

end PathLaws.DL

end
