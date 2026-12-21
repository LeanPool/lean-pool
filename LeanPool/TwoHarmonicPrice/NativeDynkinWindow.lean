/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.TwoHarmonicPrice.NativeDynkinNoise
public import LeanPool.TwoHarmonicPrice.NativeLevyWindowDriver
public import LeanPool.TwoHarmonicPrice.NativeSignedWeakTorusFrontier

/-! # Native Dynkin Window -/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Finset Set
open scoped NNReal ENNReal MeasureTheory Topology InnerProductSpace

namespace C201.AppendixB.Path
namespace Bridge

variable {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {P : ProbabilityMeasure Ω}
  {F : Filtration ℝ≥0 mΩ} {d : ℕ} {p : State d} {D : Fields p}

theorem Solves.window {X : Field Ω (Fin d)} {s : NativeCurrentSign}
    (u : Solves F (P : Measure Ω) X D s) (L : D.Factor) (T : ℝ≥0) :
    ∃ J : NativeSignedWeakTorusWindow P (D.weak L) s T, J.state = onWindow T X := by
  obtain ⟨W, hW, rows⟩ := u.whiten L
  let Z (t : ℝ≥0) (ω : Ω) : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun i => W i t ω)
  have hc : ∀ᵐ ω ∂(P : Measure Ω), Continuous (Z · ω) :=
    hW.cont.mono fun ω h =>
      (PiLp.continuous_toLp 2 (fun _ : Fin d => ℝ)).comp (continuous_pi h)
  have h0 : ∀ᵐ ω ∂(P : Measure Ω), Z 0 ω = 0 := by
    filter_upwards [ae_all_iff.mpr hW.zero] with ω h
    ext i
    exact h i
  have hQ (i j : Fin d) :
    Martingale (fun r ω => Z r ω i * Z r ω j - (if i = j then (r : ℝ) else 0)) F
      (P : Measure Ω) :=
    by simpa only [Cross, area_eye] using! hW.cov i j
  obtain ⟨drv, gauss, cc⟩ :=
    C201.Levy.original_window_driver_of_brackets (W := Z) (F := F) (P := (P : Measure Ω))
      hW.mg hQ h0 hc T
  exact
    ⟨⟨fun r => F (closedWindowNNReal r), driver T W, drv, gauss, cc, X 0, u.ad 0,
        onWindow T X, weak_from_rows (S := L.S) (b := D.drift s) u.ad u.cont rows T⟩,
      rfl⟩
end Bridge
end C201.AppendixB.Path
