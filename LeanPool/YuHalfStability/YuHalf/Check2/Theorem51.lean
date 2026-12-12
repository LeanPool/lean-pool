/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Google Research
-/

-- Modified by Lean Pool for its module layout and pinned dependency versions.

module

public import LeanPool.YuHalfStability.YuHalf.Check2.BandSound
public import LeanPool.YuHalfStability.YuHalf.Cert.Check2All

/-! # The pointwise two-point inequality for the nineteen certified bands -/

@[expose] public section

namespace YuHalf.Check2

open YuHalf.Cert
open YuHalf.Cert.KernelEval
open YuHalf.Cert.Check2Eval
open YuHalf.Kernel

/-- **Theorem 4.20 (Pointwise Two-Point Inequality Across All 19 Bands).** -/
theorem theorem51_band (i : Fin 19) {p0 p1 d : ℝ}
    (hd0 : 0 < d)
    (hdLo : (allBands.get (i.cast allBands_length.symm)).dLoR ≤ d)
    (hdHi : d ≤ (allBands.get (i.cast allBands_length.symm)).dHiR)
    (hp0 : 0 ≤ p0) (hp01 : p0 ≤ p1) (hp1 : p1 ≤ 1) :
    let b := allBands.get (i.cast allBands_length.symm)
    TwoPtIneq b.alR b.muR b.lamR p0 p1 d :=
  checkC2Band_sound (band_valid i) (YuHalf.Cert.check2_band_idx i) hd0 hdLo hdHi hp0 hp01 hp1

end YuHalf.Check2
