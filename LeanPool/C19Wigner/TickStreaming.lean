/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/- Adapted from the MIT-licensed gpartin/LeanWignerDerivation. -/
module

public import LeanPool.C19Wigner.Streaming

/-! # Matching the long-wave multiplier to actual tick powers -/

@[expose] public section

open LeanDirac C19SpeedLimit Complex Filter
open scoped Topology

namespace C19Wigner

/-- The native phase convention uses the positive exponential. The
conventional Wigner multiplier is its complex conjugate. -/
theorem native_beat_power (L : ℕ) {h : ℝ} (hs : StableBand h)
    (k q : Site L) (n : ℕ) :
    beat L h k q ^ n =
      Complex.exp (I * (((n : ℝ) * h *
        (frequency h (modalRate L (k + q)) - frequency h (modalRate L (k - q)))) : ℝ)) := by
  rw [beat_eq_exp L hs, ← Complex.exp_nat_mul]
  have hrate (x : ℝ) : h * frequency h x = tickAngle h x := by
    unfold frequency
    field_simp [hs.1.ne']
  have hc : (n : ℝ) * h *
      (frequency h (modalRate L (k + q)) - frequency h (modalRate L (k - q))) =
      (n : ℝ) * (tickAngle h (modalRate L (k + q)) - tickAngle h (modalRate L (k - q))) := by
    rw [mul_assoc, mul_sub, hrate, hrate]
  rw [hc]
  push_cast
  congr 1
  ring

end C19Wigner
