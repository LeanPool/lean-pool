/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/- Adapted from the MIT-licensed gpartin/LeanWignerDerivation. -/
module

public import LeanPool.C19Wigner.NativeTick

/-! # Matching the long-wave multiplier to actual tick powers -/

@[expose] public section

open LeanDirac C19SpeedLimit Complex ComplexConjugate

namespace C19Wigner

theorem native_endpoint_power (L : ℕ) {h : ℝ} (hs : StableBand h)
    (p r : Site L) (n : ℕ) :
    root L h p ^ n * conj (root L h r ^ n) =
      Complex.exp (I * (((n : ℝ) * h *
        (frequency h (modalRate L p) - frequency h (modalRate L r))) : ℝ)) := by
  rw [root_eq_exp L hs, root_eq_exp L hs, ← Complex.exp_natCast_mul, ← Complex.exp_natCast_mul,
    ← Complex.exp_conj, ← Complex.exp_add]
  have hh (x : ℝ) : h * frequency h x = tickAngle h x := by
    unfold frequency
    field_simp [hs.1.ne']
  rw [mul_assoc, mul_sub, hh, hh]
  simp only [map_mul, map_natCast, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  congr 1
  ring

/-- The native phase convention uses the positive exponential. The
conventional Wigner multiplier is its complex conjugate. -/
theorem native_beat_power (L : ℕ) {h : ℝ} (hs : StableBand h)
    (k q : Site L) (n : ℕ) :
    beat L h k q ^ n =
      Complex.exp (I * (((n : ℝ) * h *
        (frequency h (modalRate L (k + q)) - frequency h (modalRate L (k - q)))) : ℝ)) := by
  simpa only [beat, mul_pow, map_pow] using native_endpoint_power L hs (k + q) (k - q) n

end C19Wigner
