/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Google Research
-/
module

public import LeanPool.YuHalfStability.YuHalf.Kernel.Defs

/-!
# Cauchy–Schwarz coefficients for half-stability

The one-line coefficients are used for the symmetric comparison in Check 1.
The paired coefficients are used to combine the two section bounds in Check 4.
-/

@[expose] public section

namespace YuHalf.Profile

open YuHalf.Kernel

noncomputable def cs_c0 (mu lam t : ℝ) : ℝ :=
  Real.sqrt (mu / lam) * Real.sqrt (1 - t ^ 2)

noncomputable def cs_c1 (al mu lam t s : ℝ) : ℝ :=
  1 / 2 - al * (1 - t) / (2 * lam) - (s / (4 * cL_real)) * cs_c0 mu lam t

noncomputable def cs_c2 (al mu lam t s : ℝ) : ℝ :=
  1 / 2 - (1 - al) * (1 - t) / (2 * lam) + (s / (4 * cL_real)) * cs_c0 mu lam t

end YuHalf.Profile

namespace YuHalf.Duality

open YuHalf.Cert.KernelEval YuHalf.Profile

noncomputable def cs_A (b : BandSpec) (t1 t2 s : ℝ) : ℝ :=
  Real.sqrt (cs_c1 b.alR b.muR b.lamR t1 s * cs_c2 b.alR b.muR b.lamR t2 s)

noncomputable def cs_B (b : BandSpec) (t1 t2 s : ℝ) : ℝ :=
  Real.sqrt (cs_c2 b.alR b.muR b.lamR t1 s * cs_c1 b.alR b.muR b.lamR t2 s)

noncomputable def cs_C0 (b : BandSpec) (t1 t2 : ℝ) : ℝ :=
  Real.sqrt (cs_c0 b.muR b.lamR t1 * cs_c0 b.muR b.lamR t2)

end YuHalf.Duality
