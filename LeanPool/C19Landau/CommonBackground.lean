/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/
module

public import LeanPool.C19Landau.NativeReceiver

/-! # The fixed-background gate for a physical Landau threshold -/

@[expose] public section

namespace C19Landau

open C19Bogoliubov

noncomputable section

/-- At every fixed finite grid the two resolved wave numbers use distinct
occupied χ backgrounds in the imported critical-family construction. This
prevents the family infimum from being called the spectrum of one native
medium without an additional common-background theorem. -/
theorem distinct_native_preparations (n : ℕ) :
    waveDensity 1 n < waveDensity 2 n := by
  have hp := pitch_pos n
  have hs : 0 < (pitch n)^2 := sq_pos_of_pos hp
  unfold waveDensity criticalDensity resolution
  norm_num
  nlinarith

end

end C19Landau
