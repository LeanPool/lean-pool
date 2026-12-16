/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Google Research
-/

-- Modified by Lean Pool for its module layout and pinned dependency versions.

module

public import LeanPool.YuHalfStability.YuHalf.Cert.Check4Eval
public import LeanPool.YuHalfStability.YuHalf.Cert.Data.C4B0a
public import LeanPool.YuHalfStability.YuHalf.Cert.Data.C4B0b
public import LeanPool.YuHalfStability.YuHalf.Cert.Data.C4B0c
public import LeanPool.YuHalfStability.YuHalf.Cert.Data.C4B0d
public import LeanPool.YuHalfStability.YuHalf.Cert.Data.C4B1a
public import LeanPool.YuHalfStability.YuHalf.Cert.Data.C4B1b
public import LeanPool.YuHalfStability.YuHalf.Cert.Data.C4B2a
public import LeanPool.YuHalfStability.YuHalf.Cert.Data.C4B2b
public import LeanPool.YuHalfStability.YuHalf.Cert.Data.C4B3
public import LeanPool.YuHalfStability.YuHalf.Cert.Data.C4B4
public import LeanPool.YuHalfStability.YuHalf.Cert.Data.C4B5
public import LeanPool.YuHalfStability.YuHalf.Cert.Data.C4B6
public import LeanPool.YuHalfStability.YuHalf.Cert.Data.C4B7
public import LeanPool.YuHalfStability.YuHalf.Cert.Data.C4B8
public import LeanPool.YuHalfStability.YuHalf.Cert.Data.C4B9
public import LeanPool.YuHalfStability.YuHalf.Cert.Data.C4B10
public import LeanPool.YuHalfStability.YuHalf.Cert.Data.C4B11
public import LeanPool.YuHalfStability.YuHalf.Cert.Data.C4B12
public import LeanPool.YuHalfStability.YuHalf.Cert.Data.C4B13

@[expose] public section

namespace YuHalf.Cert

open YuHalf.Cert.KernelEval
open YuHalf.Cert.Check4Eval

/-- The nineteen ordered correlation bands certified by Check 4. -/
def allC4Bands : List BandSpec :=
  [Data.bandC4B0a, Data.bandC4B0b, Data.bandC4B0c, Data.bandC4B0d,
   Data.bandC4B1a, Data.bandC4B1b, Data.bandC4B2a, Data.bandC4B2b,
   Data.bandC4B3, Data.bandC4B4, Data.bandC4B5, Data.bandC4B6,
   Data.bandC4B7, Data.bandC4B8, Data.bandC4B9, Data.bandC4B10,
   Data.bandC4B11, Data.bandC4B12, Data.bandC4B13]

theorem allC4Bands_eq : allC4Bands = allBands := rfl

theorem check4_band_idx (i : Fin 19) :
    C4BandHolds (allBands.get (i.cast rfl)) := by
  rcases i with ⟨i, hi⟩
  match i with
  | 0 => exact Data.checkC4_B0a_holds
  | 1 => exact Data.checkC4_B0b_holds
  | 2 => exact Data.checkC4_B0c_holds
  | 3 => exact Data.checkC4_B0d_holds
  | 4 => exact Data.checkC4_B1a_holds
  | 5 => exact Data.checkC4_B1b_holds
  | 6 => exact Data.checkC4_B2a_holds
  | 7 => exact Data.checkC4_B2b_holds
  | 8 => exact Data.checkC4_B3_holds
  | 9 => exact Data.checkC4_B4_holds
  | 10 => exact Data.checkC4_B5_holds
  | 11 => exact Data.checkC4_B6_holds
  | 12 => exact Data.checkC4_B7_holds
  | 13 => exact Data.checkC4_B8_holds
  | 14 => exact Data.checkC4_B9_holds
  | 15 => exact Data.checkC4_B10_holds
  | 16 => exact Data.checkC4_B11_holds
  | 17 => exact Data.checkC4_B12_holds
  | 18 => exact Data.checkC4_B13_holds
  | n + 19 => omega

end YuHalf.Cert
