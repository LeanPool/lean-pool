/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Google Research
-/

-- Modified by Lean Pool for its module layout and pinned dependency versions.

module

public import LeanPool.YuHalfStability.YuHalf.Cert.Check2Eval
public import LeanPool.YuHalfStability.YuHalf.Cert.Data.C2B0a
public import LeanPool.YuHalfStability.YuHalf.Cert.Data.C2B0b
public import LeanPool.YuHalfStability.YuHalf.Cert.Data.C2B0c
public import LeanPool.YuHalfStability.YuHalf.Cert.Data.C2B0d
public import LeanPool.YuHalfStability.YuHalf.Cert.Data.C2B1a
public import LeanPool.YuHalfStability.YuHalf.Cert.Data.C2B1b
public import LeanPool.YuHalfStability.YuHalf.Cert.Data.C2B2a
public import LeanPool.YuHalfStability.YuHalf.Cert.Data.C2B2b
public import LeanPool.YuHalfStability.YuHalf.Cert.Data.C2B3
public import LeanPool.YuHalfStability.YuHalf.Cert.Data.C2B4
public import LeanPool.YuHalfStability.YuHalf.Cert.Data.C2B5
public import LeanPool.YuHalfStability.YuHalf.Cert.Data.C2B6
public import LeanPool.YuHalfStability.YuHalf.Cert.Data.C2B7
public import LeanPool.YuHalfStability.YuHalf.Cert.Data.C2B8
public import LeanPool.YuHalfStability.YuHalf.Cert.Data.C2B9
public import LeanPool.YuHalfStability.YuHalf.Cert.Data.C2B10
public import LeanPool.YuHalfStability.YuHalf.Cert.Data.C2B11
public import LeanPool.YuHalfStability.YuHalf.Cert.Data.C2B12
public import LeanPool.YuHalfStability.YuHalf.Cert.Data.C2B13

@[expose] public section

namespace YuHalf.Cert

open YuHalf.Cert.KernelEval
open YuHalf.Cert.Check2Eval

/-- The nineteen ordered correlation bands certified by Check 2. -/
def allC2Bands : List BandSpec :=
  [Data.bandC2B0a, Data.bandC2B0b, Data.bandC2B0c, Data.bandC2B0d,
   Data.bandC2B1a, Data.bandC2B1b, Data.bandC2B2a, Data.bandC2B2b,
   Data.bandC2B3, Data.bandC2B4, Data.bandC2B5, Data.bandC2B6,
   Data.bandC2B7, Data.bandC2B8, Data.bandC2B9, Data.bandC2B10,
   Data.bandC2B11, Data.bandC2B12, Data.bandC2B13]

theorem allC2Bands_eq : allC2Bands = allBands := rfl

theorem check2_band_idx (i : Fin 19) :
    C2BandHolds (allBands.get (i.cast rfl)) := by
  rcases i with ⟨i, hi⟩
  match i with
  | 0 => exact Data.checkC2_B0a_holds
  | 1 => exact Data.checkC2_B0b_holds
  | 2 => exact Data.checkC2_B0c_holds
  | 3 => exact Data.checkC2_B0d_holds
  | 4 => exact Data.checkC2_B1a_holds
  | 5 => exact Data.checkC2_B1b_holds
  | 6 => exact Data.checkC2_B2a_holds
  | 7 => exact Data.checkC2_B2b_holds
  | 8 => exact Data.checkC2_B3_holds
  | 9 => exact Data.checkC2_B4_holds
  | 10 => exact Data.checkC2_B5_holds
  | 11 => exact Data.checkC2_B6_holds
  | 12 => exact Data.checkC2_B7_holds
  | 13 => exact Data.checkC2_B8_holds
  | 14 => exact Data.checkC2_B9_holds
  | 15 => exact Data.checkC2_B10_holds
  | 16 => exact Data.checkC2_B11_holds
  | 17 => exact Data.checkC2_B12_holds
  | 18 => exact Data.checkC2_B13_holds
  | n + 19 => omega

end YuHalf.Cert
