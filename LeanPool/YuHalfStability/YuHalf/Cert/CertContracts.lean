/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Google Research
-/

-- Modified by Lean Pool for its module layout and pinned dependency versions.

module

public import LeanPool.YuHalfStability.YuHalf.Cert.Check2Eval
public import LeanPool.YuHalfStability.YuHalf.Cert.Check4Eval
public import LeanPool.YuHalfStability.YuHalf.Cert.Check2All
public import LeanPool.YuHalfStability.YuHalf.Cert.Check4All

/-!
# `YuHalf.Cert.CertContracts`: Certificate Shard Contracts (`Check 2` & `Check 4`)

Aggregates the kernel-verified 19-band certificates `YuHalf.Cert.Check2All` (`423,275` leaves across
`299` shards) and `YuHalf.Cert.Check4All` (`122,306` leaves across `153` shards) for consumption by
`YuHalf/Check2/Theorem51.lean` and `YuHalf/Duality/Check4.lean`.
-/

@[expose] public section

namespace YuHalf.Cert

open YuHalf.Cert.KernelEval
open YuHalf.Cert.Check2Eval
open YuHalf.Cert.Check4Eval

theorem all_check2_bands (i : Fin 19) :
    C2BandHolds (allBands.get (i.cast rfl)) :=
  check2_band_idx i

theorem all_check4_bands (i : Fin 19) :
    C4BandHolds (allBands.get (i.cast rfl)) :=
  check4_band_idx i

end YuHalf.Cert
