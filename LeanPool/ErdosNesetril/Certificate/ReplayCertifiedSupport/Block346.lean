/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module

public import LeanPool.ErdosNesetril.Certificate.ReplayContributionSupport
public import LeanPool.ErdosNesetril.Certificate.ReplayVerifiedBlock.Block346
public import LeanPool.ErdosNesetril.Certificate.ReplayVerifiedBlock.Block347
public import LeanPool.ErdosNesetril.Certificate.ReplayVerifiedBlock.Block348
public import LeanPool.ErdosNesetril.Certificate.ReplayVerifiedBlock.Block349
public import LeanPool.ErdosNesetril.Certificate.ReplayVerifiedBlock.Block350

/-! Check the canonical support of the coefficient rows for block 346. -/

@[expose] public section

namespace EN.Certificate.ReplayCertifiedSupport.Block346



open EN.Certificate.ReplayVerifiedBlock.Block346

theorem canonical : ReplayCanonicalSupport terms :=
  replayBlockTerms_canonical_either block root flags _ keys
    EN.Certificate.ReplaySquareRows.Block346.matrixQ_eq
    (fun i j h _ => keys_eq i j h)

end EN.Certificate.ReplayCertifiedSupport.Block346

namespace EN.Certificate.ReplayCertifiedSupport.Block347



open EN.Certificate.ReplayVerifiedBlock.Block347

theorem canonical : ReplayCanonicalSupport terms :=
  replayBlockTerms_canonical_either block root flags _ keys
    EN.Certificate.ReplaySquareRows.Block347.matrixQ_eq
    (fun i j h _ => keys_eq i j h)

end EN.Certificate.ReplayCertifiedSupport.Block347

namespace EN.Certificate.ReplayCertifiedSupport.Block348



open EN.Certificate.ReplayVerifiedBlock.Block348

theorem canonical : ReplayCanonicalSupport terms :=
  replayBlockTerms_canonical_either block root flags _ keys
    EN.Certificate.ReplaySquareRows.Block348.matrixQ_eq
    (fun i j h _ => keys_eq i j h)

end EN.Certificate.ReplayCertifiedSupport.Block348

namespace EN.Certificate.ReplayCertifiedSupport.Block349



open EN.Certificate.ReplayVerifiedBlock.Block349

theorem canonical : ReplayCanonicalSupport terms :=
  replayBlockTerms_canonical_either block root flags _ keys
    EN.Certificate.ReplaySquareRows.Block349.matrixQ_eq
    (fun i j h _ => keys_eq i j h)

end EN.Certificate.ReplayCertifiedSupport.Block349

namespace EN.Certificate.ReplayCertifiedSupport.Block350



open EN.Certificate.ReplayVerifiedBlock.Block350

theorem canonical : ReplayCanonicalSupport terms :=
  replayBlockTerms_canonical_upper block root flags _ keys
    EN.Certificate.ReplaySquareRows.Block350.matrixQ_eq
    (fun i j h _ => keys_eq i j h)

end EN.Certificate.ReplayCertifiedSupport.Block350
