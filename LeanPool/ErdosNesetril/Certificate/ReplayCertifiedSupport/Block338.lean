/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module

public import LeanPool.ErdosNesetril.Certificate.ReplayContributionSupport
public import LeanPool.ErdosNesetril.Certificate.ReplayVerifiedBlock.Block338
public import LeanPool.ErdosNesetril.Certificate.ReplayVerifiedBlock.Block339
public import LeanPool.ErdosNesetril.Certificate.ReplayVerifiedBlock.Block340
public import LeanPool.ErdosNesetril.Certificate.ReplayVerifiedBlock.Block341
public import LeanPool.ErdosNesetril.Certificate.ReplayVerifiedBlock.Block342
public import LeanPool.ErdosNesetril.Certificate.ReplayVerifiedBlock.Block343
public import LeanPool.ErdosNesetril.Certificate.ReplayVerifiedBlock.Block344
public import LeanPool.ErdosNesetril.Certificate.ReplayVerifiedBlock.Block345

/-! Check the canonical support of the coefficient rows for block 338. -/

@[expose] public section

namespace EN.Certificate.ReplayCertifiedSupport.Block338



open EN.Certificate.ReplayVerifiedBlock.Block338

theorem canonical : ReplayCanonicalSupport terms :=
  replayBlockTerms_canonical_either block root flags _ keys
    EN.Certificate.ReplaySquareRows.Block338.matrixQ_eq
    (fun i j h _ => keys_eq i j h)

end EN.Certificate.ReplayCertifiedSupport.Block338

namespace EN.Certificate.ReplayCertifiedSupport.Block339



open EN.Certificate.ReplayVerifiedBlock.Block339

theorem canonical : ReplayCanonicalSupport terms :=
  replayBlockTerms_canonical_either block root flags _ keys
    EN.Certificate.ReplaySquareRows.Block339.matrixQ_eq
    (fun i j h _ => keys_eq i j h)

end EN.Certificate.ReplayCertifiedSupport.Block339

namespace EN.Certificate.ReplayCertifiedSupport.Block340



open EN.Certificate.ReplayVerifiedBlock.Block340

theorem canonical : ReplayCanonicalSupport terms :=
  replayBlockTerms_canonical_either block root flags _ keys
    EN.Certificate.ReplaySquareRows.Block340.matrixQ_eq
    (fun i j h _ => keys_eq i j h)

end EN.Certificate.ReplayCertifiedSupport.Block340

namespace EN.Certificate.ReplayCertifiedSupport.Block341



open EN.Certificate.ReplayVerifiedBlock.Block341

theorem canonical : ReplayCanonicalSupport terms :=
  replayBlockTerms_canonical_either block root flags _ keys
    EN.Certificate.ReplaySquareRows.Block341.matrixQ_eq
    (fun i j h _ => keys_eq i j h)

end EN.Certificate.ReplayCertifiedSupport.Block341

namespace EN.Certificate.ReplayCertifiedSupport.Block342



open EN.Certificate.ReplayVerifiedBlock.Block342

theorem canonical : ReplayCanonicalSupport terms :=
  replayBlockTerms_canonical_either block root flags _ keys
    EN.Certificate.ReplaySquareRows.Block342.matrixQ_eq
    (fun i j h _ => keys_eq i j h)

end EN.Certificate.ReplayCertifiedSupport.Block342

namespace EN.Certificate.ReplayCertifiedSupport.Block343



open EN.Certificate.ReplayVerifiedBlock.Block343

theorem canonical : ReplayCanonicalSupport terms :=
  replayBlockTerms_canonical_either block root flags _ keys
    EN.Certificate.ReplaySquareRows.Block343.matrixQ_eq
    (fun i j h _ => keys_eq i j h)

end EN.Certificate.ReplayCertifiedSupport.Block343

namespace EN.Certificate.ReplayCertifiedSupport.Block344



open EN.Certificate.ReplayVerifiedBlock.Block344

theorem canonical : ReplayCanonicalSupport terms :=
  replayBlockTerms_canonical_upper block root flags _ keys
    EN.Certificate.ReplaySquareRows.Block344.matrixQ_eq
    (fun i j h _ => keys_eq i j h)

end EN.Certificate.ReplayCertifiedSupport.Block344

namespace EN.Certificate.ReplayCertifiedSupport.Block345



open EN.Certificate.ReplayVerifiedBlock.Block345

theorem canonical : ReplayCanonicalSupport terms :=
  replayBlockTerms_canonical_upper block root flags _ keys
    EN.Certificate.ReplaySquareRows.Block345.matrixQ_eq
    (fun i j h _ => keys_eq i j h)

end EN.Certificate.ReplayCertifiedSupport.Block345
