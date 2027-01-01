/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module

public import LeanPool.ErdosNesetril.Certificate.ReplayContributionSupport
public import LeanPool.ErdosNesetril.Certificate.ReplayVerifiedBlock.Block320
public import LeanPool.ErdosNesetril.Certificate.ReplayVerifiedBlock.Block321
public import LeanPool.ErdosNesetril.Certificate.ReplayVerifiedBlock.Block322
public import LeanPool.ErdosNesetril.Certificate.ReplayVerifiedBlock.Block323
public import LeanPool.ErdosNesetril.Certificate.ReplayVerifiedBlock.Block324
public import LeanPool.ErdosNesetril.Certificate.ReplayVerifiedBlock.Block325

/-! Check the canonical support of the coefficient rows for block 320. -/

@[expose] public section

namespace EN.Certificate.ReplayCertifiedSupport.Block320



open EN.Certificate.ReplayVerifiedBlock.Block320

theorem canonical : ReplayCanonicalSupport terms :=
  replayBlockTerms_canonical_upper block root flags _ keys
    EN.Certificate.ReplaySquareRows.Block320.matrixQ_eq
    (fun i j h _ => keys_eq i j h)

end EN.Certificate.ReplayCertifiedSupport.Block320

namespace EN.Certificate.ReplayCertifiedSupport.Block321



open EN.Certificate.ReplayVerifiedBlock.Block321

theorem canonical : ReplayCanonicalSupport terms :=
  replayBlockTerms_canonical_upper block root flags _ keys
    EN.Certificate.ReplaySquareRows.Block321.matrixQ_eq
    (fun i j h _ => keys_eq i j h)

end EN.Certificate.ReplayCertifiedSupport.Block321

namespace EN.Certificate.ReplayCertifiedSupport.Block322



open EN.Certificate.ReplayVerifiedBlock.Block322

theorem canonical : ReplayCanonicalSupport terms :=
  replayBlockTerms_canonical_upper block root flags _ keys
    EN.Certificate.ReplaySquareRows.Block322.matrixQ_eq
    (fun i j h _ => keys_eq i j h)

end EN.Certificate.ReplayCertifiedSupport.Block322

namespace EN.Certificate.ReplayCertifiedSupport.Block323



open EN.Certificate.ReplayVerifiedBlock.Block323

theorem canonical : ReplayCanonicalSupport terms :=
  replayBlockTerms_canonical_upper block root flags _ keys
    EN.Certificate.ReplaySquareRows.Block323.matrixQ_eq
    (fun i j h _ => keys_eq i j h)

end EN.Certificate.ReplayCertifiedSupport.Block323

namespace EN.Certificate.ReplayCertifiedSupport.Block324



open EN.Certificate.ReplayVerifiedBlock.Block324

theorem canonical : ReplayCanonicalSupport terms :=
  replayBlockTerms_canonical_upper block root flags _ keys
    EN.Certificate.ReplaySquareRows.Block324.matrixQ_eq
    (fun i j h _ => keys_eq i j h)

end EN.Certificate.ReplayCertifiedSupport.Block324

namespace EN.Certificate.ReplayCertifiedSupport.Block325



open EN.Certificate.ReplayVerifiedBlock.Block325

theorem canonical : ReplayCanonicalSupport terms :=
  replayBlockTerms_canonical_either block root flags _ keys
    EN.Certificate.ReplaySquareRows.Block325.matrixQ_eq
    (fun i j h _ => keys_eq i j h)

end EN.Certificate.ReplayCertifiedSupport.Block325
