/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module
public import LeanPool.ErdosNesetril.Certificate.ReplayContributionSupport
public import LeanPool.ErdosNesetril.Certificate.ReplayVerifiedBlock.Block326
public import LeanPool.ErdosNesetril.Certificate.ReplayVerifiedBlock.Block327
public import LeanPool.ErdosNesetril.Certificate.ReplayVerifiedBlock.Block328
public import LeanPool.ErdosNesetril.Certificate.ReplayVerifiedBlock.Block329
public import LeanPool.ErdosNesetril.Certificate.ReplayVerifiedBlock.Block330
public import LeanPool.ErdosNesetril.Certificate.ReplayVerifiedBlock.Block331
public import LeanPool.ErdosNesetril.Certificate.ReplayVerifiedBlock.Block332
public import LeanPool.ErdosNesetril.Certificate.ReplayVerifiedBlock.Block333
public import LeanPool.ErdosNesetril.Certificate.ReplayVerifiedBlock.Block334
public import LeanPool.ErdosNesetril.Certificate.ReplayVerifiedBlock.Block335
public import LeanPool.ErdosNesetril.Certificate.ReplayVerifiedBlock.Block336
public import LeanPool.ErdosNesetril.Certificate.ReplayVerifiedBlock.Block337

/-! Check the canonical support of the coefficient rows for block 326. -/

@[expose] public section

/- EN.Certificate.ReplayCertifiedSupport.Block326 -/
section
namespace EN.Certificate.ReplayCertifiedSupport.Block326



open EN.Certificate.ReplayVerifiedBlock.Block326

theorem canonical : ReplayCanonicalSupport terms :=
  replayBlockTerms_canonical_upper block root flags _ keys
    EN.Certificate.ReplaySquareRows.Block326.matrixQ_eq
    (fun i j h _ => keys_eq i j h)

end EN.Certificate.ReplayCertifiedSupport.Block326

namespace EN.Certificate.ReplayCertifiedSupport.Block327



open EN.Certificate.ReplayVerifiedBlock.Block327

theorem canonical : ReplayCanonicalSupport terms :=
  replayBlockTerms_canonical_upper block root flags _ keys
    EN.Certificate.ReplaySquareRows.Block327.matrixQ_eq
    (fun i j h _ => keys_eq i j h)

end EN.Certificate.ReplayCertifiedSupport.Block327

namespace EN.Certificate.ReplayCertifiedSupport.Block328



open EN.Certificate.ReplayVerifiedBlock.Block328

theorem canonical : ReplayCanonicalSupport terms :=
  replayBlockTerms_canonical_either block root flags _ keys
    EN.Certificate.ReplaySquareRows.Block328.matrixQ_eq
    (fun i j h _ => keys_eq i j h)

end EN.Certificate.ReplayCertifiedSupport.Block328

namespace EN.Certificate.ReplayCertifiedSupport.Block329



open EN.Certificate.ReplayVerifiedBlock.Block329

theorem canonical : ReplayCanonicalSupport terms :=
  replayBlockTerms_canonical_upper block root flags _ keys
    EN.Certificate.ReplaySquareRows.Block329.matrixQ_eq
    (fun i j h _ => keys_eq i j h)

end EN.Certificate.ReplayCertifiedSupport.Block329

namespace EN.Certificate.ReplayCertifiedSupport.Block330



open EN.Certificate.ReplayVerifiedBlock.Block330

theorem canonical : ReplayCanonicalSupport terms :=
  replayBlockTerms_canonical_either block root flags _ keys
    EN.Certificate.ReplaySquareRows.Block330.matrixQ_eq
    (fun i j h _ => keys_eq i j h)

end EN.Certificate.ReplayCertifiedSupport.Block330

namespace EN.Certificate.ReplayCertifiedSupport.Block331



open EN.Certificate.ReplayVerifiedBlock.Block331

theorem canonical : ReplayCanonicalSupport terms :=
  replayBlockTerms_canonical_either block root flags _ keys
    EN.Certificate.ReplaySquareRows.Block331.matrixQ_eq
    (fun i j h _ => keys_eq i j h)

end EN.Certificate.ReplayCertifiedSupport.Block331

namespace EN.Certificate.ReplayCertifiedSupport.Block332



open EN.Certificate.ReplayVerifiedBlock.Block332

theorem canonical : ReplayCanonicalSupport terms :=
  replayBlockTerms_canonical_either block root flags _ keys
    EN.Certificate.ReplaySquareRows.Block332.matrixQ_eq
    (fun i j h _ => keys_eq i j h)

end EN.Certificate.ReplayCertifiedSupport.Block332

namespace EN.Certificate.ReplayCertifiedSupport.Block333



open EN.Certificate.ReplayVerifiedBlock.Block333

theorem canonical : ReplayCanonicalSupport terms :=
  replayBlockTerms_canonical_either block root flags _ keys
    EN.Certificate.ReplaySquareRows.Block333.matrixQ_eq
    (fun i j h _ => keys_eq i j h)

end EN.Certificate.ReplayCertifiedSupport.Block333
end

/- EN.Certificate.ReplayCertifiedSupport.Block334 -/
section
namespace EN.Certificate.ReplayCertifiedSupport.Block334



open EN.Certificate.ReplayVerifiedBlock.Block334

theorem canonical : ReplayCanonicalSupport terms :=
  replayBlockTerms_canonical_either block root flags _ keys
    EN.Certificate.ReplaySquareRows.Block334.matrixQ_eq
    (fun i j h _ => keys_eq i j h)

end EN.Certificate.ReplayCertifiedSupport.Block334

namespace EN.Certificate.ReplayCertifiedSupport.Block335



open EN.Certificate.ReplayVerifiedBlock.Block335

theorem canonical : ReplayCanonicalSupport terms :=
  replayBlockTerms_canonical_upper block root flags _ keys
    EN.Certificate.ReplaySquareRows.Block335.matrixQ_eq
    (fun i j h _ => keys_eq i j h)

end EN.Certificate.ReplayCertifiedSupport.Block335

namespace EN.Certificate.ReplayCertifiedSupport.Block336



open EN.Certificate.ReplayVerifiedBlock.Block336

theorem canonical : ReplayCanonicalSupport terms :=
  replayBlockTerms_canonical_upper block root flags _ keys
    EN.Certificate.ReplaySquareRows.Block336.matrixQ_eq
    (fun i j h _ => keys_eq i j h)

end EN.Certificate.ReplayCertifiedSupport.Block336

namespace EN.Certificate.ReplayCertifiedSupport.Block337



open EN.Certificate.ReplayVerifiedBlock.Block337

theorem canonical : ReplayCanonicalSupport terms :=
  replayBlockTerms_canonical_either block root flags _ keys
    EN.Certificate.ReplaySquareRows.Block337.matrixQ_eq
    (fun i j h _ => keys_eq i j h)

end EN.Certificate.ReplayCertifiedSupport.Block337
end
