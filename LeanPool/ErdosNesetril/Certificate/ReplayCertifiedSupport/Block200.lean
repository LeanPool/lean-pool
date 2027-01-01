/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module
public import LeanPool.ErdosNesetril.Certificate.ReplayContributionSupport
public import LeanPool.ErdosNesetril.Certificate.ReplayVerifiedBlock.Block204
public import LeanPool.ErdosNesetril.Certificate.ReplayVerifiedBlock.Block207
public import LeanPool.ErdosNesetril.Certificate.ReplayVerifiedBlock.Block212
public import LeanPool.ErdosNesetril.Certificate.ReplayVerifiedBlock.Block213
public import LeanPool.ErdosNesetril.Certificate.ReplayVerifiedBlock.Block214
public import LeanPool.ErdosNesetril.Certificate.ReplayVerifiedBlock.Block216
public import LeanPool.ErdosNesetril.Certificate.ReplayVerifiedBlock.Block218
public import LeanPool.ErdosNesetril.Certificate.ReplayVerifiedBlock.Block220
public import LeanPool.ErdosNesetril.Certificate.ReplayVerifiedBlock.Block221
public import LeanPool.ErdosNesetril.Certificate.ReplayVerifiedBlock.Block224
public import LeanPool.ErdosNesetril.Certificate.ReplayVerifiedBlock.Block228
public import LeanPool.ErdosNesetril.Certificate.ReplayVerifiedBlock.Block229
public import LeanPool.ErdosNesetril.Certificate.ReplayVerifiedBlock.Block230
public import LeanPool.ErdosNesetril.Certificate.ReplayVerifiedBlock.Block232
public import LeanPool.ErdosNesetril.Certificate.ReplayVerifiedBlock.Block235
public import LeanPool.ErdosNesetril.Certificate.ReplayVerifiedBlock.Block237
public import LeanPool.ErdosNesetril.Certificate.ReplayVerifiedBlock.Block239

/-! Check the canonical support of the coefficient rows for block 200. -/

@[expose] public section

/- EN.Certificate.ReplayCertifiedSupport.Block200 -/
section
namespace EN.Certificate.ReplayCertifiedSupport.Block204



open EN.Certificate.ReplayVerifiedBlock.Block204

theorem canonical : ReplayCanonicalSupport terms :=
  replayBlockTerms_canonical_upper block root flags _ keys
    EN.Certificate.ReplaySquareRows.Block204.matrixQ_eq
    (fun i j h _ => keys_eq i j h)

end EN.Certificate.ReplayCertifiedSupport.Block204

namespace EN.Certificate.ReplayCertifiedSupport.Block207



open EN.Certificate.ReplayVerifiedBlock.Block207

theorem canonical : ReplayCanonicalSupport terms :=
  replayBlockTerms_canonical_upper block root flags _ keys
    EN.Certificate.ReplaySquareRows.Block207.matrixQ_eq
    (fun i j h _ => keys_eq i j h)

end EN.Certificate.ReplayCertifiedSupport.Block207
end

/- EN.Certificate.ReplayCertifiedSupport.Block208 -/
section
namespace EN.Certificate.ReplayCertifiedSupport.Block212



open EN.Certificate.ReplayVerifiedBlock.Block212

theorem canonical : ReplayCanonicalSupport terms :=
  replayBlockTerms_canonical_upper block root flags _ keys
    EN.Certificate.ReplaySquareRows.Block212.matrixQ_eq
    (fun i j h _ => keys_eq i j h)

end EN.Certificate.ReplayCertifiedSupport.Block212

namespace EN.Certificate.ReplayCertifiedSupport.Block213



open EN.Certificate.ReplayVerifiedBlock.Block213

theorem canonical : ReplayCanonicalSupport terms :=
  replayBlockTerms_canonical_upper block root flags _ keys
    EN.Certificate.ReplaySquareRows.Block213.matrixQ_eq
    (fun i j h _ => keys_eq i j h)

end EN.Certificate.ReplayCertifiedSupport.Block213

namespace EN.Certificate.ReplayCertifiedSupport.Block214



open EN.Certificate.ReplayVerifiedBlock.Block214

theorem canonical : ReplayCanonicalSupport terms :=
  replayBlockTerms_canonical_upper block root flags _ keys
    EN.Certificate.ReplaySquareRows.Block214.matrixQ_eq
    (fun i j h _ => keys_eq i j h)

end EN.Certificate.ReplayCertifiedSupport.Block214
end

/- EN.Certificate.ReplayCertifiedSupport.Block216 -/
section
namespace EN.Certificate.ReplayCertifiedSupport.Block216



open EN.Certificate.ReplayVerifiedBlock.Block216

theorem canonical : ReplayCanonicalSupport terms :=
  replayBlockTerms_canonical_upper block root flags _ keys
    EN.Certificate.ReplaySquareRows.Block216.matrixQ_eq
    (fun i j h _ => keys_eq i j h)

end EN.Certificate.ReplayCertifiedSupport.Block216

namespace EN.Certificate.ReplayCertifiedSupport.Block218



open EN.Certificate.ReplayVerifiedBlock.Block218

theorem canonical : ReplayCanonicalSupport terms :=
  replayBlockTerms_canonical_upper block root flags _ keys
    EN.Certificate.ReplaySquareRows.Block218.matrixQ_eq
    (fun i j h _ => keys_eq i j h)

end EN.Certificate.ReplayCertifiedSupport.Block218

namespace EN.Certificate.ReplayCertifiedSupport.Block220



open EN.Certificate.ReplayVerifiedBlock.Block220

theorem canonical : ReplayCanonicalSupport terms :=
  replayBlockTerms_canonical_upper block root flags _ keys
    EN.Certificate.ReplaySquareRows.Block220.matrixQ_eq
    (fun i j h _ => keys_eq i j h)

end EN.Certificate.ReplayCertifiedSupport.Block220

namespace EN.Certificate.ReplayCertifiedSupport.Block221



open EN.Certificate.ReplayVerifiedBlock.Block221

theorem canonical : ReplayCanonicalSupport terms :=
  replayBlockTerms_canonical_upper block root flags _ keys
    EN.Certificate.ReplaySquareRows.Block221.matrixQ_eq
    (fun i j h _ => keys_eq i j h)

end EN.Certificate.ReplayCertifiedSupport.Block221
end

/- EN.Certificate.ReplayCertifiedSupport.Block224 -/
section
namespace EN.Certificate.ReplayCertifiedSupport.Block224



open EN.Certificate.ReplayVerifiedBlock.Block224

theorem canonical : ReplayCanonicalSupport terms :=
  replayBlockTerms_canonical_upper block root flags _ keys
    EN.Certificate.ReplaySquareRows.Block224.matrixQ_eq
    (fun i j h _ => keys_eq i j h)

end EN.Certificate.ReplayCertifiedSupport.Block224

namespace EN.Certificate.ReplayCertifiedSupport.Block228



open EN.Certificate.ReplayVerifiedBlock.Block228

theorem canonical : ReplayCanonicalSupport terms :=
  replayBlockTerms_canonical_upper block root flags _ keys
    EN.Certificate.ReplaySquareRows.Block228.matrixQ_eq
    (fun i j h _ => keys_eq i j h)

end EN.Certificate.ReplayCertifiedSupport.Block228

namespace EN.Certificate.ReplayCertifiedSupport.Block229



open EN.Certificate.ReplayVerifiedBlock.Block229

theorem canonical : ReplayCanonicalSupport terms :=
  replayBlockTerms_canonical_upper block root flags _ keys
    EN.Certificate.ReplaySquareRows.Block229.matrixQ_eq
    (fun i j h _ => keys_eq i j h)

end EN.Certificate.ReplayCertifiedSupport.Block229

namespace EN.Certificate.ReplayCertifiedSupport.Block230



open EN.Certificate.ReplayVerifiedBlock.Block230

theorem canonical : ReplayCanonicalSupport terms :=
  replayBlockTerms_canonical_upper block root flags _ keys
    EN.Certificate.ReplaySquareRows.Block230.matrixQ_eq
    (fun i j h _ => keys_eq i j h)

end EN.Certificate.ReplayCertifiedSupport.Block230
end

/- EN.Certificate.ReplayCertifiedSupport.Block232 -/
section
namespace EN.Certificate.ReplayCertifiedSupport.Block232



open EN.Certificate.ReplayVerifiedBlock.Block232

theorem canonical : ReplayCanonicalSupport terms :=
  replayBlockTerms_canonical_upper block root flags _ keys
    EN.Certificate.ReplaySquareRows.Block232.matrixQ_eq
    (fun i j h _ => keys_eq i j h)

end EN.Certificate.ReplayCertifiedSupport.Block232

namespace EN.Certificate.ReplayCertifiedSupport.Block235



open EN.Certificate.ReplayVerifiedBlock.Block235

theorem canonical : ReplayCanonicalSupport terms :=
  replayBlockTerms_canonical_upper block root flags _ keys
    EN.Certificate.ReplaySquareRows.Block235.matrixQ_eq
    (fun i j h _ => keys_eq i j h)

end EN.Certificate.ReplayCertifiedSupport.Block235

namespace EN.Certificate.ReplayCertifiedSupport.Block237



open EN.Certificate.ReplayVerifiedBlock.Block237

theorem canonical : ReplayCanonicalSupport terms :=
  replayBlockTerms_canonical_upper block root flags _ keys
    EN.Certificate.ReplaySquareRows.Block237.matrixQ_eq
    (fun i j h _ => keys_eq i j h)

end EN.Certificate.ReplayCertifiedSupport.Block237

namespace EN.Certificate.ReplayCertifiedSupport.Block239



open EN.Certificate.ReplayVerifiedBlock.Block239

theorem canonical : ReplayCanonicalSupport terms :=
  replayBlockTerms_canonical_upper block root flags _ keys
    EN.Certificate.ReplaySquareRows.Block239.matrixQ_eq
    (fun i j h _ => keys_eq i j h)

end EN.Certificate.ReplayCertifiedSupport.Block239
end
