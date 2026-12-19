/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module
public import LeanPool.ErdosNesetril.Certificate.ReplayContributionSupport
public import LeanPool.ErdosNesetril.Certificate.ReplayVerifiedBlock.Block241
public import LeanPool.ErdosNesetril.Certificate.ReplayVerifiedBlock.Block246
public import LeanPool.ErdosNesetril.Certificate.ReplayVerifiedBlock.Block249
public import LeanPool.ErdosNesetril.Certificate.ReplayVerifiedBlock.Block252
public import LeanPool.ErdosNesetril.Certificate.ReplayVerifiedBlock.Block253
public import LeanPool.ErdosNesetril.Certificate.ReplayVerifiedBlock.Block254
public import LeanPool.ErdosNesetril.Certificate.ReplayVerifiedBlock.Block257
public import LeanPool.ErdosNesetril.Certificate.ReplayVerifiedBlock.Block260
public import LeanPool.ErdosNesetril.Certificate.ReplayVerifiedBlock.Block261
public import LeanPool.ErdosNesetril.Certificate.ReplayVerifiedBlock.Block263
public import LeanPool.ErdosNesetril.Certificate.ReplayVerifiedBlock.Block266
public import LeanPool.ErdosNesetril.Certificate.ReplayVerifiedBlock.Block269
public import LeanPool.ErdosNesetril.Certificate.ReplayVerifiedBlock.Block270
public import LeanPool.ErdosNesetril.Certificate.ReplayVerifiedBlock.Block272
public import LeanPool.ErdosNesetril.Certificate.ReplayVerifiedBlock.Block274
public import LeanPool.ErdosNesetril.Certificate.ReplayVerifiedBlock.Block277
public import LeanPool.ErdosNesetril.Certificate.ReplayVerifiedBlock.Block279

/-! Check the canonical support of the coefficient rows for block 240. -/

@[expose] public section

/- EN.Certificate.ReplayCertifiedSupport.Block240 -/
section
namespace EN.Certificate.ReplayCertifiedSupport.Block241



open EN.Certificate.ReplayVerifiedBlock.Block241

theorem canonical : ReplayCanonicalSupport terms :=
  replayBlockTerms_canonical_upper block root flags _ keys
    EN.Certificate.ReplaySquareRows.Block241.matrixQ_eq
    (fun i j h _ => keys_eq i j h)

end EN.Certificate.ReplayCertifiedSupport.Block241

namespace EN.Certificate.ReplayCertifiedSupport.Block246



open EN.Certificate.ReplayVerifiedBlock.Block246

theorem canonical : ReplayCanonicalSupport terms :=
  replayBlockTerms_canonical_upper block root flags _ keys
    EN.Certificate.ReplaySquareRows.Block246.matrixQ_eq
    (fun i j h _ => keys_eq i j h)

end EN.Certificate.ReplayCertifiedSupport.Block246
end

/- EN.Certificate.ReplayCertifiedSupport.Block248 -/
section
namespace EN.Certificate.ReplayCertifiedSupport.Block249



open EN.Certificate.ReplayVerifiedBlock.Block249

theorem canonical : ReplayCanonicalSupport terms :=
  replayBlockTerms_canonical_upper block root flags _ keys
    EN.Certificate.ReplaySquareRows.Block249.matrixQ_eq
    (fun i j h _ => keys_eq i j h)

end EN.Certificate.ReplayCertifiedSupport.Block249

namespace EN.Certificate.ReplayCertifiedSupport.Block252



open EN.Certificate.ReplayVerifiedBlock.Block252

theorem canonical : ReplayCanonicalSupport terms :=
  replayBlockTerms_canonical_upper block root flags _ keys
    EN.Certificate.ReplaySquareRows.Block252.matrixQ_eq
    (fun i j h _ => keys_eq i j h)

end EN.Certificate.ReplayCertifiedSupport.Block252

namespace EN.Certificate.ReplayCertifiedSupport.Block253



open EN.Certificate.ReplayVerifiedBlock.Block253

theorem canonical : ReplayCanonicalSupport terms :=
  replayBlockTerms_canonical_upper block root flags _ keys
    EN.Certificate.ReplaySquareRows.Block253.matrixQ_eq
    (fun i j h _ => keys_eq i j h)

end EN.Certificate.ReplayCertifiedSupport.Block253

namespace EN.Certificate.ReplayCertifiedSupport.Block254



open EN.Certificate.ReplayVerifiedBlock.Block254

theorem canonical : ReplayCanonicalSupport terms :=
  replayBlockTerms_canonical_upper block root flags _ keys
    EN.Certificate.ReplaySquareRows.Block254.matrixQ_eq
    (fun i j h _ => keys_eq i j h)

end EN.Certificate.ReplayCertifiedSupport.Block254
end

/- EN.Certificate.ReplayCertifiedSupport.Block256 -/
section
namespace EN.Certificate.ReplayCertifiedSupport.Block257



open EN.Certificate.ReplayVerifiedBlock.Block257

theorem canonical : ReplayCanonicalSupport terms :=
  replayBlockTerms_canonical_upper block root flags _ keys
    EN.Certificate.ReplaySquareRows.Block257.matrixQ_eq
    (fun i j h _ => keys_eq i j h)

end EN.Certificate.ReplayCertifiedSupport.Block257

namespace EN.Certificate.ReplayCertifiedSupport.Block260



open EN.Certificate.ReplayVerifiedBlock.Block260

theorem canonical : ReplayCanonicalSupport terms :=
  replayBlockTerms_canonical_upper block root flags _ keys
    EN.Certificate.ReplaySquareRows.Block260.matrixQ_eq
    (fun i j h _ => keys_eq i j h)

end EN.Certificate.ReplayCertifiedSupport.Block260

namespace EN.Certificate.ReplayCertifiedSupport.Block261



open EN.Certificate.ReplayVerifiedBlock.Block261

theorem canonical : ReplayCanonicalSupport terms :=
  replayBlockTerms_canonical_upper block root flags _ keys
    EN.Certificate.ReplaySquareRows.Block261.matrixQ_eq
    (fun i j h _ => keys_eq i j h)

end EN.Certificate.ReplayCertifiedSupport.Block261

namespace EN.Certificate.ReplayCertifiedSupport.Block263



open EN.Certificate.ReplayVerifiedBlock.Block263

theorem canonical : ReplayCanonicalSupport terms :=
  replayBlockTerms_canonical_upper block root flags _ keys
    EN.Certificate.ReplaySquareRows.Block263.matrixQ_eq
    (fun i j h _ => keys_eq i j h)

end EN.Certificate.ReplayCertifiedSupport.Block263
end

/- EN.Certificate.ReplayCertifiedSupport.Block264 -/
section
namespace EN.Certificate.ReplayCertifiedSupport.Block266



open EN.Certificate.ReplayVerifiedBlock.Block266

theorem canonical : ReplayCanonicalSupport terms :=
  replayBlockTerms_canonical_upper block root flags _ keys
    EN.Certificate.ReplaySquareRows.Block266.matrixQ_eq
    (fun i j h _ => keys_eq i j h)

end EN.Certificate.ReplayCertifiedSupport.Block266

namespace EN.Certificate.ReplayCertifiedSupport.Block269



open EN.Certificate.ReplayVerifiedBlock.Block269

theorem canonical : ReplayCanonicalSupport terms :=
  replayBlockTerms_canonical_upper block root flags _ keys
    EN.Certificate.ReplaySquareRows.Block269.matrixQ_eq
    (fun i j h _ => keys_eq i j h)

end EN.Certificate.ReplayCertifiedSupport.Block269

namespace EN.Certificate.ReplayCertifiedSupport.Block270



open EN.Certificate.ReplayVerifiedBlock.Block270

theorem canonical : ReplayCanonicalSupport terms :=
  replayBlockTerms_canonical_upper block root flags _ keys
    EN.Certificate.ReplaySquareRows.Block270.matrixQ_eq
    (fun i j h _ => keys_eq i j h)

end EN.Certificate.ReplayCertifiedSupport.Block270
end

/- EN.Certificate.ReplayCertifiedSupport.Block272 -/
section
namespace EN.Certificate.ReplayCertifiedSupport.Block272



open EN.Certificate.ReplayVerifiedBlock.Block272

theorem canonical : ReplayCanonicalSupport terms :=
  replayBlockTerms_canonical_upper block root flags _ keys
    EN.Certificate.ReplaySquareRows.Block272.matrixQ_eq
    (fun i j h _ => keys_eq i j h)

end EN.Certificate.ReplayCertifiedSupport.Block272

namespace EN.Certificate.ReplayCertifiedSupport.Block274



open EN.Certificate.ReplayVerifiedBlock.Block274

theorem canonical : ReplayCanonicalSupport terms :=
  replayBlockTerms_canonical_upper block root flags _ keys
    EN.Certificate.ReplaySquareRows.Block274.matrixQ_eq
    (fun i j h _ => keys_eq i j h)

end EN.Certificate.ReplayCertifiedSupport.Block274

namespace EN.Certificate.ReplayCertifiedSupport.Block277



open EN.Certificate.ReplayVerifiedBlock.Block277

theorem canonical : ReplayCanonicalSupport terms :=
  replayBlockTerms_canonical_upper block root flags _ keys
    EN.Certificate.ReplaySquareRows.Block277.matrixQ_eq
    (fun i j h _ => keys_eq i j h)

end EN.Certificate.ReplayCertifiedSupport.Block277

namespace EN.Certificate.ReplayCertifiedSupport.Block279



open EN.Certificate.ReplayVerifiedBlock.Block279

theorem canonical : ReplayCanonicalSupport terms :=
  replayBlockTerms_canonical_upper block root flags _ keys
    EN.Certificate.ReplaySquareRows.Block279.matrixQ_eq
    (fun i j h _ => keys_eq i j h)

end EN.Certificate.ReplayCertifiedSupport.Block279
end
