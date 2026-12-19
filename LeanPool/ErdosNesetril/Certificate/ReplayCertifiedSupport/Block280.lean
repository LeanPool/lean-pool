/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module
public import LeanPool.ErdosNesetril.Certificate.ReplayContributionSupport
public import LeanPool.ErdosNesetril.Certificate.ReplayVerifiedBlock.Block281
public import LeanPool.ErdosNesetril.Certificate.ReplayVerifiedBlock.Block283
public import LeanPool.ErdosNesetril.Certificate.ReplayVerifiedBlock.Block286
public import LeanPool.ErdosNesetril.Certificate.ReplayVerifiedBlock.Block288
public import LeanPool.ErdosNesetril.Certificate.ReplayVerifiedBlock.Block290
public import LeanPool.ErdosNesetril.Certificate.ReplayVerifiedBlock.Block292
public import LeanPool.ErdosNesetril.Certificate.ReplayVerifiedBlock.Block294
public import LeanPool.ErdosNesetril.Certificate.ReplayVerifiedBlock.Block295
public import LeanPool.ErdosNesetril.Certificate.ReplayVerifiedBlock.Block296
public import LeanPool.ErdosNesetril.Certificate.ReplayVerifiedBlock.Block297
public import LeanPool.ErdosNesetril.Certificate.ReplayVerifiedBlock.Block298
public import LeanPool.ErdosNesetril.Certificate.ReplayVerifiedBlock.Block299
public import LeanPool.ErdosNesetril.Certificate.ReplayVerifiedBlock.Block300
public import LeanPool.ErdosNesetril.Certificate.ReplayVerifiedBlock.Block301
public import LeanPool.ErdosNesetril.Certificate.ReplayVerifiedBlock.Block302
public import LeanPool.ErdosNesetril.Certificate.ReplayVerifiedBlock.Block303
public import LeanPool.ErdosNesetril.Certificate.ReplayVerifiedBlock.Block304
public import LeanPool.ErdosNesetril.Certificate.ReplayVerifiedBlock.Block305
public import LeanPool.ErdosNesetril.Certificate.ReplayVerifiedBlock.Block306
public import LeanPool.ErdosNesetril.Certificate.ReplayVerifiedBlock.Block307
public import LeanPool.ErdosNesetril.Certificate.ReplayVerifiedBlock.Block308
public import LeanPool.ErdosNesetril.Certificate.ReplayVerifiedBlock.Block309
public import LeanPool.ErdosNesetril.Certificate.ReplayVerifiedBlock.Block310
public import LeanPool.ErdosNesetril.Certificate.ReplayVerifiedBlock.Block311
public import LeanPool.ErdosNesetril.Certificate.ReplayVerifiedBlock.Block312
public import LeanPool.ErdosNesetril.Certificate.ReplayVerifiedBlock.Block313
public import LeanPool.ErdosNesetril.Certificate.ReplayVerifiedBlock.Block314
public import LeanPool.ErdosNesetril.Certificate.ReplayVerifiedBlock.Block315
public import LeanPool.ErdosNesetril.Certificate.ReplayVerifiedBlock.Block316
public import LeanPool.ErdosNesetril.Certificate.ReplayVerifiedBlock.Block317
public import LeanPool.ErdosNesetril.Certificate.ReplayVerifiedBlock.Block318
public import LeanPool.ErdosNesetril.Certificate.ReplayVerifiedBlock.Block319

/-! Check the canonical support of the coefficient rows for block 280. -/

@[expose] public section

/- EN.Certificate.ReplayCertifiedSupport.Block280 -/
section
namespace EN.Certificate.ReplayCertifiedSupport.Block281



open EN.Certificate.ReplayVerifiedBlock.Block281

theorem canonical : ReplayCanonicalSupport terms :=
  replayBlockTerms_canonical_upper block root flags _ keys
    EN.Certificate.ReplaySquareRows.Block281.matrixQ_eq
    (fun i j h _ => keys_eq i j h)

end EN.Certificate.ReplayCertifiedSupport.Block281

namespace EN.Certificate.ReplayCertifiedSupport.Block283



open EN.Certificate.ReplayVerifiedBlock.Block283

theorem canonical : ReplayCanonicalSupport terms :=
  replayBlockTerms_canonical_upper block root flags _ keys
    EN.Certificate.ReplaySquareRows.Block283.matrixQ_eq
    (fun i j h _ => keys_eq i j h)

end EN.Certificate.ReplayCertifiedSupport.Block283

namespace EN.Certificate.ReplayCertifiedSupport.Block286



open EN.Certificate.ReplayVerifiedBlock.Block286

theorem canonical : ReplayCanonicalSupport terms :=
  replayBlockTerms_canonical_upper block root flags _ keys
    EN.Certificate.ReplaySquareRows.Block286.matrixQ_eq
    (fun i j h _ => keys_eq i j h)

end EN.Certificate.ReplayCertifiedSupport.Block286
end

/- EN.Certificate.ReplayCertifiedSupport.Block288 -/
section
namespace EN.Certificate.ReplayCertifiedSupport.Block288



open EN.Certificate.ReplayVerifiedBlock.Block288

theorem canonical : ReplayCanonicalSupport terms :=
  replayBlockTerms_canonical_upper block root flags _ keys
    EN.Certificate.ReplaySquareRows.Block288.matrixQ_eq
    (fun i j h _ => keys_eq i j h)

end EN.Certificate.ReplayCertifiedSupport.Block288

namespace EN.Certificate.ReplayCertifiedSupport.Block290



open EN.Certificate.ReplayVerifiedBlock.Block290

theorem canonical : ReplayCanonicalSupport terms :=
  replayBlockTerms_canonical_upper block root flags _ keys
    EN.Certificate.ReplaySquareRows.Block290.matrixQ_eq
    (fun i j h _ => keys_eq i j h)

end EN.Certificate.ReplayCertifiedSupport.Block290

namespace EN.Certificate.ReplayCertifiedSupport.Block292



open EN.Certificate.ReplayVerifiedBlock.Block292

theorem canonical : ReplayCanonicalSupport terms :=
  replayBlockTerms_canonical_upper block root flags _ keys
    EN.Certificate.ReplaySquareRows.Block292.matrixQ_eq
    (fun i j h _ => keys_eq i j h)

end EN.Certificate.ReplayCertifiedSupport.Block292

namespace EN.Certificate.ReplayCertifiedSupport.Block294



open EN.Certificate.ReplayVerifiedBlock.Block294

theorem canonical : ReplayCanonicalSupport terms :=
  replayBlockTerms_canonical_upper block root flags _ keys
    EN.Certificate.ReplaySquareRows.Block294.matrixQ_eq
    (fun i j h _ => keys_eq i j h)

end EN.Certificate.ReplayCertifiedSupport.Block294

namespace EN.Certificate.ReplayCertifiedSupport.Block295



open EN.Certificate.ReplayVerifiedBlock.Block295

theorem canonical : ReplayCanonicalSupport terms :=
  replayBlockTerms_canonical_upper block root flags _ keys
    EN.Certificate.ReplaySquareRows.Block295.matrixQ_eq
    (fun i j h _ => keys_eq i j h)

end EN.Certificate.ReplayCertifiedSupport.Block295
end

/- EN.Certificate.ReplayCertifiedSupport.Block296 -/
section
namespace EN.Certificate.ReplayCertifiedSupport.Block296



open EN.Certificate.ReplayVerifiedBlock.Block296

theorem canonical : ReplayCanonicalSupport terms :=
  replayBlockTerms_canonical_upper block root flags _ keys
    EN.Certificate.ReplaySquareRows.Block296.matrixQ_eq
    (fun i j h _ => keys_eq i j h)

end EN.Certificate.ReplayCertifiedSupport.Block296

namespace EN.Certificate.ReplayCertifiedSupport.Block297



open EN.Certificate.ReplayVerifiedBlock.Block297

theorem canonical : ReplayCanonicalSupport terms :=
  replayBlockTerms_canonical_upper block root flags _ keys
    EN.Certificate.ReplaySquareRows.Block297.matrixQ_eq
    (fun i j h _ => keys_eq i j h)

end EN.Certificate.ReplayCertifiedSupport.Block297

namespace EN.Certificate.ReplayCertifiedSupport.Block298



open EN.Certificate.ReplayVerifiedBlock.Block298

theorem canonical : ReplayCanonicalSupport terms :=
  replayBlockTerms_canonical_upper block root flags _ keys
    EN.Certificate.ReplaySquareRows.Block298.matrixQ_eq
    (fun i j h _ => keys_eq i j h)

end EN.Certificate.ReplayCertifiedSupport.Block298

namespace EN.Certificate.ReplayCertifiedSupport.Block299



open EN.Certificate.ReplayVerifiedBlock.Block299

theorem canonical : ReplayCanonicalSupport terms :=
  replayBlockTerms_canonical_upper block root flags _ keys
    EN.Certificate.ReplaySquareRows.Block299.matrixQ_eq
    (fun i j h _ => keys_eq i j h)

end EN.Certificate.ReplayCertifiedSupport.Block299

namespace EN.Certificate.ReplayCertifiedSupport.Block300



open EN.Certificate.ReplayVerifiedBlock.Block300

theorem canonical : ReplayCanonicalSupport terms :=
  replayBlockTerms_canonical_either block root flags _ keys
    EN.Certificate.ReplaySquareRows.Block300.matrixQ_eq
    (fun i j h _ => keys_eq i j h)

end EN.Certificate.ReplayCertifiedSupport.Block300

namespace EN.Certificate.ReplayCertifiedSupport.Block301



open EN.Certificate.ReplayVerifiedBlock.Block301

theorem canonical : ReplayCanonicalSupport terms :=
  replayBlockTerms_canonical_upper block root flags _ keys
    EN.Certificate.ReplaySquareRows.Block301.matrixQ_eq
    (fun i j h _ => keys_eq i j h)

end EN.Certificate.ReplayCertifiedSupport.Block301

namespace EN.Certificate.ReplayCertifiedSupport.Block302



open EN.Certificate.ReplayVerifiedBlock.Block302

theorem canonical : ReplayCanonicalSupport terms :=
  replayBlockTerms_canonical_upper block root flags _ keys
    EN.Certificate.ReplaySquareRows.Block302.matrixQ_eq
    (fun i j h _ => keys_eq i j h)

end EN.Certificate.ReplayCertifiedSupport.Block302

namespace EN.Certificate.ReplayCertifiedSupport.Block303



open EN.Certificate.ReplayVerifiedBlock.Block303

theorem canonical : ReplayCanonicalSupport terms :=
  replayBlockTerms_canonical_upper block root flags _ keys
    EN.Certificate.ReplaySquareRows.Block303.matrixQ_eq
    (fun i j h _ => keys_eq i j h)

end EN.Certificate.ReplayCertifiedSupport.Block303
end

/- EN.Certificate.ReplayCertifiedSupport.Block304 -/
section
namespace EN.Certificate.ReplayCertifiedSupport.Block304



open EN.Certificate.ReplayVerifiedBlock.Block304

theorem canonical : ReplayCanonicalSupport terms :=
  replayBlockTerms_canonical_upper block root flags _ keys
    EN.Certificate.ReplaySquareRows.Block304.matrixQ_eq
    (fun i j h _ => keys_eq i j h)

end EN.Certificate.ReplayCertifiedSupport.Block304

namespace EN.Certificate.ReplayCertifiedSupport.Block305



open EN.Certificate.ReplayVerifiedBlock.Block305

theorem canonical : ReplayCanonicalSupport terms :=
  replayBlockTerms_canonical_upper block root flags _ keys
    EN.Certificate.ReplaySquareRows.Block305.matrixQ_eq
    (fun i j h _ => keys_eq i j h)

end EN.Certificate.ReplayCertifiedSupport.Block305

namespace EN.Certificate.ReplayCertifiedSupport.Block306



open EN.Certificate.ReplayVerifiedBlock.Block306

theorem canonical : ReplayCanonicalSupport terms :=
  replayBlockTerms_canonical_upper block root flags _ keys
    EN.Certificate.ReplaySquareRows.Block306.matrixQ_eq
    (fun i j h _ => keys_eq i j h)

end EN.Certificate.ReplayCertifiedSupport.Block306

namespace EN.Certificate.ReplayCertifiedSupport.Block307



open EN.Certificate.ReplayVerifiedBlock.Block307

theorem canonical : ReplayCanonicalSupport terms :=
  replayBlockTerms_canonical_upper block root flags _ keys
    EN.Certificate.ReplaySquareRows.Block307.matrixQ_eq
    (fun i j h _ => keys_eq i j h)

end EN.Certificate.ReplayCertifiedSupport.Block307

namespace EN.Certificate.ReplayCertifiedSupport.Block308



open EN.Certificate.ReplayVerifiedBlock.Block308

theorem canonical : ReplayCanonicalSupport terms :=
  replayBlockTerms_canonical_upper block root flags _ keys
    EN.Certificate.ReplaySquareRows.Block308.matrixQ_eq
    (fun i j h _ => keys_eq i j h)

end EN.Certificate.ReplayCertifiedSupport.Block308

namespace EN.Certificate.ReplayCertifiedSupport.Block309



open EN.Certificate.ReplayVerifiedBlock.Block309

theorem canonical : ReplayCanonicalSupport terms :=
  replayBlockTerms_canonical_upper block root flags _ keys
    EN.Certificate.ReplaySquareRows.Block309.matrixQ_eq
    (fun i j h _ => keys_eq i j h)

end EN.Certificate.ReplayCertifiedSupport.Block309

namespace EN.Certificate.ReplayCertifiedSupport.Block310



open EN.Certificate.ReplayVerifiedBlock.Block310

theorem canonical : ReplayCanonicalSupport terms :=
  replayBlockTerms_canonical_upper block root flags _ keys
    EN.Certificate.ReplaySquareRows.Block310.matrixQ_eq
    (fun i j h _ => keys_eq i j h)

end EN.Certificate.ReplayCertifiedSupport.Block310

namespace EN.Certificate.ReplayCertifiedSupport.Block311



open EN.Certificate.ReplayVerifiedBlock.Block311

theorem canonical : ReplayCanonicalSupport terms :=
  replayBlockTerms_canonical_upper block root flags _ keys
    EN.Certificate.ReplaySquareRows.Block311.matrixQ_eq
    (fun i j h _ => keys_eq i j h)

end EN.Certificate.ReplayCertifiedSupport.Block311
end

/- EN.Certificate.ReplayCertifiedSupport.Block312 -/
section
namespace EN.Certificate.ReplayCertifiedSupport.Block312



open EN.Certificate.ReplayVerifiedBlock.Block312

theorem canonical : ReplayCanonicalSupport terms :=
  replayBlockTerms_canonical_upper block root flags _ keys
    EN.Certificate.ReplaySquareRows.Block312.matrixQ_eq
    (fun i j h _ => keys_eq i j h)

end EN.Certificate.ReplayCertifiedSupport.Block312

namespace EN.Certificate.ReplayCertifiedSupport.Block313



open EN.Certificate.ReplayVerifiedBlock.Block313

theorem canonical : ReplayCanonicalSupport terms :=
  replayBlockTerms_canonical_either block root flags _ keys
    EN.Certificate.ReplaySquareRows.Block313.matrixQ_eq
    (fun i j h _ => keys_eq i j h)

end EN.Certificate.ReplayCertifiedSupport.Block313

namespace EN.Certificate.ReplayCertifiedSupport.Block314



open EN.Certificate.ReplayVerifiedBlock.Block314

theorem canonical : ReplayCanonicalSupport terms :=
  replayBlockTerms_canonical_upper block root flags _ keys
    EN.Certificate.ReplaySquareRows.Block314.matrixQ_eq
    (fun i j h _ => keys_eq i j h)

end EN.Certificate.ReplayCertifiedSupport.Block314

namespace EN.Certificate.ReplayCertifiedSupport.Block315



open EN.Certificate.ReplayVerifiedBlock.Block315

theorem canonical : ReplayCanonicalSupport terms :=
  replayBlockTerms_canonical_upper block root flags _ keys
    EN.Certificate.ReplaySquareRows.Block315.matrixQ_eq
    (fun i j h _ => keys_eq i j h)

end EN.Certificate.ReplayCertifiedSupport.Block315

namespace EN.Certificate.ReplayCertifiedSupport.Block316



open EN.Certificate.ReplayVerifiedBlock.Block316

theorem canonical : ReplayCanonicalSupport terms :=
  replayBlockTerms_canonical_either block root flags _ keys
    EN.Certificate.ReplaySquareRows.Block316.matrixQ_eq
    (fun i j h _ => keys_eq i j h)

end EN.Certificate.ReplayCertifiedSupport.Block316

namespace EN.Certificate.ReplayCertifiedSupport.Block317



open EN.Certificate.ReplayVerifiedBlock.Block317

theorem canonical : ReplayCanonicalSupport terms :=
  replayBlockTerms_canonical_upper block root flags _ keys
    EN.Certificate.ReplaySquareRows.Block317.matrixQ_eq
    (fun i j h _ => keys_eq i j h)

end EN.Certificate.ReplayCertifiedSupport.Block317

namespace EN.Certificate.ReplayCertifiedSupport.Block318



open EN.Certificate.ReplayVerifiedBlock.Block318

theorem canonical : ReplayCanonicalSupport terms :=
  replayBlockTerms_canonical_upper block root flags _ keys
    EN.Certificate.ReplaySquareRows.Block318.matrixQ_eq
    (fun i j h _ => keys_eq i j h)

end EN.Certificate.ReplayCertifiedSupport.Block318

namespace EN.Certificate.ReplayCertifiedSupport.Block319



open EN.Certificate.ReplayVerifiedBlock.Block319

theorem canonical : ReplayCanonicalSupport terms :=
  replayBlockTerms_canonical_upper block root flags _ keys
    EN.Certificate.ReplaySquareRows.Block319.matrixQ_eq
    (fun i j h _ => keys_eq i j h)

end EN.Certificate.ReplayCertifiedSupport.Block319
end
