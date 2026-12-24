/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module
public import LeanPool.ErdosNesetril.Certificate.ReplayContributionSupport
public import LeanPool.ErdosNesetril.Certificate.ReplayVerifiedBlock.Block160
public import LeanPool.ErdosNesetril.Certificate.ReplayVerifiedBlock.Block163
public import LeanPool.ErdosNesetril.Certificate.ReplayVerifiedBlock.Block164
public import LeanPool.ErdosNesetril.Certificate.ReplayVerifiedBlock.Block166
public import LeanPool.ErdosNesetril.Certificate.ReplayVerifiedBlock.Block173
public import LeanPool.ErdosNesetril.Certificate.ReplayVerifiedBlock.Block174
public import LeanPool.ErdosNesetril.Certificate.ReplayVerifiedBlock.Block180
public import LeanPool.ErdosNesetril.Certificate.ReplayVerifiedBlock.Block181
public import LeanPool.ErdosNesetril.Certificate.ReplayVerifiedBlock.Block182
public import LeanPool.ErdosNesetril.Certificate.ReplayVerifiedBlock.Block183
public import LeanPool.ErdosNesetril.Certificate.ReplayVerifiedBlock.Block189
public import LeanPool.ErdosNesetril.Certificate.ReplayVerifiedBlock.Block190
public import LeanPool.ErdosNesetril.Certificate.ReplayVerifiedBlock.Block191
public import LeanPool.ErdosNesetril.Certificate.ReplayVerifiedBlock.Block192
public import LeanPool.ErdosNesetril.Certificate.ReplayVerifiedBlock.Block194
public import LeanPool.ErdosNesetril.Certificate.ReplayVerifiedBlock.Block196
public import LeanPool.ErdosNesetril.Certificate.ReplayVerifiedBlock.Block198
public import LeanPool.ErdosNesetril.Certificate.ReplayVerifiedBlock.Block199

/-! Check the canonical support of the coefficient rows for block 160. -/

@[expose] public section

/- EN.Certificate.ReplayCertifiedSupport.Block160 -/
section
namespace EN.Certificate.ReplayCertifiedSupport.Block160



open EN.Certificate.ReplayVerifiedBlock.Block160

theorem canonical : ReplayCanonicalSupport terms :=
  replayBlockTerms_canonical_upper block root flags _ keys
    EN.Certificate.ReplaySquareRows.Block160.matrixQ_eq
    (fun i j h _ => keys_eq i j h)

end EN.Certificate.ReplayCertifiedSupport.Block160

namespace EN.Certificate.ReplayCertifiedSupport.Block163



open EN.Certificate.ReplayVerifiedBlock.Block163

theorem canonical : ReplayCanonicalSupport terms :=
  replayBlockTerms_canonical_upper block root flags _ keys
    EN.Certificate.ReplaySquareRows.Block163.matrixQ_eq
    (fun i j h _ => keys_eq i j h)

end EN.Certificate.ReplayCertifiedSupport.Block163

namespace EN.Certificate.ReplayCertifiedSupport.Block164



open EN.Certificate.ReplayVerifiedBlock.Block164

theorem canonical : ReplayCanonicalSupport terms :=
  replayBlockTerms_canonical_upper block root flags _ keys
    EN.Certificate.ReplaySquareRows.Block164.matrixQ_eq
    (fun i j h _ => keys_eq i j h)

end EN.Certificate.ReplayCertifiedSupport.Block164

namespace EN.Certificate.ReplayCertifiedSupport.Block166



open EN.Certificate.ReplayVerifiedBlock.Block166

theorem canonical : ReplayCanonicalSupport terms :=
  replayBlockTerms_canonical_upper block root flags _ keys
    EN.Certificate.ReplaySquareRows.Block166.matrixQ_eq
    (fun i j h _ => keys_eq i j h)

end EN.Certificate.ReplayCertifiedSupport.Block166
end

/- EN.Certificate.ReplayCertifiedSupport.Block168 -/
section
namespace EN.Certificate.ReplayCertifiedSupport.Block173



open EN.Certificate.ReplayVerifiedBlock.Block173

theorem canonical : ReplayCanonicalSupport terms :=
  replayBlockTerms_canonical_upper block root flags _ keys
    EN.Certificate.ReplaySquareRows.Block173.matrixQ_eq
    (fun i j h _ => keys_eq i j h)

end EN.Certificate.ReplayCertifiedSupport.Block173

namespace EN.Certificate.ReplayCertifiedSupport.Block174



open EN.Certificate.ReplayVerifiedBlock.Block174

theorem canonical : ReplayCanonicalSupport terms :=
  replayBlockTerms_canonical_upper block root flags _ keys
    EN.Certificate.ReplaySquareRows.Block174.matrixQ_eq
    (fun i j h _ => keys_eq i j h)

end EN.Certificate.ReplayCertifiedSupport.Block174
end

/- EN.Certificate.ReplayCertifiedSupport.Block176 -/
section
namespace EN.Certificate.ReplayCertifiedSupport.Block180



open EN.Certificate.ReplayVerifiedBlock.Block180

theorem canonical : ReplayCanonicalSupport terms :=
  replayBlockTerms_canonical_upper block root flags _ keys
    EN.Certificate.ReplaySquareRows.Block180.matrixQ_eq
    (fun i j h _ => keys_eq i j h)

end EN.Certificate.ReplayCertifiedSupport.Block180

namespace EN.Certificate.ReplayCertifiedSupport.Block181



open EN.Certificate.ReplayVerifiedBlock.Block181

theorem canonical : ReplayCanonicalSupport terms :=
  replayBlockTerms_canonical_upper block root flags _ keys
    EN.Certificate.ReplaySquareRows.Block181.matrixQ_eq
    (fun i j h _ => keys_eq i j h)

end EN.Certificate.ReplayCertifiedSupport.Block181

namespace EN.Certificate.ReplayCertifiedSupport.Block182



open EN.Certificate.ReplayVerifiedBlock.Block182

theorem canonical : ReplayCanonicalSupport terms :=
  replayBlockTerms_canonical_upper block root flags _ keys
    EN.Certificate.ReplaySquareRows.Block182.matrixQ_eq
    (fun i j h _ => keys_eq i j h)

end EN.Certificate.ReplayCertifiedSupport.Block182

namespace EN.Certificate.ReplayCertifiedSupport.Block183



open EN.Certificate.ReplayVerifiedBlock.Block183

theorem canonical : ReplayCanonicalSupport terms :=
  replayBlockTerms_canonical_upper block root flags _ keys
    EN.Certificate.ReplaySquareRows.Block183.matrixQ_eq
    (fun i j h _ => keys_eq i j h)

end EN.Certificate.ReplayCertifiedSupport.Block183
end

/- EN.Certificate.ReplayCertifiedSupport.Block184 -/
section
namespace EN.Certificate.ReplayCertifiedSupport.Block189



open EN.Certificate.ReplayVerifiedBlock.Block189

theorem canonical : ReplayCanonicalSupport terms :=
  replayBlockTerms_canonical_upper block root flags _ keys
    EN.Certificate.ReplaySquareRows.Block189.matrixQ_eq
    (fun i j h _ => keys_eq i j h)

end EN.Certificate.ReplayCertifiedSupport.Block189

namespace EN.Certificate.ReplayCertifiedSupport.Block190



open EN.Certificate.ReplayVerifiedBlock.Block190

theorem canonical : ReplayCanonicalSupport terms :=
  replayBlockTerms_canonical_upper block root flags _ keys
    EN.Certificate.ReplaySquareRows.Block190.matrixQ_eq
    (fun i j h _ => keys_eq i j h)

end EN.Certificate.ReplayCertifiedSupport.Block190

namespace EN.Certificate.ReplayCertifiedSupport.Block191



open EN.Certificate.ReplayVerifiedBlock.Block191

theorem canonical : ReplayCanonicalSupport terms :=
  replayBlockTerms_canonical_upper block root flags _ keys
    EN.Certificate.ReplaySquareRows.Block191.matrixQ_eq
    (fun i j h _ => keys_eq i j h)

end EN.Certificate.ReplayCertifiedSupport.Block191
end

/- EN.Certificate.ReplayCertifiedSupport.Block192 -/
section
namespace EN.Certificate.ReplayCertifiedSupport.Block192



open EN.Certificate.ReplayVerifiedBlock.Block192

theorem canonical : ReplayCanonicalSupport terms :=
  replayBlockTerms_canonical_upper block root flags _ keys
    EN.Certificate.ReplaySquareRows.Block192.matrixQ_eq
    (fun i j h _ => keys_eq i j h)

end EN.Certificate.ReplayCertifiedSupport.Block192

namespace EN.Certificate.ReplayCertifiedSupport.Block194



open EN.Certificate.ReplayVerifiedBlock.Block194

theorem canonical : ReplayCanonicalSupport terms :=
  replayBlockTerms_canonical_upper block root flags _ keys
    EN.Certificate.ReplaySquareRows.Block194.matrixQ_eq
    (fun i j h _ => keys_eq i j h)

end EN.Certificate.ReplayCertifiedSupport.Block194

namespace EN.Certificate.ReplayCertifiedSupport.Block196



open EN.Certificate.ReplayVerifiedBlock.Block196

theorem canonical : ReplayCanonicalSupport terms :=
  replayBlockTerms_canonical_upper block root flags _ keys
    EN.Certificate.ReplaySquareRows.Block196.matrixQ_eq
    (fun i j h _ => keys_eq i j h)

end EN.Certificate.ReplayCertifiedSupport.Block196

namespace EN.Certificate.ReplayCertifiedSupport.Block198



open EN.Certificate.ReplayVerifiedBlock.Block198

theorem canonical : ReplayCanonicalSupport terms :=
  replayBlockTerms_canonical_upper block root flags _ keys
    EN.Certificate.ReplaySquareRows.Block198.matrixQ_eq
    (fun i j h _ => keys_eq i j h)

end EN.Certificate.ReplayCertifiedSupport.Block198

namespace EN.Certificate.ReplayCertifiedSupport.Block199



open EN.Certificate.ReplayVerifiedBlock.Block199

theorem canonical : ReplayCanonicalSupport terms :=
  replayBlockTerms_canonical_upper block root flags _ keys
    EN.Certificate.ReplaySquareRows.Block199.matrixQ_eq
    (fun i j h _ => keys_eq i j h)

end EN.Certificate.ReplayCertifiedSupport.Block199
end
