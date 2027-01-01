/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module
public import LeanPool.ErdosNesetril.Certificate.ReplayContributionSupport
public import LeanPool.ErdosNesetril.Certificate.ReplayVerifiedBlock.Block040
public import LeanPool.ErdosNesetril.Certificate.ReplayVerifiedBlock.Block041
public import LeanPool.ErdosNesetril.Certificate.ReplayVerifiedBlock.Block051
public import LeanPool.ErdosNesetril.Certificate.ReplayVerifiedBlock.Block052
public import LeanPool.ErdosNesetril.Certificate.ReplayVerifiedBlock.Block053
public import LeanPool.ErdosNesetril.Certificate.ReplayVerifiedBlock.Block054
public import LeanPool.ErdosNesetril.Certificate.ReplayVerifiedBlock.Block055
public import LeanPool.ErdosNesetril.Certificate.ReplayVerifiedBlock.Block056
public import LeanPool.ErdosNesetril.Certificate.ReplayVerifiedBlock.Block057
public import LeanPool.ErdosNesetril.Certificate.ReplayVerifiedBlock.Block058
public import LeanPool.ErdosNesetril.Certificate.ReplayVerifiedBlock.Block059
public import LeanPool.ErdosNesetril.Certificate.ReplayVerifiedBlock.Block063
public import LeanPool.ErdosNesetril.Certificate.ReplayVerifiedBlock.Block070
public import LeanPool.ErdosNesetril.Certificate.ReplayVerifiedBlock.Block071
public import LeanPool.ErdosNesetril.Certificate.ReplayVerifiedBlock.Block072
public import LeanPool.ErdosNesetril.Certificate.ReplayVerifiedBlock.Block073
public import LeanPool.ErdosNesetril.Certificate.ReplayVerifiedBlock.Block074
public import LeanPool.ErdosNesetril.Certificate.ReplayVerifiedBlock.Block075
public import LeanPool.ErdosNesetril.Certificate.ReplayVerifiedBlock.Block076
public import LeanPool.ErdosNesetril.Certificate.ReplayVerifiedBlock.Block077

/-! Check the canonical support of the coefficient rows for block 40. -/

@[expose] public section

/- EN.Certificate.ReplayCertifiedSupport.Block040 -/
section
namespace EN.Certificate.ReplayCertifiedSupport.Block040



open EN.Certificate.ReplayVerifiedBlock.Block040

theorem canonical : ReplayCanonicalSupport terms :=
  replayBlockTerms_canonical_upper block root flags _ keys
    EN.Certificate.ReplaySquareRows.Block040.matrixQ_eq
    (fun i j h _ => keys_eq i j h)

end EN.Certificate.ReplayCertifiedSupport.Block040

namespace EN.Certificate.ReplayCertifiedSupport.Block041



open EN.Certificate.ReplayVerifiedBlock.Block041

theorem canonical : ReplayCanonicalSupport terms :=
  replayBlockTerms_canonical_upper block root flags _ keys
    EN.Certificate.ReplaySquareRows.Block041.matrixQ_eq
    (fun i j h _ => keys_eq i j h)

end EN.Certificate.ReplayCertifiedSupport.Block041
end

/- EN.Certificate.ReplayCertifiedSupport.Block048 -/
section
namespace EN.Certificate.ReplayCertifiedSupport.Block051



open EN.Certificate.ReplayVerifiedBlock.Block051

theorem canonical : ReplayCanonicalSupport terms :=
  replayBlockTerms_canonical_upper block root flags _ keys
    EN.Certificate.ReplaySquareRows.Block051.matrixQ_eq
    (fun i j h _ => keys_eq i j h)

end EN.Certificate.ReplayCertifiedSupport.Block051

namespace EN.Certificate.ReplayCertifiedSupport.Block052



open EN.Certificate.ReplayVerifiedBlock.Block052

theorem canonical : ReplayCanonicalSupport terms :=
  replayBlockTerms_canonical_upper block root flags _ keys
    EN.Certificate.ReplaySquareRows.Block052.matrixQ_eq
    (fun i j h _ => keys_eq i j h)

end EN.Certificate.ReplayCertifiedSupport.Block052

namespace EN.Certificate.ReplayCertifiedSupport.Block053



open EN.Certificate.ReplayVerifiedBlock.Block053

theorem canonical : ReplayCanonicalSupport terms :=
  replayBlockTerms_canonical_upper block root flags _ keys
    EN.Certificate.ReplaySquareRows.Block053.matrixQ_eq
    (fun i j h _ => keys_eq i j h)

end EN.Certificate.ReplayCertifiedSupport.Block053

namespace EN.Certificate.ReplayCertifiedSupport.Block054



open EN.Certificate.ReplayVerifiedBlock.Block054

theorem canonical : ReplayCanonicalSupport terms :=
  replayBlockTerms_canonical_upper block root flags _ keys
    EN.Certificate.ReplaySquareRows.Block054.matrixQ_eq
    (fun i j h _ => keys_eq i j h)

end EN.Certificate.ReplayCertifiedSupport.Block054

namespace EN.Certificate.ReplayCertifiedSupport.Block055



open EN.Certificate.ReplayVerifiedBlock.Block055

theorem canonical : ReplayCanonicalSupport terms :=
  replayBlockTerms_canonical_upper block root flags _ keys
    EN.Certificate.ReplaySquareRows.Block055.matrixQ_eq
    (fun i j h _ => keys_eq i j h)

end EN.Certificate.ReplayCertifiedSupport.Block055
end

/- EN.Certificate.ReplayCertifiedSupport.Block056 -/
section
namespace EN.Certificate.ReplayCertifiedSupport.Block056



open EN.Certificate.ReplayVerifiedBlock.Block056

theorem canonical : ReplayCanonicalSupport terms :=
  replayBlockTerms_canonical_upper block root flags _ keys
    EN.Certificate.ReplaySquareRows.Block056.matrixQ_eq
    (fun i j h _ => keys_eq i j h)

end EN.Certificate.ReplayCertifiedSupport.Block056

namespace EN.Certificate.ReplayCertifiedSupport.Block057



open EN.Certificate.ReplayVerifiedBlock.Block057

theorem canonical : ReplayCanonicalSupport terms :=
  replayBlockTerms_canonical_upper block root flags _ keys
    EN.Certificate.ReplaySquareRows.Block057.matrixQ_eq
    (fun i j h _ => keys_eq i j h)

end EN.Certificate.ReplayCertifiedSupport.Block057

namespace EN.Certificate.ReplayCertifiedSupport.Block058



open EN.Certificate.ReplayVerifiedBlock.Block058

theorem canonical : ReplayCanonicalSupport terms :=
  replayBlockTerms_canonical_upper block root flags _ keys
    EN.Certificate.ReplaySquareRows.Block058.matrixQ_eq
    (fun i j h _ => keys_eq i j h)

end EN.Certificate.ReplayCertifiedSupport.Block058

namespace EN.Certificate.ReplayCertifiedSupport.Block059



open EN.Certificate.ReplayVerifiedBlock.Block059

theorem canonical : ReplayCanonicalSupport terms :=
  replayBlockTerms_canonical_upper block root flags _ keys
    EN.Certificate.ReplaySquareRows.Block059.matrixQ_eq
    (fun i j h _ => keys_eq i j h)

end EN.Certificate.ReplayCertifiedSupport.Block059

namespace EN.Certificate.ReplayCertifiedSupport.Block063



open EN.Certificate.ReplayVerifiedBlock.Block063

theorem canonical : ReplayCanonicalSupport terms :=
  replayBlockTerms_canonical_upper block root flags _ keys
    EN.Certificate.ReplaySquareRows.Block063.matrixQ_eq
    (fun i j h _ => keys_eq i j h)

end EN.Certificate.ReplayCertifiedSupport.Block063
end

/- EN.Certificate.ReplayCertifiedSupport.Block064 -/
section
namespace EN.Certificate.ReplayCertifiedSupport.Block070



open EN.Certificate.ReplayVerifiedBlock.Block070

theorem canonical : ReplayCanonicalSupport terms :=
  replayBlockTerms_canonical_upper block root flags _ keys
    EN.Certificate.ReplaySquareRows.Block070.matrixQ_eq
    (fun i j h _ => keys_eq i j h)

end EN.Certificate.ReplayCertifiedSupport.Block070

namespace EN.Certificate.ReplayCertifiedSupport.Block071



open EN.Certificate.ReplayVerifiedBlock.Block071

theorem canonical : ReplayCanonicalSupport terms :=
  replayBlockTerms_canonical_upper block root flags _ keys
    EN.Certificate.ReplaySquareRows.Block071.matrixQ_eq
    (fun i j h _ => keys_eq i j h)

end EN.Certificate.ReplayCertifiedSupport.Block071
end

/- EN.Certificate.ReplayCertifiedSupport.Block072 -/
section
namespace EN.Certificate.ReplayCertifiedSupport.Block072



open EN.Certificate.ReplayVerifiedBlock.Block072

theorem canonical : ReplayCanonicalSupport terms :=
  replayBlockTerms_canonical_upper block root flags _ keys
    EN.Certificate.ReplaySquareRows.Block072.matrixQ_eq
    (fun i j h _ => keys_eq i j h)

end EN.Certificate.ReplayCertifiedSupport.Block072

namespace EN.Certificate.ReplayCertifiedSupport.Block073



open EN.Certificate.ReplayVerifiedBlock.Block073

theorem canonical : ReplayCanonicalSupport terms :=
  replayBlockTerms_canonical_upper block root flags _ keys
    EN.Certificate.ReplaySquareRows.Block073.matrixQ_eq
    (fun i j h _ => keys_eq i j h)

end EN.Certificate.ReplayCertifiedSupport.Block073

namespace EN.Certificate.ReplayCertifiedSupport.Block074



open EN.Certificate.ReplayVerifiedBlock.Block074

theorem canonical : ReplayCanonicalSupport terms :=
  replayBlockTerms_canonical_upper block root flags _ keys
    EN.Certificate.ReplaySquareRows.Block074.matrixQ_eq
    (fun i j h _ => keys_eq i j h)

end EN.Certificate.ReplayCertifiedSupport.Block074

namespace EN.Certificate.ReplayCertifiedSupport.Block075



open EN.Certificate.ReplayVerifiedBlock.Block075

theorem canonical : ReplayCanonicalSupport terms :=
  replayBlockTerms_canonical_upper block root flags _ keys
    EN.Certificate.ReplaySquareRows.Block075.matrixQ_eq
    (fun i j h _ => keys_eq i j h)

end EN.Certificate.ReplayCertifiedSupport.Block075

namespace EN.Certificate.ReplayCertifiedSupport.Block076



open EN.Certificate.ReplayVerifiedBlock.Block076

theorem canonical : ReplayCanonicalSupport terms :=
  replayBlockTerms_canonical_upper block root flags _ keys
    EN.Certificate.ReplaySquareRows.Block076.matrixQ_eq
    (fun i j h _ => keys_eq i j h)

end EN.Certificate.ReplayCertifiedSupport.Block076

namespace EN.Certificate.ReplayCertifiedSupport.Block077



open EN.Certificate.ReplayVerifiedBlock.Block077

theorem canonical : ReplayCanonicalSupport terms :=
  replayBlockTerms_canonical_upper block root flags _ keys
    EN.Certificate.ReplaySquareRows.Block077.matrixQ_eq
    (fun i j h _ => keys_eq i j h)

end EN.Certificate.ReplayCertifiedSupport.Block077
end
