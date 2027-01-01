/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module
public import LeanPool.ErdosNesetril.Certificate.ReplayContributionSupport
public import LeanPool.ErdosNesetril.Certificate.ReplayVerifiedBlock.Block081
public import LeanPool.ErdosNesetril.Certificate.ReplayVerifiedBlock.Block088
public import LeanPool.ErdosNesetril.Certificate.ReplayVerifiedBlock.Block089
public import LeanPool.ErdosNesetril.Certificate.ReplayVerifiedBlock.Block090
public import LeanPool.ErdosNesetril.Certificate.ReplayVerifiedBlock.Block091
public import LeanPool.ErdosNesetril.Certificate.ReplayVerifiedBlock.Block092
public import LeanPool.ErdosNesetril.Certificate.ReplayVerifiedBlock.Block093
public import LeanPool.ErdosNesetril.Certificate.ReplayVerifiedBlock.Block094
public import LeanPool.ErdosNesetril.Certificate.ReplayVerifiedBlock.Block095
public import LeanPool.ErdosNesetril.Certificate.ReplayVerifiedBlock.Block096
public import LeanPool.ErdosNesetril.Certificate.ReplayVerifiedBlock.Block097
public import LeanPool.ErdosNesetril.Certificate.ReplayVerifiedBlock.Block098
public import LeanPool.ErdosNesetril.Certificate.ReplayVerifiedBlock.Block099
public import LeanPool.ErdosNesetril.Certificate.ReplayVerifiedBlock.Block100
public import LeanPool.ErdosNesetril.Certificate.ReplayVerifiedBlock.Block101
public import LeanPool.ErdosNesetril.Certificate.ReplayVerifiedBlock.Block102
public import LeanPool.ErdosNesetril.Certificate.ReplayVerifiedBlock.Block103
public import LeanPool.ErdosNesetril.Certificate.ReplayVerifiedBlock.Block104
public import LeanPool.ErdosNesetril.Certificate.ReplayVerifiedBlock.Block105
public import LeanPool.ErdosNesetril.Certificate.ReplayVerifiedBlock.Block106
public import LeanPool.ErdosNesetril.Certificate.ReplayVerifiedBlock.Block107
public import LeanPool.ErdosNesetril.Certificate.ReplayVerifiedBlock.Block108
public import LeanPool.ErdosNesetril.Certificate.ReplayVerifiedBlock.Block109
public import LeanPool.ErdosNesetril.Certificate.ReplayVerifiedBlock.Block110
public import LeanPool.ErdosNesetril.Certificate.ReplayVerifiedBlock.Block111
public import LeanPool.ErdosNesetril.Certificate.ReplayVerifiedBlock.Block115

/-! Check the canonical support of the coefficient rows for block 80. -/

@[expose] public section

/- EN.Certificate.ReplayCertifiedSupport.Block080 -/
section
namespace EN.Certificate.ReplayCertifiedSupport.Block081



open EN.Certificate.ReplayVerifiedBlock.Block081

theorem canonical : ReplayCanonicalSupport terms :=
  replayBlockTerms_canonical_upper block root flags _ keys
    EN.Certificate.ReplaySquareRows.Block081.matrixQ_eq
    (fun i j h _ => keys_eq i j h)

end EN.Certificate.ReplayCertifiedSupport.Block081
end

/- EN.Certificate.ReplayCertifiedSupport.Block088 -/
section
namespace EN.Certificate.ReplayCertifiedSupport.Block088



open EN.Certificate.ReplayVerifiedBlock.Block088

theorem canonical : ReplayCanonicalSupport terms :=
  replayBlockTerms_canonical_upper block root flags _ keys
    EN.Certificate.ReplaySquareRows.Block088.matrixQ_eq
    (fun i j h _ => keys_eq i j h)

end EN.Certificate.ReplayCertifiedSupport.Block088

namespace EN.Certificate.ReplayCertifiedSupport.Block089



open EN.Certificate.ReplayVerifiedBlock.Block089

theorem canonical : ReplayCanonicalSupport terms :=
  replayBlockTerms_canonical_upper block root flags _ keys
    EN.Certificate.ReplaySquareRows.Block089.matrixQ_eq
    (fun i j h _ => keys_eq i j h)

end EN.Certificate.ReplayCertifiedSupport.Block089

namespace EN.Certificate.ReplayCertifiedSupport.Block090



open EN.Certificate.ReplayVerifiedBlock.Block090

theorem canonical : ReplayCanonicalSupport terms :=
  replayBlockTerms_canonical_upper block root flags _ keys
    EN.Certificate.ReplaySquareRows.Block090.matrixQ_eq
    (fun i j h _ => keys_eq i j h)

end EN.Certificate.ReplayCertifiedSupport.Block090

namespace EN.Certificate.ReplayCertifiedSupport.Block091



open EN.Certificate.ReplayVerifiedBlock.Block091

theorem canonical : ReplayCanonicalSupport terms :=
  replayBlockTerms_canonical_upper block root flags _ keys
    EN.Certificate.ReplaySquareRows.Block091.matrixQ_eq
    (fun i j h _ => keys_eq i j h)

end EN.Certificate.ReplayCertifiedSupport.Block091

namespace EN.Certificate.ReplayCertifiedSupport.Block092



open EN.Certificate.ReplayVerifiedBlock.Block092

theorem canonical : ReplayCanonicalSupport terms :=
  replayBlockTerms_canonical_upper block root flags _ keys
    EN.Certificate.ReplaySquareRows.Block092.matrixQ_eq
    (fun i j h _ => keys_eq i j h)

end EN.Certificate.ReplayCertifiedSupport.Block092

namespace EN.Certificate.ReplayCertifiedSupport.Block093



open EN.Certificate.ReplayVerifiedBlock.Block093

theorem canonical : ReplayCanonicalSupport terms :=
  replayBlockTerms_canonical_upper block root flags _ keys
    EN.Certificate.ReplaySquareRows.Block093.matrixQ_eq
    (fun i j h _ => keys_eq i j h)

end EN.Certificate.ReplayCertifiedSupport.Block093

namespace EN.Certificate.ReplayCertifiedSupport.Block094



open EN.Certificate.ReplayVerifiedBlock.Block094

theorem canonical : ReplayCanonicalSupport terms :=
  replayBlockTerms_canonical_upper block root flags _ keys
    EN.Certificate.ReplaySquareRows.Block094.matrixQ_eq
    (fun i j h _ => keys_eq i j h)

end EN.Certificate.ReplayCertifiedSupport.Block094

namespace EN.Certificate.ReplayCertifiedSupport.Block095



open EN.Certificate.ReplayVerifiedBlock.Block095

theorem canonical : ReplayCanonicalSupport terms :=
  replayBlockTerms_canonical_upper block root flags _ keys
    EN.Certificate.ReplaySquareRows.Block095.matrixQ_eq
    (fun i j h _ => keys_eq i j h)

end EN.Certificate.ReplayCertifiedSupport.Block095
end

/- EN.Certificate.ReplayCertifiedSupport.Block096 -/
section
namespace EN.Certificate.ReplayCertifiedSupport.Block096



open EN.Certificate.ReplayVerifiedBlock.Block096

theorem canonical : ReplayCanonicalSupport terms :=
  replayBlockTerms_canonical_upper block root flags _ keys
    EN.Certificate.ReplaySquareRows.Block096.matrixQ_eq
    (fun i j h _ => keys_eq i j h)

end EN.Certificate.ReplayCertifiedSupport.Block096

namespace EN.Certificate.ReplayCertifiedSupport.Block097



open EN.Certificate.ReplayVerifiedBlock.Block097

theorem canonical : ReplayCanonicalSupport terms :=
  replayBlockTerms_canonical_upper block root flags _ keys
    EN.Certificate.ReplaySquareRows.Block097.matrixQ_eq
    (fun i j h _ => keys_eq i j h)

end EN.Certificate.ReplayCertifiedSupport.Block097

namespace EN.Certificate.ReplayCertifiedSupport.Block098



open EN.Certificate.ReplayVerifiedBlock.Block098

theorem canonical : ReplayCanonicalSupport terms :=
  replayBlockTerms_canonical_upper block root flags _ keys
    EN.Certificate.ReplaySquareRows.Block098.matrixQ_eq
    (fun i j h _ => keys_eq i j h)

end EN.Certificate.ReplayCertifiedSupport.Block098

namespace EN.Certificate.ReplayCertifiedSupport.Block099



open EN.Certificate.ReplayVerifiedBlock.Block099

theorem canonical : ReplayCanonicalSupport terms :=
  replayBlockTerms_canonical_upper block root flags _ keys
    EN.Certificate.ReplaySquareRows.Block099.matrixQ_eq
    (fun i j h _ => keys_eq i j h)

end EN.Certificate.ReplayCertifiedSupport.Block099

namespace EN.Certificate.ReplayCertifiedSupport.Block100



open EN.Certificate.ReplayVerifiedBlock.Block100

theorem canonical : ReplayCanonicalSupport terms :=
  replayBlockTerms_canonical_upper block root flags _ keys
    EN.Certificate.ReplaySquareRows.Block100.matrixQ_eq
    (fun i j h _ => keys_eq i j h)

end EN.Certificate.ReplayCertifiedSupport.Block100

namespace EN.Certificate.ReplayCertifiedSupport.Block101



open EN.Certificate.ReplayVerifiedBlock.Block101

theorem canonical : ReplayCanonicalSupport terms :=
  replayBlockTerms_canonical_upper block root flags _ keys
    EN.Certificate.ReplaySquareRows.Block101.matrixQ_eq
    (fun i j h _ => keys_eq i j h)

end EN.Certificate.ReplayCertifiedSupport.Block101

namespace EN.Certificate.ReplayCertifiedSupport.Block102



open EN.Certificate.ReplayVerifiedBlock.Block102

theorem canonical : ReplayCanonicalSupport terms :=
  replayBlockTerms_canonical_upper block root flags _ keys
    EN.Certificate.ReplaySquareRows.Block102.matrixQ_eq
    (fun i j h _ => keys_eq i j h)

end EN.Certificate.ReplayCertifiedSupport.Block102

namespace EN.Certificate.ReplayCertifiedSupport.Block103



open EN.Certificate.ReplayVerifiedBlock.Block103

theorem canonical : ReplayCanonicalSupport terms :=
  replayBlockTerms_canonical_upper block root flags _ keys
    EN.Certificate.ReplaySquareRows.Block103.matrixQ_eq
    (fun i j h _ => keys_eq i j h)

end EN.Certificate.ReplayCertifiedSupport.Block103
end

/- EN.Certificate.ReplayCertifiedSupport.Block104 -/
section
namespace EN.Certificate.ReplayCertifiedSupport.Block104



open EN.Certificate.ReplayVerifiedBlock.Block104

theorem canonical : ReplayCanonicalSupport terms :=
  replayBlockTerms_canonical_upper block root flags _ keys
    EN.Certificate.ReplaySquareRows.Block104.matrixQ_eq
    (fun i j h _ => keys_eq i j h)

end EN.Certificate.ReplayCertifiedSupport.Block104

namespace EN.Certificate.ReplayCertifiedSupport.Block105



open EN.Certificate.ReplayVerifiedBlock.Block105

theorem canonical : ReplayCanonicalSupport terms :=
  replayBlockTerms_canonical_upper block root flags _ keys
    EN.Certificate.ReplaySquareRows.Block105.matrixQ_eq
    (fun i j h _ => keys_eq i j h)

end EN.Certificate.ReplayCertifiedSupport.Block105

namespace EN.Certificate.ReplayCertifiedSupport.Block106



open EN.Certificate.ReplayVerifiedBlock.Block106

theorem canonical : ReplayCanonicalSupport terms :=
  replayBlockTerms_canonical_upper block root flags _ keys
    EN.Certificate.ReplaySquareRows.Block106.matrixQ_eq
    (fun i j h _ => keys_eq i j h)

end EN.Certificate.ReplayCertifiedSupport.Block106

namespace EN.Certificate.ReplayCertifiedSupport.Block107



open EN.Certificate.ReplayVerifiedBlock.Block107

theorem canonical : ReplayCanonicalSupport terms :=
  replayBlockTerms_canonical_upper block root flags _ keys
    EN.Certificate.ReplaySquareRows.Block107.matrixQ_eq
    (fun i j h _ => keys_eq i j h)

end EN.Certificate.ReplayCertifiedSupport.Block107

namespace EN.Certificate.ReplayCertifiedSupport.Block108



open EN.Certificate.ReplayVerifiedBlock.Block108

theorem canonical : ReplayCanonicalSupport terms :=
  replayBlockTerms_canonical_upper block root flags _ keys
    EN.Certificate.ReplaySquareRows.Block108.matrixQ_eq
    (fun i j h _ => keys_eq i j h)

end EN.Certificate.ReplayCertifiedSupport.Block108

namespace EN.Certificate.ReplayCertifiedSupport.Block109



open EN.Certificate.ReplayVerifiedBlock.Block109

theorem canonical : ReplayCanonicalSupport terms :=
  replayBlockTerms_canonical_upper block root flags _ keys
    EN.Certificate.ReplaySquareRows.Block109.matrixQ_eq
    (fun i j h _ => keys_eq i j h)

end EN.Certificate.ReplayCertifiedSupport.Block109

namespace EN.Certificate.ReplayCertifiedSupport.Block110



open EN.Certificate.ReplayVerifiedBlock.Block110

theorem canonical : ReplayCanonicalSupport terms :=
  replayBlockTerms_canonical_either block root flags _ keys
    EN.Certificate.ReplaySquareRows.Block110.matrixQ_eq
    (fun i j h _ => keys_eq i j h)

end EN.Certificate.ReplayCertifiedSupport.Block110

namespace EN.Certificate.ReplayCertifiedSupport.Block111



open EN.Certificate.ReplayVerifiedBlock.Block111

theorem canonical : ReplayCanonicalSupport terms :=
  replayBlockTerms_canonical_upper block root flags _ keys
    EN.Certificate.ReplaySquareRows.Block111.matrixQ_eq
    (fun i j h _ => keys_eq i j h)

end EN.Certificate.ReplayCertifiedSupport.Block111
end

/- EN.Certificate.ReplayCertifiedSupport.Block112 -/
section
namespace EN.Certificate.ReplayCertifiedSupport.Block115



open EN.Certificate.ReplayVerifiedBlock.Block115

theorem canonical : ReplayCanonicalSupport terms :=
  replayBlockTerms_canonical_upper block root flags _ keys
    EN.Certificate.ReplaySquareRows.Block115.matrixQ_eq
    (fun i j h _ => keys_eq i j h)

end EN.Certificate.ReplayCertifiedSupport.Block115
end
