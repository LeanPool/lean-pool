/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module
public import LeanPool.ErdosNesetril.Certificate.ReplayContributionSupport
public import LeanPool.ErdosNesetril.Certificate.ReplayVerifiedBlock.Block122
public import LeanPool.ErdosNesetril.Certificate.ReplayVerifiedBlock.Block123
public import LeanPool.ErdosNesetril.Certificate.ReplayVerifiedBlock.Block130
public import LeanPool.ErdosNesetril.Certificate.ReplayVerifiedBlock.Block131
public import LeanPool.ErdosNesetril.Certificate.ReplayVerifiedBlock.Block137
public import LeanPool.ErdosNesetril.Certificate.ReplayVerifiedBlock.Block138
public import LeanPool.ErdosNesetril.Certificate.ReplayVerifiedBlock.Block139
public import LeanPool.ErdosNesetril.Certificate.ReplayVerifiedBlock.Block140
public import LeanPool.ErdosNesetril.Certificate.ReplayVerifiedBlock.Block145
public import LeanPool.ErdosNesetril.Certificate.ReplayVerifiedBlock.Block148
public import LeanPool.ErdosNesetril.Certificate.ReplayVerifiedBlock.Block153
public import LeanPool.ErdosNesetril.Certificate.ReplayVerifiedBlock.Block154
public import LeanPool.ErdosNesetril.Certificate.ReplayVerifiedBlock.Block155
public import LeanPool.ErdosNesetril.Certificate.ReplayVerifiedBlock.Block157

/-! Check the canonical support of the coefficient rows for block 120. -/

@[expose] public section

/- EN.Certificate.ReplayCertifiedSupport.Block120 -/
section
namespace EN.Certificate.ReplayCertifiedSupport.Block122



open EN.Certificate.ReplayVerifiedBlock.Block122

theorem canonical : ReplayCanonicalSupport terms :=
  replayBlockTerms_canonical_upper block root flags _ keys
    EN.Certificate.ReplaySquareRows.Block122.matrixQ_eq
    (fun i j h _ => keys_eq i j h)

end EN.Certificate.ReplayCertifiedSupport.Block122

namespace EN.Certificate.ReplayCertifiedSupport.Block123



open EN.Certificate.ReplayVerifiedBlock.Block123

theorem canonical : ReplayCanonicalSupport terms :=
  replayBlockTerms_canonical_upper block root flags _ keys
    EN.Certificate.ReplaySquareRows.Block123.matrixQ_eq
    (fun i j h _ => keys_eq i j h)

end EN.Certificate.ReplayCertifiedSupport.Block123
end

/- EN.Certificate.ReplayCertifiedSupport.Block128 -/
section
namespace EN.Certificate.ReplayCertifiedSupport.Block130



open EN.Certificate.ReplayVerifiedBlock.Block130

theorem canonical : ReplayCanonicalSupport terms :=
  replayBlockTerms_canonical_upper block root flags _ keys
    EN.Certificate.ReplaySquareRows.Block130.matrixQ_eq
    (fun i j h _ => keys_eq i j h)

end EN.Certificate.ReplayCertifiedSupport.Block130

namespace EN.Certificate.ReplayCertifiedSupport.Block131



open EN.Certificate.ReplayVerifiedBlock.Block131

theorem canonical : ReplayCanonicalSupport terms :=
  replayBlockTerms_canonical_upper block root flags _ keys
    EN.Certificate.ReplaySquareRows.Block131.matrixQ_eq
    (fun i j h _ => keys_eq i j h)

end EN.Certificate.ReplayCertifiedSupport.Block131
end

/- EN.Certificate.ReplayCertifiedSupport.Block136 -/
section
namespace EN.Certificate.ReplayCertifiedSupport.Block137



open EN.Certificate.ReplayVerifiedBlock.Block137

theorem canonical : ReplayCanonicalSupport terms :=
  replayBlockTerms_canonical_upper block root flags _ keys
    EN.Certificate.ReplaySquareRows.Block137.matrixQ_eq
    (fun i j h _ => keys_eq i j h)

end EN.Certificate.ReplayCertifiedSupport.Block137

namespace EN.Certificate.ReplayCertifiedSupport.Block138



open EN.Certificate.ReplayVerifiedBlock.Block138

theorem canonical : ReplayCanonicalSupport terms :=
  replayBlockTerms_canonical_upper block root flags _ keys
    EN.Certificate.ReplaySquareRows.Block138.matrixQ_eq
    (fun i j h _ => keys_eq i j h)

end EN.Certificate.ReplayCertifiedSupport.Block138

namespace EN.Certificate.ReplayCertifiedSupport.Block139



open EN.Certificate.ReplayVerifiedBlock.Block139

theorem canonical : ReplayCanonicalSupport terms :=
  replayBlockTerms_canonical_upper block root flags _ keys
    EN.Certificate.ReplaySquareRows.Block139.matrixQ_eq
    (fun i j h _ => keys_eq i j h)

end EN.Certificate.ReplayCertifiedSupport.Block139

namespace EN.Certificate.ReplayCertifiedSupport.Block140



open EN.Certificate.ReplayVerifiedBlock.Block140

theorem canonical : ReplayCanonicalSupport terms :=
  replayBlockTerms_canonical_upper block root flags _ keys
    EN.Certificate.ReplaySquareRows.Block140.matrixQ_eq
    (fun i j h _ => keys_eq i j h)

end EN.Certificate.ReplayCertifiedSupport.Block140
end

/- EN.Certificate.ReplayCertifiedSupport.Block144 -/
section
namespace EN.Certificate.ReplayCertifiedSupport.Block145



open EN.Certificate.ReplayVerifiedBlock.Block145

theorem canonical : ReplayCanonicalSupport terms :=
  replayBlockTerms_canonical_upper block root flags _ keys
    EN.Certificate.ReplaySquareRows.Block145.matrixQ_eq
    (fun i j h _ => keys_eq i j h)

end EN.Certificate.ReplayCertifiedSupport.Block145

namespace EN.Certificate.ReplayCertifiedSupport.Block148



open EN.Certificate.ReplayVerifiedBlock.Block148

theorem canonical : ReplayCanonicalSupport terms :=
  replayBlockTerms_canonical_upper block root flags _ keys
    EN.Certificate.ReplaySquareRows.Block148.matrixQ_eq
    (fun i j h _ => keys_eq i j h)

end EN.Certificate.ReplayCertifiedSupport.Block148
end

/- EN.Certificate.ReplayCertifiedSupport.Block152 -/
section
namespace EN.Certificate.ReplayCertifiedSupport.Block153



open EN.Certificate.ReplayVerifiedBlock.Block153

theorem canonical : ReplayCanonicalSupport terms :=
  replayBlockTerms_canonical_upper block root flags _ keys
    EN.Certificate.ReplaySquareRows.Block153.matrixQ_eq
    (fun i j h _ => keys_eq i j h)

end EN.Certificate.ReplayCertifiedSupport.Block153

namespace EN.Certificate.ReplayCertifiedSupport.Block154



open EN.Certificate.ReplayVerifiedBlock.Block154

theorem canonical : ReplayCanonicalSupport terms :=
  replayBlockTerms_canonical_upper block root flags _ keys
    EN.Certificate.ReplaySquareRows.Block154.matrixQ_eq
    (fun i j h _ => keys_eq i j h)

end EN.Certificate.ReplayCertifiedSupport.Block154

namespace EN.Certificate.ReplayCertifiedSupport.Block155



open EN.Certificate.ReplayVerifiedBlock.Block155

theorem canonical : ReplayCanonicalSupport terms :=
  replayBlockTerms_canonical_upper block root flags _ keys
    EN.Certificate.ReplaySquareRows.Block155.matrixQ_eq
    (fun i j h _ => keys_eq i j h)

end EN.Certificate.ReplayCertifiedSupport.Block155

namespace EN.Certificate.ReplayCertifiedSupport.Block157



open EN.Certificate.ReplayVerifiedBlock.Block157

theorem canonical : ReplayCanonicalSupport terms :=
  replayBlockTerms_canonical_upper block root flags _ keys
    EN.Certificate.ReplaySquareRows.Block157.matrixQ_eq
    (fun i j h _ => keys_eq i j h)

end EN.Certificate.ReplayCertifiedSupport.Block157
end
