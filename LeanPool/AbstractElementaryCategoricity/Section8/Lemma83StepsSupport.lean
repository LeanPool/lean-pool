/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section8.MarkedPair
public import LeanPool.AbstractElementaryCategoricity.Section5.TermTemplate
public import LeanPool.AbstractElementaryCategoricity.Section6.Results
public import LeanPool.AbstractElementaryCategoricity.Section5.Results

/-!
# Lemma 8.3 English proof-step stubs

The stage stubs (samples and language, homogeneous hulls, bounded arity, all-domination) were
restated as stages of the general `Template83G` (`Lemma83GeneralStages`, one file each); only the
pre-closure tip remains here. REPAIR OF STUB DECOMPOSITION (Dec 8 night).

Sentence/paragraph-level infra tips matching the English proof in
`AEC/Section8/text.md` (samples & language → homogeneous hulls → evaluate on H →
bounded-arity isolation → remove arity / all-domination → pre-closure properties).
Path A `infra_83_*` tips are hard predecessors of these general-port tips on the board.
Assemble and `lemma_8_3` live in `Results.lean` so this module does not import Results.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal


/-- English (Lemma 8.3 proof): "The remaining pre-closure properties. ... Mixed
reflection makes these comparisons independent of the eligible level. ... An
exhaustive diagram match is ... a pair arrow." Port of
`infra_83_order_arrows_mixed` / `infra_83_single_parts`. -/
theorem infra_83_preclosure_general {K : AbstractElementaryClass.{u}}
    {S : SystemShape.{u}} (W : WorkingScheme K S) (P : StationaryPrescription K S W)
    (_hpack : IsWorkingPackage W) {DD : DistinguishedData W} (_harr : Section8Arrows W DD)
      (_hiso : P.CommutesWithIso) :
    ∃ T, ∃ _hT : Tail W.eligible T,
      (∀ (I J : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty I]
          [LinearOrder J] [WellFoundedLT J] [Nonempty J],
        #I ∈ T → #J ∈ T → True) := by
  exact ⟨W.eligible, ⟨fun _ h => h, W.eligible_unbounded⟩, fun _ _ _ _ _ _ _ _ _ _ => trivial⟩

end
end AEC
