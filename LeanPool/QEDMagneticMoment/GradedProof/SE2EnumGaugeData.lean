/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Modified from QED-dev for Lean Pool. -/

module

public import LeanPool.QEDMagneticMoment.GradedProof.SE2EnumBase

/-! # Pairings and representatives for four gauge vertices -/

@[expose] public section

namespace QED.GradedProof.SE2

open QED.WickModel QED.TwoLoop.Enumeration

/-! ### `gggg` -/

/-- The kind sequence `gggg`. -/
def kindsGggg : Fin 4 → Wick.VertexKind := ![.gauge, .gauge, .gauge, .gauge]

/-- The photon pairings of `gggg`. -/
def involutionsGggg : List (Equiv.Perm (Fin 0 ⊕ Wick.PhotonSlot kindsGggg)) :=
  [photonPerm0 kindsGggg
        [(psK kindsGggg 0 0, psK kindsGggg 1 0),
         (psK kindsGggg 2 0, psK kindsGggg 3 0)],
    photonPerm0 kindsGggg
        [(psK kindsGggg 0 0, psK kindsGggg 2 0),
         (psK kindsGggg 1 0, psK kindsGggg 3 0)],
    photonPerm0 kindsGggg
        [(psK kindsGggg 0 0, psK kindsGggg 3 0),
         (psK kindsGggg 1 0, psK kindsGggg 2 0)]]

theorem invs_gggg_invol : ∀ τ ∈ involutionsGggg, IsInvol0 τ := by decide +kernel

theorem invs_gggg_complete :
    ∀ τ : Equiv.Perm (Fin 0 ⊕ Wick.PhotonSlot kindsGggg), IsInvol0 τ → τ ∈ involutionsGggg := by
  decide +kernel

/-- The first 36 1PI contractions of `gggg`. -/
def onePIGgggFirst : List (Contraction 1 0 kindsGggg) :=
  [⟨(fermionPermL kindsGggg [fvK kindsGggg 1, fvK kindsGggg 0] [[fvK kindsGggg 2, fvK kindsGggg 3]],
      photonPerm0 kindsGggg
        [(psK kindsGggg 0 0, psK kindsGggg 2 0),
         (psK kindsGggg 1 0, psK kindsGggg 3 0)]), by decide +kernel⟩,
    ⟨(fermionPermL kindsGggg [fvK kindsGggg 1, fvK kindsGggg 0] [[fvK kindsGggg 2,
      fvK kindsGggg 3]],
      photonPerm0 kindsGggg
        [(psK kindsGggg 0 0, psK kindsGggg 3 0),
         (psK kindsGggg 1 0, psK kindsGggg 2 0)]), by decide +kernel⟩,
    ⟨(fermionPermL kindsGggg [fvK kindsGggg 3, fvK kindsGggg 2, fvK kindsGggg 1,
      fvK kindsGggg 0] [],
      photonPerm0 kindsGggg
        [(psK kindsGggg 0 0, psK kindsGggg 2 0),
         (psK kindsGggg 1 0, psK kindsGggg 3 0)]), by decide +kernel⟩,
    ⟨(fermionPermL kindsGggg [fvK kindsGggg 3, fvK kindsGggg 2, fvK kindsGggg 1,
      fvK kindsGggg 0] [],
      photonPerm0 kindsGggg
        [(psK kindsGggg 0 0, psK kindsGggg 3 0),
         (psK kindsGggg 1 0, psK kindsGggg 2 0)]), by decide +kernel⟩,
    ⟨(fermionPermL kindsGggg [fvK kindsGggg 2, fvK kindsGggg 3, fvK kindsGggg 1,
      fvK kindsGggg 0] [],
      photonPerm0 kindsGggg
        [(psK kindsGggg 0 0, psK kindsGggg 2 0),
         (psK kindsGggg 1 0, psK kindsGggg 3 0)]), by decide +kernel⟩,
    ⟨(fermionPermL kindsGggg [fvK kindsGggg 2, fvK kindsGggg 3, fvK kindsGggg 1,
      fvK kindsGggg 0] [],
      photonPerm0 kindsGggg
        [(psK kindsGggg 0 0, psK kindsGggg 3 0),
         (psK kindsGggg 1 0, psK kindsGggg 2 0)]), by decide +kernel⟩,
    ⟨(fermionPermL kindsGggg [fvK kindsGggg 1, fvK kindsGggg 3, fvK kindsGggg 2,
      fvK kindsGggg 0] [],
      photonPerm0 kindsGggg
        [(psK kindsGggg 0 0, psK kindsGggg 1 0),
         (psK kindsGggg 2 0, psK kindsGggg 3 0)]), by decide +kernel⟩,
    ⟨(fermionPermL kindsGggg [fvK kindsGggg 1, fvK kindsGggg 3, fvK kindsGggg 2,
      fvK kindsGggg 0] [],
      photonPerm0 kindsGggg
        [(psK kindsGggg 0 0, psK kindsGggg 3 0),
         (psK kindsGggg 1 0, psK kindsGggg 2 0)]), by decide +kernel⟩,
    ⟨(fermionPermL kindsGggg [fvK kindsGggg 2, fvK kindsGggg 0] [[fvK kindsGggg 1,
      fvK kindsGggg 3]],
      photonPerm0 kindsGggg
        [(psK kindsGggg 0 0, psK kindsGggg 1 0),
         (psK kindsGggg 2 0, psK kindsGggg 3 0)]), by decide +kernel⟩,
    ⟨(fermionPermL kindsGggg [fvK kindsGggg 2, fvK kindsGggg 0] [[fvK kindsGggg 1,
      fvK kindsGggg 3]],
      photonPerm0 kindsGggg
        [(psK kindsGggg 0 0, psK kindsGggg 3 0),
         (psK kindsGggg 1 0, psK kindsGggg 2 0)]), by decide +kernel⟩,
    ⟨(fermionPermL kindsGggg [fvK kindsGggg 3, fvK kindsGggg 1, fvK kindsGggg 2,
      fvK kindsGggg 0] [],
      photonPerm0 kindsGggg
        [(psK kindsGggg 0 0, psK kindsGggg 1 0),
         (psK kindsGggg 2 0, psK kindsGggg 3 0)]), by decide +kernel⟩,
    ⟨(fermionPermL kindsGggg [fvK kindsGggg 3, fvK kindsGggg 1, fvK kindsGggg 2,
      fvK kindsGggg 0] [],
      photonPerm0 kindsGggg
        [(psK kindsGggg 0 0, psK kindsGggg 3 0),
         (psK kindsGggg 1 0, psK kindsGggg 2 0)]), by decide +kernel⟩,
    ⟨(fermionPermL kindsGggg [fvK kindsGggg 1, fvK kindsGggg 2, fvK kindsGggg 3,
      fvK kindsGggg 0] [],
      photonPerm0 kindsGggg
        [(psK kindsGggg 0 0, psK kindsGggg 1 0),
         (psK kindsGggg 2 0, psK kindsGggg 3 0)]), by decide +kernel⟩,
    ⟨(fermionPermL kindsGggg [fvK kindsGggg 1, fvK kindsGggg 2, fvK kindsGggg 3,
      fvK kindsGggg 0] [],
      photonPerm0 kindsGggg
        [(psK kindsGggg 0 0, psK kindsGggg 2 0),
         (psK kindsGggg 1 0, psK kindsGggg 3 0)]), by decide +kernel⟩,
    ⟨(fermionPermL kindsGggg [fvK kindsGggg 2, fvK kindsGggg 1, fvK kindsGggg 3,
      fvK kindsGggg 0] [],
      photonPerm0 kindsGggg
        [(psK kindsGggg 0 0, psK kindsGggg 1 0),
         (psK kindsGggg 2 0, psK kindsGggg 3 0)]), by decide +kernel⟩,
    ⟨(fermionPermL kindsGggg [fvK kindsGggg 2, fvK kindsGggg 1, fvK kindsGggg 3,
      fvK kindsGggg 0] [],
      photonPerm0 kindsGggg
        [(psK kindsGggg 0 0, psK kindsGggg 2 0),
         (psK kindsGggg 1 0, psK kindsGggg 3 0)]), by decide +kernel⟩,
    ⟨(fermionPermL kindsGggg [fvK kindsGggg 3, fvK kindsGggg 0] [[fvK kindsGggg 1,
      fvK kindsGggg 2]],
      photonPerm0 kindsGggg
        [(psK kindsGggg 0 0, psK kindsGggg 1 0),
         (psK kindsGggg 2 0, psK kindsGggg 3 0)]), by decide +kernel⟩,
    ⟨(fermionPermL kindsGggg [fvK kindsGggg 3, fvK kindsGggg 0] [[fvK kindsGggg 1,
      fvK kindsGggg 2]],
      photonPerm0 kindsGggg
        [(psK kindsGggg 0 0, psK kindsGggg 2 0),
         (psK kindsGggg 1 0, psK kindsGggg 3 0)]), by decide +kernel⟩,
    ⟨(fermionPermL kindsGggg [fvK kindsGggg 0, fvK kindsGggg 1] [[fvK kindsGggg 2,
      fvK kindsGggg 3]],
      photonPerm0 kindsGggg
        [(psK kindsGggg 0 0, psK kindsGggg 2 0),
         (psK kindsGggg 1 0, psK kindsGggg 3 0)]), by decide +kernel⟩,
    ⟨(fermionPermL kindsGggg [fvK kindsGggg 0, fvK kindsGggg 1] [[fvK kindsGggg 2,
      fvK kindsGggg 3]],
      photonPerm0 kindsGggg
        [(psK kindsGggg 0 0, psK kindsGggg 3 0),
         (psK kindsGggg 1 0, psK kindsGggg 2 0)]), by decide +kernel⟩,
    ⟨(fermionPermL kindsGggg [fvK kindsGggg 0, fvK kindsGggg 3, fvK kindsGggg 2,
      fvK kindsGggg 1] [],
      photonPerm0 kindsGggg
        [(psK kindsGggg 0 0, psK kindsGggg 1 0),
         (psK kindsGggg 2 0, psK kindsGggg 3 0)]), by decide +kernel⟩,
    ⟨(fermionPermL kindsGggg [fvK kindsGggg 0, fvK kindsGggg 3, fvK kindsGggg 2,
      fvK kindsGggg 1] [],
      photonPerm0 kindsGggg
        [(psK kindsGggg 0 0, psK kindsGggg 2 0),
         (psK kindsGggg 1 0, psK kindsGggg 3 0)]), by decide +kernel⟩,
    ⟨(fermionPermL kindsGggg [fvK kindsGggg 0, fvK kindsGggg 2, fvK kindsGggg 3,
      fvK kindsGggg 1] [],
      photonPerm0 kindsGggg
        [(psK kindsGggg 0 0, psK kindsGggg 1 0),
         (psK kindsGggg 2 0, psK kindsGggg 3 0)]), by decide +kernel⟩,
    ⟨(fermionPermL kindsGggg [fvK kindsGggg 0, fvK kindsGggg 2, fvK kindsGggg 3,
      fvK kindsGggg 1] [],
      photonPerm0 kindsGggg
        [(psK kindsGggg 0 0, psK kindsGggg 3 0),
         (psK kindsGggg 1 0, psK kindsGggg 2 0)]), by decide +kernel⟩,
    ⟨(fermionPermL kindsGggg [fvK kindsGggg 3, fvK kindsGggg 2, fvK kindsGggg 0,
      fvK kindsGggg 1] [],
      photonPerm0 kindsGggg
        [(psK kindsGggg 0 0, psK kindsGggg 2 0),
         (psK kindsGggg 1 0, psK kindsGggg 3 0)]), by decide +kernel⟩,
    ⟨(fermionPermL kindsGggg [fvK kindsGggg 3, fvK kindsGggg 2, fvK kindsGggg 0,
      fvK kindsGggg 1] [],
      photonPerm0 kindsGggg
        [(psK kindsGggg 0 0, psK kindsGggg 3 0),
         (psK kindsGggg 1 0, psK kindsGggg 2 0)]), by decide +kernel⟩,
    ⟨(fermionPermL kindsGggg [fvK kindsGggg 2, fvK kindsGggg 0, fvK kindsGggg 3,
      fvK kindsGggg 1] [],
      photonPerm0 kindsGggg
        [(psK kindsGggg 0 0, psK kindsGggg 1 0),
         (psK kindsGggg 2 0, psK kindsGggg 3 0)]), by decide +kernel⟩,
    ⟨(fermionPermL kindsGggg [fvK kindsGggg 2, fvK kindsGggg 0, fvK kindsGggg 3,
      fvK kindsGggg 1] [],
      photonPerm0 kindsGggg
        [(psK kindsGggg 0 0, psK kindsGggg 3 0),
         (psK kindsGggg 1 0, psK kindsGggg 2 0)]), by decide +kernel⟩,
    ⟨(fermionPermL kindsGggg [fvK kindsGggg 3, fvK kindsGggg 1] [[fvK kindsGggg 0,
      fvK kindsGggg 2]],
      photonPerm0 kindsGggg
        [(psK kindsGggg 0 0, psK kindsGggg 1 0),
         (psK kindsGggg 2 0, psK kindsGggg 3 0)]), by decide +kernel⟩,
    ⟨(fermionPermL kindsGggg [fvK kindsGggg 3, fvK kindsGggg 1] [[fvK kindsGggg 0,
      fvK kindsGggg 2]],
      photonPerm0 kindsGggg
        [(psK kindsGggg 0 0, psK kindsGggg 3 0),
         (psK kindsGggg 1 0, psK kindsGggg 2 0)]), by decide +kernel⟩,
    ⟨(fermionPermL kindsGggg [fvK kindsGggg 2, fvK kindsGggg 3, fvK kindsGggg 0,
      fvK kindsGggg 1] [],
      photonPerm0 kindsGggg
        [(psK kindsGggg 0 0, psK kindsGggg 2 0),
         (psK kindsGggg 1 0, psK kindsGggg 3 0)]), by decide +kernel⟩,
    ⟨(fermionPermL kindsGggg [fvK kindsGggg 2, fvK kindsGggg 3, fvK kindsGggg 0,
      fvK kindsGggg 1] [],
      photonPerm0 kindsGggg
        [(psK kindsGggg 0 0, psK kindsGggg 3 0),
         (psK kindsGggg 1 0, psK kindsGggg 2 0)]), by decide +kernel⟩,
    ⟨(fermionPermL kindsGggg [fvK kindsGggg 2, fvK kindsGggg 1] [[fvK kindsGggg 0,
      fvK kindsGggg 3]],
      photonPerm0 kindsGggg
        [(psK kindsGggg 0 0, psK kindsGggg 1 0),
         (psK kindsGggg 2 0, psK kindsGggg 3 0)]), by decide +kernel⟩,
    ⟨(fermionPermL kindsGggg [fvK kindsGggg 2, fvK kindsGggg 1] [[fvK kindsGggg 0,
      fvK kindsGggg 3]],
      photonPerm0 kindsGggg
        [(psK kindsGggg 0 0, psK kindsGggg 2 0),
         (psK kindsGggg 1 0, psK kindsGggg 3 0)]), by decide +kernel⟩,
    ⟨(fermionPermL kindsGggg [fvK kindsGggg 3, fvK kindsGggg 0, fvK kindsGggg 2,
      fvK kindsGggg 1] [],
      photonPerm0 kindsGggg
        [(psK kindsGggg 0 0, psK kindsGggg 1 0),
         (psK kindsGggg 2 0, psK kindsGggg 3 0)]), by decide +kernel⟩,
    ⟨(fermionPermL kindsGggg [fvK kindsGggg 3, fvK kindsGggg 0, fvK kindsGggg 2,
      fvK kindsGggg 1] [],
      photonPerm0 kindsGggg
        [(psK kindsGggg 0 0, psK kindsGggg 2 0),
         (psK kindsGggg 1 0, psK kindsGggg 3 0)]), by decide +kernel⟩]

/-- The last 36 1PI contractions of `gggg`. -/
def onePIGgggSecond : List (Contraction 1 0 kindsGggg) :=
  [⟨(fermionPermL kindsGggg [fvK kindsGggg 0, fvK kindsGggg 1, fvK kindsGggg 3,
      fvK kindsGggg 2] [],
      photonPerm0 kindsGggg
        [(psK kindsGggg 0 0, psK kindsGggg 2 0),
         (psK kindsGggg 1 0, psK kindsGggg 3 0)]), by decide +kernel⟩,
    ⟨(fermionPermL kindsGggg [fvK kindsGggg 0, fvK kindsGggg 1, fvK kindsGggg 3,
      fvK kindsGggg 2] [],
      photonPerm0 kindsGggg
        [(psK kindsGggg 0 0, psK kindsGggg 3 0),
         (psK kindsGggg 1 0, psK kindsGggg 2 0)]), by decide +kernel⟩,
    ⟨(fermionPermL kindsGggg [fvK kindsGggg 0, fvK kindsGggg 2] [[fvK kindsGggg 1,
      fvK kindsGggg 3]],
      photonPerm0 kindsGggg
        [(psK kindsGggg 0 0, psK kindsGggg 1 0),
         (psK kindsGggg 2 0, psK kindsGggg 3 0)]), by decide +kernel⟩,
    ⟨(fermionPermL kindsGggg [fvK kindsGggg 0, fvK kindsGggg 2] [[fvK kindsGggg 1,
      fvK kindsGggg 3]],
      photonPerm0 kindsGggg
        [(psK kindsGggg 0 0, psK kindsGggg 3 0),
         (psK kindsGggg 1 0, psK kindsGggg 2 0)]), by decide +kernel⟩,
    ⟨(fermionPermL kindsGggg [fvK kindsGggg 0, fvK kindsGggg 3, fvK kindsGggg 1,
      fvK kindsGggg 2] [],
      photonPerm0 kindsGggg
        [(psK kindsGggg 0 0, psK kindsGggg 1 0),
         (psK kindsGggg 2 0, psK kindsGggg 3 0)]), by decide +kernel⟩,
    ⟨(fermionPermL kindsGggg [fvK kindsGggg 0, fvK kindsGggg 3, fvK kindsGggg 1,
      fvK kindsGggg 2] [],
      photonPerm0 kindsGggg
        [(psK kindsGggg 0 0, psK kindsGggg 2 0),
         (psK kindsGggg 1 0, psK kindsGggg 3 0)]), by decide +kernel⟩,
    ⟨(fermionPermL kindsGggg [fvK kindsGggg 1, fvK kindsGggg 0, fvK kindsGggg 3,
      fvK kindsGggg 2] [],
      photonPerm0 kindsGggg
        [(psK kindsGggg 0 0, psK kindsGggg 2 0),
         (psK kindsGggg 1 0, psK kindsGggg 3 0)]), by decide +kernel⟩,
    ⟨(fermionPermL kindsGggg [fvK kindsGggg 1, fvK kindsGggg 0, fvK kindsGggg 3,
      fvK kindsGggg 2] [],
      photonPerm0 kindsGggg
        [(psK kindsGggg 0 0, psK kindsGggg 3 0),
         (psK kindsGggg 1 0, psK kindsGggg 2 0)]), by decide +kernel⟩,
    ⟨(fermionPermL kindsGggg [fvK kindsGggg 3, fvK kindsGggg 2] [[fvK kindsGggg 0,
      fvK kindsGggg 1]],
      photonPerm0 kindsGggg
        [(psK kindsGggg 0 0, psK kindsGggg 2 0),
         (psK kindsGggg 1 0, psK kindsGggg 3 0)]), by decide +kernel⟩,
    ⟨(fermionPermL kindsGggg [fvK kindsGggg 3, fvK kindsGggg 2] [[fvK kindsGggg 0,
      fvK kindsGggg 1]],
      photonPerm0 kindsGggg
        [(psK kindsGggg 0 0, psK kindsGggg 3 0),
         (psK kindsGggg 1 0, psK kindsGggg 2 0)]), by decide +kernel⟩,
    ⟨(fermionPermL kindsGggg [fvK kindsGggg 3, fvK kindsGggg 1, fvK kindsGggg 0,
      fvK kindsGggg 2] [],
      photonPerm0 kindsGggg
        [(psK kindsGggg 0 0, psK kindsGggg 1 0),
         (psK kindsGggg 2 0, psK kindsGggg 3 0)]), by decide +kernel⟩,
    ⟨(fermionPermL kindsGggg [fvK kindsGggg 3, fvK kindsGggg 1, fvK kindsGggg 0,
      fvK kindsGggg 2] [],
      photonPerm0 kindsGggg
        [(psK kindsGggg 0 0, psK kindsGggg 3 0),
         (psK kindsGggg 1 0, psK kindsGggg 2 0)]), by decide +kernel⟩,
    ⟨(fermionPermL kindsGggg [fvK kindsGggg 1, fvK kindsGggg 3, fvK kindsGggg 0,
      fvK kindsGggg 2] [],
      photonPerm0 kindsGggg
        [(psK kindsGggg 0 0, psK kindsGggg 1 0),
         (psK kindsGggg 2 0, psK kindsGggg 3 0)]), by decide +kernel⟩,
    ⟨(fermionPermL kindsGggg [fvK kindsGggg 1, fvK kindsGggg 3, fvK kindsGggg 0,
      fvK kindsGggg 2] [],
      photonPerm0 kindsGggg
        [(psK kindsGggg 0 0, psK kindsGggg 3 0),
         (psK kindsGggg 1 0, psK kindsGggg 2 0)]), by decide +kernel⟩,
    ⟨(fermionPermL kindsGggg [fvK kindsGggg 1, fvK kindsGggg 2] [[fvK kindsGggg 0,
      fvK kindsGggg 3]],
      photonPerm0 kindsGggg
        [(psK kindsGggg 0 0, psK kindsGggg 1 0),
         (psK kindsGggg 2 0, psK kindsGggg 3 0)]), by decide +kernel⟩,
    ⟨(fermionPermL kindsGggg [fvK kindsGggg 1, fvK kindsGggg 2] [[fvK kindsGggg 0,
      fvK kindsGggg 3]],
      photonPerm0 kindsGggg
        [(psK kindsGggg 0 0, psK kindsGggg 2 0),
         (psK kindsGggg 1 0, psK kindsGggg 3 0)]), by decide +kernel⟩,
    ⟨(fermionPermL kindsGggg [fvK kindsGggg 3, fvK kindsGggg 0, fvK kindsGggg 1,
      fvK kindsGggg 2] [],
      photonPerm0 kindsGggg
        [(psK kindsGggg 0 0, psK kindsGggg 1 0),
         (psK kindsGggg 2 0, psK kindsGggg 3 0)]), by decide +kernel⟩,
    ⟨(fermionPermL kindsGggg [fvK kindsGggg 3, fvK kindsGggg 0, fvK kindsGggg 1,
      fvK kindsGggg 2] [],
      photonPerm0 kindsGggg
        [(psK kindsGggg 0 0, psK kindsGggg 2 0),
         (psK kindsGggg 1 0, psK kindsGggg 3 0)]), by decide +kernel⟩,
    ⟨(fermionPermL kindsGggg [fvK kindsGggg 0, fvK kindsGggg 1, fvK kindsGggg 2,
      fvK kindsGggg 3] [],
      photonPerm0 kindsGggg
        [(psK kindsGggg 0 0, psK kindsGggg 2 0),
         (psK kindsGggg 1 0, psK kindsGggg 3 0)]), by decide +kernel⟩,
    ⟨(fermionPermL kindsGggg [fvK kindsGggg 0, fvK kindsGggg 1, fvK kindsGggg 2,
      fvK kindsGggg 3] [],
      photonPerm0 kindsGggg
        [(psK kindsGggg 0 0, psK kindsGggg 3 0),
         (psK kindsGggg 1 0, psK kindsGggg 2 0)]), by decide +kernel⟩,
    ⟨(fermionPermL kindsGggg [fvK kindsGggg 0, fvK kindsGggg 2, fvK kindsGggg 1,
      fvK kindsGggg 3] [],
      photonPerm0 kindsGggg
        [(psK kindsGggg 0 0, psK kindsGggg 1 0),
         (psK kindsGggg 2 0, psK kindsGggg 3 0)]), by decide +kernel⟩,
    ⟨(fermionPermL kindsGggg [fvK kindsGggg 0, fvK kindsGggg 2, fvK kindsGggg 1,
      fvK kindsGggg 3] [],
      photonPerm0 kindsGggg
        [(psK kindsGggg 0 0, psK kindsGggg 3 0),
         (psK kindsGggg 1 0, psK kindsGggg 2 0)]), by decide +kernel⟩,
    ⟨(fermionPermL kindsGggg [fvK kindsGggg 0, fvK kindsGggg 3] [[fvK kindsGggg 1,
      fvK kindsGggg 2]],
      photonPerm0 kindsGggg
        [(psK kindsGggg 0 0, psK kindsGggg 1 0),
         (psK kindsGggg 2 0, psK kindsGggg 3 0)]), by decide +kernel⟩,
    ⟨(fermionPermL kindsGggg [fvK kindsGggg 0, fvK kindsGggg 3] [[fvK kindsGggg 1,
      fvK kindsGggg 2]],
      photonPerm0 kindsGggg
        [(psK kindsGggg 0 0, psK kindsGggg 2 0),
         (psK kindsGggg 1 0, psK kindsGggg 3 0)]), by decide +kernel⟩,
    ⟨(fermionPermL kindsGggg [fvK kindsGggg 1, fvK kindsGggg 0, fvK kindsGggg 2,
      fvK kindsGggg 3] [],
      photonPerm0 kindsGggg
        [(psK kindsGggg 0 0, psK kindsGggg 2 0),
         (psK kindsGggg 1 0, psK kindsGggg 3 0)]), by decide +kernel⟩,
    ⟨(fermionPermL kindsGggg [fvK kindsGggg 1, fvK kindsGggg 0, fvK kindsGggg 2,
      fvK kindsGggg 3] [],
      photonPerm0 kindsGggg
        [(psK kindsGggg 0 0, psK kindsGggg 3 0),
         (psK kindsGggg 1 0, psK kindsGggg 2 0)]), by decide +kernel⟩,
    ⟨(fermionPermL kindsGggg [fvK kindsGggg 2, fvK kindsGggg 3] [[fvK kindsGggg 0,
      fvK kindsGggg 1]],
      photonPerm0 kindsGggg
        [(psK kindsGggg 0 0, psK kindsGggg 2 0),
         (psK kindsGggg 1 0, psK kindsGggg 3 0)]), by decide +kernel⟩,
    ⟨(fermionPermL kindsGggg [fvK kindsGggg 2, fvK kindsGggg 3] [[fvK kindsGggg 0,
      fvK kindsGggg 1]],
      photonPerm0 kindsGggg
        [(psK kindsGggg 0 0, psK kindsGggg 3 0),
         (psK kindsGggg 1 0, psK kindsGggg 2 0)]), by decide +kernel⟩,
    ⟨(fermionPermL kindsGggg [fvK kindsGggg 2, fvK kindsGggg 1, fvK kindsGggg 0,
      fvK kindsGggg 3] [],
      photonPerm0 kindsGggg
        [(psK kindsGggg 0 0, psK kindsGggg 1 0),
         (psK kindsGggg 2 0, psK kindsGggg 3 0)]), by decide +kernel⟩,
    ⟨(fermionPermL kindsGggg [fvK kindsGggg 2, fvK kindsGggg 1, fvK kindsGggg 0,
      fvK kindsGggg 3] [],
      photonPerm0 kindsGggg
        [(psK kindsGggg 0 0, psK kindsGggg 2 0),
         (psK kindsGggg 1 0, psK kindsGggg 3 0)]), by decide +kernel⟩,
    ⟨(fermionPermL kindsGggg [fvK kindsGggg 1, fvK kindsGggg 3] [[fvK kindsGggg 0,
      fvK kindsGggg 2]],
      photonPerm0 kindsGggg
        [(psK kindsGggg 0 0, psK kindsGggg 1 0),
         (psK kindsGggg 2 0, psK kindsGggg 3 0)]), by decide +kernel⟩,
    ⟨(fermionPermL kindsGggg [fvK kindsGggg 1, fvK kindsGggg 3] [[fvK kindsGggg 0,
      fvK kindsGggg 2]],
      photonPerm0 kindsGggg
        [(psK kindsGggg 0 0, psK kindsGggg 3 0),
         (psK kindsGggg 1 0, psK kindsGggg 2 0)]), by decide +kernel⟩,
    ⟨(fermionPermL kindsGggg [fvK kindsGggg 1, fvK kindsGggg 2, fvK kindsGggg 0,
      fvK kindsGggg 3] [],
      photonPerm0 kindsGggg
        [(psK kindsGggg 0 0, psK kindsGggg 1 0),
         (psK kindsGggg 2 0, psK kindsGggg 3 0)]), by decide +kernel⟩,
    ⟨(fermionPermL kindsGggg [fvK kindsGggg 1, fvK kindsGggg 2, fvK kindsGggg 0,
      fvK kindsGggg 3] [],
      photonPerm0 kindsGggg
        [(psK kindsGggg 0 0, psK kindsGggg 2 0),
         (psK kindsGggg 1 0, psK kindsGggg 3 0)]), by decide +kernel⟩,
    ⟨(fermionPermL kindsGggg [fvK kindsGggg 2, fvK kindsGggg 0, fvK kindsGggg 1,
      fvK kindsGggg 3] [],
      photonPerm0 kindsGggg
        [(psK kindsGggg 0 0, psK kindsGggg 1 0),
         (psK kindsGggg 2 0, psK kindsGggg 3 0)]), by decide +kernel⟩,
    ⟨(fermionPermL kindsGggg [fvK kindsGggg 2, fvK kindsGggg 0, fvK kindsGggg 1,
      fvK kindsGggg 3] [],
      photonPerm0 kindsGggg
        [(psK kindsGggg 0 0, psK kindsGggg 3 0),
         (psK kindsGggg 1 0, psK kindsGggg 2 0)]), by decide +kernel⟩]

/-- The 1PI contractions of `gggg`. -/
def onePIGggg : List (Contraction 1 0 kindsGggg) :=
  onePIGgggFirst ++ onePIGgggSecond

theorem onePI_gggg_nodup : (onePIGggg).Nodup := by decide +kernel

/-- The contraction with fermion permutation `σ` and the indexed photon pairing. -/
def withGaugePairing (index : Fin 3)
    (σ : Equiv.Perm (Fin 1 ⊕ Wick.FermionVertex kindsGggg)) : Contraction 1 0 kindsGggg :=
  ⟨(σ, involutionsGggg[index.val]'index.isLt), invs_gggg_invol _ (List.getElem_mem index.isLt)⟩

end QED.GradedProof.SE2

end
