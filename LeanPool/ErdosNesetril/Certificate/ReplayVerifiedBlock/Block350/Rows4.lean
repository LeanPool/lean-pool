/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module
public import LeanPool.ErdosNesetril.Certificate.ReplayOrbitCoefficients.Block350.OrbitPages
public import LeanPool.ErdosNesetril.Certificate.ReplayVerifiedBlock.Block350.Rows4.Parts00To03
public import LeanPool.ErdosNesetril.Certificate.ReplayVerifiedBlock.Block350.Rows4.Parts04To07
public import LeanPool.ErdosNesetril.Certificate.ReplayVerifiedBlock.Block350.Rows4.Parts08To11
public import LeanPool.ErdosNesetril.Certificate.ReplayVerifiedBlock.Block350.Rows4.Parts12To15
public import LeanPool.ErdosNesetril.Certificate.ReplayVerifiedBlock.Block350.Rows4.Parts16To19
public import LeanPool.ErdosNesetril.Certificate.ReplayVerifiedBlock.Block350.Rows4.Parts20To23
public import LeanPool.ErdosNesetril.Certificate.ReplayVerifiedBlock.Block350.Rows4.Parts24To27
public import LeanPool.ErdosNesetril.Certificate.ReplayVerifiedBlock.Block350.Rows4.Parts28To28

/-! Assemble the checked gluing rows for block 350. -/

@[expose] public section

noncomputable section

namespace EN.Certificate.ReplayFlagActions.Block350

open EN.Certificate.ReplayGluingRows.Block350 VerifiedFlagAction

theorem routesOK : ∀ i j : Fin 450, i ≤ j → upperRouteOK i j := by
  apply forallFin_of_slices
  intro part
  fin_cases part
  · exact fun i j h => rowsPart0 i j h
  · exact fun i j h => rowsPart1 i j h
  · exact fun i j h => rowsPart2 i j h
  · exact fun i j h => rowsPart3 i j h
  · exact fun i j h => rowsPart4 i j h
  · exact fun i j h => rowsPart5 i j h
  · exact fun i j h => rowsPart6 i j h
  · exact fun i j h => rowsPart7 i j h
  · exact fun i j h => rowsPart8 i j h
  · exact fun i j h => rowsPart9 i j h
  · exact fun i j h => rowsPart10 i j h
  · exact fun i j h => rowsPart11 i j h
  · exact fun i j h => rowsPart12 i j h
  · exact fun i j h => rowsPart13 i j h
  · exact fun i j h => rowsPart14 i j h
  · exact fun i j h => rowsPart15 i j h
  · exact fun i j h => rowsPart16 i j h
  · exact fun i j h => rowsPart17 i j h
  · exact fun i j h => rowsPart18 i j h
  · exact fun i j h => rowsPart19 i j h
  · exact fun i j h => rowsPart20 i j h
  · exact fun i j h => rowsPart21 i j h
  · exact fun i j h => rowsPart22 i j h
  · exact fun i j h => rowsPart23 i j h
  · exact fun i j h => rowsPart24 i j h
  · exact fun i j h => rowsPart25 i j h
  · exact fun i j h => rowsPart26 i j h
  · exact fun i j h => rowsPart27 i j h
  · exact fun i j h => rowsPart28 i j h

/-- The canonical serialization keys for the specified pair of flags. -/
def keys (i j : Fin 450) : List PatternKey :=
  ReplayOrbitCoefficients.Block350.orbitKeys (routeAt i j).representative

private theorem representativeKeys_ignoreMoves {certificate : CertificateBlock} {r : TypeKey}
    {present : ∀ i : Fin certificate.flags.size, (decodeFlag r certificate.flags[i.val]).isSome}
    (pages : Array (RepresentativePage certificate r present))
    (fallback : Representative certificate r present) (route : Route 2) :
    (pagedRepresentative 32 pages fallback (⟨route.representative, []⟩ : Route 2)).keys =
      (pagedRepresentative 32 pages fallback route).keys := rfl

theorem keys_representative (i j : Fin 450) : keys i j = (representativeAt i j).keys :=
  (ReplayOrbitCoefficients.Block350.orbitKeys_eq (routeAt i j).representative).trans
    (representativeKeys_ignoreMoves representativePages fallbackRepresentative (routeAt i j))

theorem keys_eq (i j : Fin 450) (h : i ≤ j) :
    gluing (present := flagsPresent) (i.cast flagsSize.symm, j.cast flagsSize.symm) =
      some (keys i j) := by
  rw [keys_representative]
  exact routesOK i j h

end EN.Certificate.ReplayFlagActions.Block350

end
