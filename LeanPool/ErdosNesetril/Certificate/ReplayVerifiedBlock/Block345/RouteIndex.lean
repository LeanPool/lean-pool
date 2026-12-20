/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module
meta import LeanPool.ErdosNesetril.Replay.KernelRfl
public import LeanPool.ErdosNesetril.Certificate.ReplayFlagActions.Block345.Routes000
public import LeanPool.ErdosNesetril.Certificate.ReplayFlagActions.Block345.Routes108
public import LeanPool.ErdosNesetril.Certificate.ReplayFlagActions.Block345.RouteCoordinates
public import LeanPool.ErdosNesetril.Certificate.ReplaySizedFlagActions
public import LeanPool.ErdosNesetril.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345.OrbitPages

/-! Index the verified route data for block 345. -/

@[expose] public section

noncomputable section

namespace EN.Certificate.ReplayFlagActions.Block345

open EN.Certificate.ReplayGluingRows.Block345 VerifiedFlagAction

theorem blockIndex_value (index : ℕ) (bound : index < 339) :
    (blockIndex index).val = index := by
  change index % block.flags.size = index
  rw [flagsSize, Nat.mod_eq_of_lt bound]

/-- The first half of the stored route rows. -/
def firstRouteRows : Array (Array (Route 1)) :=
  #[RouteRow000, RouteRow001, RouteRow002, RouteRow003, RouteRow004, RouteRow005, RouteRow006,
    RouteRow007, RouteRow008, RouteRow009, RouteRow010, RouteRow011, RouteRow012, RouteRow013,
    RouteRow014, RouteRow015, RouteRow016, RouteRow017, RouteRow018, RouteRow019, RouteRow020,
    RouteRow021, RouteRow022, RouteRow023, RouteRow024, RouteRow025, RouteRow026, RouteRow027,
    RouteRow028, RouteRow029, RouteRow030, RouteRow031, RouteRow032, RouteRow033, RouteRow034,
    RouteRow035, RouteRow036, RouteRow037, RouteRow038, RouteRow039, RouteRow040, RouteRow041,
    RouteRow042, RouteRow043, RouteRow044, RouteRow045, RouteRow046, RouteRow047, RouteRow048,
    RouteRow049, RouteRow050, RouteRow051, RouteRow052, RouteRow053, RouteRow054, RouteRow055,
    RouteRow056, RouteRow057, RouteRow058, RouteRow059, RouteRow060, RouteRow061, RouteRow062,
    RouteRow063, RouteRow064, RouteRow065, RouteRow066, RouteRow067, RouteRow068, RouteRow069,
    RouteRow070, RouteRow071, RouteRow072, RouteRow073, RouteRow074, RouteRow075, RouteRow076,
    RouteRow077, RouteRow078, RouteRow079, RouteRow080, RouteRow081, RouteRow082, RouteRow083,
    RouteRow084, RouteRow085, RouteRow086, RouteRow087, RouteRow088, RouteRow089, RouteRow090,
    RouteRow091, RouteRow092, RouteRow093, RouteRow094, RouteRow095, RouteRow096, RouteRow097,
    RouteRow098, RouteRow099, RouteRow100, RouteRow101, RouteRow102, RouteRow103, RouteRow104,
    RouteRow105, RouteRow106, RouteRow107, RouteRow108, RouteRow109, RouteRow110, RouteRow111,
    RouteRow112, RouteRow113, RouteRow114, RouteRow115, RouteRow116, RouteRow117, RouteRow118,
    RouteRow119, RouteRow120, RouteRow121, RouteRow122, RouteRow123, RouteRow124, RouteRow125,
    RouteRow126, RouteRow127, RouteRow128, RouteRow129, RouteRow130, RouteRow131, RouteRow132,
    RouteRow133, RouteRow134, RouteRow135, RouteRow136, RouteRow137, RouteRow138, RouteRow139,
    RouteRow140, RouteRow141, RouteRow142, RouteRow143, RouteRow144, RouteRow145, RouteRow146,
    RouteRow147, RouteRow148, RouteRow149, RouteRow150, RouteRow151, RouteRow152, RouteRow153,
    RouteRow154, RouteRow155, RouteRow156, RouteRow157, RouteRow158, RouteRow159, RouteRow160,
    RouteRow161, RouteRow162, RouteRow163, RouteRow164, RouteRow165, RouteRow166, RouteRow167,
    RouteRow168]

/-- The second half of the stored route rows. -/
def finalRouteRows : Array (Array (Route 1)) :=
  #[RouteRow169, RouteRow170, RouteRow171, RouteRow172, RouteRow173, RouteRow174, RouteRow175,
    RouteRow176, RouteRow177, RouteRow178, RouteRow179, RouteRow180, RouteRow181, RouteRow182,
    RouteRow183, RouteRow184, RouteRow185, RouteRow186, RouteRow187, RouteRow188, RouteRow189,
    RouteRow190, RouteRow191, RouteRow192, RouteRow193, RouteRow194, RouteRow195, RouteRow196,
    RouteRow197, RouteRow198, RouteRow199, RouteRow200, RouteRow201, RouteRow202, RouteRow203,
    RouteRow204, RouteRow205, RouteRow206, RouteRow207, RouteRow208, RouteRow209, RouteRow210,
    RouteRow211, RouteRow212, RouteRow213, RouteRow214, RouteRow215, RouteRow216, RouteRow217,
    RouteRow218, RouteRow219, RouteRow220, RouteRow221, RouteRow222, RouteRow223, RouteRow224,
    RouteRow225, RouteRow226, RouteRow227, RouteRow228, RouteRow229, RouteRow230, RouteRow231,
    RouteRow232, RouteRow233, RouteRow234, RouteRow235, RouteRow236, RouteRow237, RouteRow238,
    RouteRow239, RouteRow240, RouteRow241, RouteRow242, RouteRow243, RouteRow244, RouteRow245,
    RouteRow246, RouteRow247, RouteRow248, RouteRow249, RouteRow250, RouteRow251, RouteRow252,
    RouteRow253, RouteRow254, RouteRow255, RouteRow256, RouteRow257, RouteRow258, RouteRow259,
    RouteRow260, RouteRow261, RouteRow262, RouteRow263, RouteRow264, RouteRow265, RouteRow266,
    RouteRow267, RouteRow268, RouteRow269, RouteRow270, RouteRow271, RouteRow272, RouteRow273,
    RouteRow274, RouteRow275, RouteRow276, RouteRow277, RouteRow278, RouteRow279, RouteRow280,
    RouteRow281, RouteRow282, RouteRow283, RouteRow284, RouteRow285, RouteRow286, RouteRow287,
    RouteRow288, RouteRow289, RouteRow290, RouteRow291, RouteRow292, RouteRow293, RouteRow294,
    RouteRow295, RouteRow296, RouteRow297, RouteRow298, RouteRow299, RouteRow300, RouteRow301,
    RouteRow302, RouteRow303, RouteRow304, RouteRow305, RouteRow306, RouteRow307, RouteRow308,
    RouteRow309, RouteRow310, RouteRow311, RouteRow312, RouteRow313, RouteRow314, RouteRow315,
    RouteRow316, RouteRow317, RouteRow318, RouteRow319, RouteRow320, RouteRow321, RouteRow322,
    RouteRow323, RouteRow324, RouteRow325, RouteRow326, RouteRow327, RouteRow328, RouteRow329,
    RouteRow330, RouteRow331, RouteRow332, RouteRow333, RouteRow334, RouteRow335, RouteRow336,
    RouteRow337, RouteRow338]

/-- The full route arrays indexed by flag-pair row. -/
def routesByRow : Array (Array (Route 1)) := firstRouteRows ++ finalRouteRows

private theorem firstRouteRows_size : firstRouteRows.size = 169 := by
  checked_rfl

/-- Read a row from its contiguous part of the route table. -/
def lookupRouteRow (i : Fin 339) : Array (Route 1) :=
  (if i.val < 169 then firstRouteRows[i.val]? else finalRouteRows[i.val - 169]?).getD #[]

theorem lookupRouteRow_eq (i : Fin 339) :
    lookupRouteRow i = routesByRow[i.val]?.getD #[] := by
  rw [lookupRouteRow, routesByRow, Array.getElem?_append, firstRouteRows_size]

/-- Read the stored action route for the selected flag-pair cell. -/
def routeAt (i j : Fin 339) : Route 1 :=
  (lookupRouteRow i)[j.val - i.val]?.getD default

/-- The representative computed by following the selected flag-pair route. -/
def representativeAt (i j : Fin 339) : Representative block root flagsPresent :=
  pagedRepresentative 32 representativePages fallbackRepresentative (routeAt i j)

/-- Read the canonical keys of the selected representative. -/
def keys (i j : Fin 339) : List PatternKey :=
  ReplayOrbitCoefficients.Generated.Block345.orbitKeys (routeAt i j).representative

private theorem representativeKeys_ignoreMoves {certificate : CertificateBlock} {r : TypeKey}
    {present : ∀ i : Fin certificate.flags.size, (decodeFlag r certificate.flags[i.val]).isSome}
    (pages : Array (RepresentativePage certificate r present))
    (fallback : Representative certificate r present) (route : Route 1) :
    (pagedRepresentative 32 pages fallback (⟨route.representative, []⟩ : Route 1)).keys =
      (pagedRepresentative 32 pages fallback route).keys := rfl

theorem keys_representative (i j : Fin 339) : keys i j = (representativeAt i j).keys :=
  (ReplayOrbitCoefficients.Generated.Block345.orbitKeys_eq (routeAt i j).representative).trans
    (representativeKeys_ignoreMoves representativePages fallbackRepresentative (routeAt i j))

/-- The representative validity condition for an upper-triangular cell. -/
abbrev upperRouteOK (i j : Fin 339) : Prop :=
  gluing (present := flagsPresent) (i.cast flagsSize.symm, j.cast flagsSize.symm) =
    some (keys i j)

theorem indexedRow (i j : Fin 339) (index : ℕ) (row : Array (Route 1))
    (h : i.val ≤ j.val) (valid : index ≤ j.val →
      gluing (present := flagsPresent) (blockIndex index, j.cast flagsSize.symm) =
        some (pagedRepresentative 32 representativePages fallbackRepresentative
          (row[j.val - index]?.getD default)).keys)
    (hi : i.val = index) (hr : lookupRouteRow i = row) : upperRouteOK i j := by
  have hi' : i.cast flagsSize.symm = blockIndex index := by
    exact Fin.ext ((Fin.val_cast flagsSize.symm i).trans
      (hi.trans (blockIndex_value index (hi ▸ i.isLt)).symm))
  unfold upperRouteOK
  rw [keys_representative]
  unfold representativeAt routeAt
  rw [hr, hi, hi']
  exact valid (hi ▸ h)

end EN.Certificate.ReplayFlagActions.Block345
end
