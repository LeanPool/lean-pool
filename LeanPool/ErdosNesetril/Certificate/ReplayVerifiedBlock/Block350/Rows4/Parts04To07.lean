/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module
meta import LeanPool.ErdosNesetril.Replay.KernelRfl
public import LeanPool.ErdosNesetril.Certificate.ReplayVerifiedBlock.Block350.Rows4.RouteIndex

/-! Check the selected gluing row in route slices 4 through 7. -/

@[expose] public section

noncomputable section

namespace EN.Certificate.ReplayFlagActions.Block350

open EN.Certificate.ReplayGluingRows.Block350 VerifiedFlagAction

theorem rowsPart4 (i : Fin (indexSliceWidth 450 (4 : Fin ((450 + 15) / 16))))
    (j : Fin 450) (h : (indexFromSlice (4 : Fin ((450 + 15) / 16)) i).val ≤ j.val) :
    upperRouteOK (indexFromSlice (4 : Fin ((450 + 15) / 16)) i) j := by
  fin_cases i
  · exact indexedRow _ j 64 RouteRow064 h (RouteRow064Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 65 RouteRow065 h (RouteRow065Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 66 RouteRow066 h (RouteRow066Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 67 RouteRow067 h (RouteRow067Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 68 RouteRow068 h (RouteRow068Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 69 RouteRow069 h (RouteRow069Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 70 RouteRow070 h (RouteRow070Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 71 RouteRow071 h (RouteRow071Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 72 RouteRow072 h (RouteRow072Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 73 RouteRow073 h (RouteRow073Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 74 RouteRow074 h (RouteRow074Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 75 RouteRow075 h (RouteRow075Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 76 RouteRow076 h (RouteRow076Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 77 RouteRow077 h (RouteRow077Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 78 RouteRow078 h (RouteRow078Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 79 RouteRow079 h (RouteRow079Valid j) rfl
      (by checked_rfl)

theorem rowsPart5 (i : Fin (indexSliceWidth 450 (5 : Fin ((450 + 15) / 16))))
    (j : Fin 450) (h : (indexFromSlice (5 : Fin ((450 + 15) / 16)) i).val ≤ j.val) :
    upperRouteOK (indexFromSlice (5 : Fin ((450 + 15) / 16)) i) j := by
  fin_cases i
  · exact indexedRow _ j 80 RouteRow080 h (RouteRow080Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 81 RouteRow081 h (RouteRow081Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 82 RouteRow082 h (RouteRow082Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 83 RouteRow083 h (RouteRow083Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 84 RouteRow084 h (RouteRow084Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 85 RouteRow085 h (RouteRow085Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 86 RouteRow086 h (RouteRow086Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 87 RouteRow087 h (RouteRow087Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 88 RouteRow088 h (RouteRow088Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 89 RouteRow089 h (RouteRow089Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 90 RouteRow090 h (RouteRow090Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 91 RouteRow091 h (RouteRow091Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 92 RouteRow092 h (RouteRow092Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 93 RouteRow093 h (RouteRow093Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 94 RouteRow094 h (RouteRow094Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 95 RouteRow095 h (RouteRow095Valid j) rfl
      (by checked_rfl)

theorem rowsPart6 (i : Fin (indexSliceWidth 450 (6 : Fin ((450 + 15) / 16))))
    (j : Fin 450) (h : (indexFromSlice (6 : Fin ((450 + 15) / 16)) i).val ≤ j.val) :
    upperRouteOK (indexFromSlice (6 : Fin ((450 + 15) / 16)) i) j := by
  fin_cases i
  · exact indexedRow _ j 96 RouteRow096 h (RouteRow096Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 97 RouteRow097 h (RouteRow097Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 98 RouteRow098 h (RouteRow098Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 99 RouteRow099 h (RouteRow099Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 100 RouteRow100 h (RouteRow100Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 101 RouteRow101 h (RouteRow101Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 102 RouteRow102 h (RouteRow102Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 103 RouteRow103 h (RouteRow103Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 104 RouteRow104 h (RouteRow104Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 105 RouteRow105 h (RouteRow105Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 106 RouteRow106 h (RouteRow106Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 107 RouteRow107 h (RouteRow107Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 108 RouteRow108 h (RouteRow108Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 109 RouteRow109 h (RouteRow109Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 110 RouteRow110 h (RouteRow110Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 111 RouteRow111 h (RouteRow111Valid j) rfl
      (by checked_rfl)

theorem rowsPart7 (i : Fin (indexSliceWidth 450 (7 : Fin ((450 + 15) / 16))))
    (j : Fin 450) (h : (indexFromSlice (7 : Fin ((450 + 15) / 16)) i).val ≤ j.val) :
    upperRouteOK (indexFromSlice (7 : Fin ((450 + 15) / 16)) i) j := by
  fin_cases i
  · exact indexedRow _ j 112 RouteRow112 h (RouteRow112Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 113 RouteRow113 h (RouteRow113Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 114 RouteRow114 h (RouteRow114Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 115 RouteRow115 h (RouteRow115Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 116 RouteRow116 h (RouteRow116Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 117 RouteRow117 h (RouteRow117Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 118 RouteRow118 h (RouteRow118Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 119 RouteRow119 h (RouteRow119Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 120 RouteRow120 h (RouteRow120Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 121 RouteRow121 h (RouteRow121Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 122 RouteRow122 h (RouteRow122Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 123 RouteRow123 h (RouteRow123Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 124 RouteRow124 h (RouteRow124Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 125 RouteRow125 h (RouteRow125Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 126 RouteRow126 h (RouteRow126Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 127 RouteRow127 h (RouteRow127Valid j) rfl
      (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block350

end
