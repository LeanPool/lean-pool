/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module
meta import LeanPool.ErdosNesetril.Replay.KernelRfl
public import LeanPool.ErdosNesetril.Certificate.ReplayVerifiedBlock.Block350.Rows4.RouteIndex

/-! Check the selected gluing row in route slices 12 through 15. -/

@[expose] public section

noncomputable section

namespace EN.Certificate.ReplayFlagActions.Block350

open EN.Certificate.ReplayGluingRows.Block350 VerifiedFlagAction

theorem rowsPart12 (i : Fin (indexSliceWidth 450 (12 : Fin ((450 + 15) / 16))))
    (j : Fin 450) (h : (indexFromSlice (12 : Fin ((450 + 15) / 16)) i).val ≤ j.val) :
    upperRouteOK (indexFromSlice (12 : Fin ((450 + 15) / 16)) i) j := by
  fin_cases i
  · exact indexedRow _ j 192 RouteRow192 h (RouteRow192Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 193 RouteRow193 h (RouteRow193Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 194 RouteRow194 h (RouteRow194Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 195 RouteRow195 h (RouteRow195Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 196 RouteRow196 h (RouteRow196Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 197 RouteRow197 h (RouteRow197Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 198 RouteRow198 h (RouteRow198Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 199 RouteRow199 h (RouteRow199Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 200 RouteRow200 h (RouteRow200Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 201 RouteRow201 h (RouteRow201Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 202 RouteRow202 h (RouteRow202Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 203 RouteRow203 h (RouteRow203Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 204 RouteRow204 h (RouteRow204Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 205 RouteRow205 h (RouteRow205Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 206 RouteRow206 h (RouteRow206Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 207 RouteRow207 h (RouteRow207Valid j) rfl
      (by checked_rfl)

theorem rowsPart13 (i : Fin (indexSliceWidth 450 (13 : Fin ((450 + 15) / 16))))
    (j : Fin 450) (h : (indexFromSlice (13 : Fin ((450 + 15) / 16)) i).val ≤ j.val) :
    upperRouteOK (indexFromSlice (13 : Fin ((450 + 15) / 16)) i) j := by
  fin_cases i
  · exact indexedRow _ j 208 RouteRow208 h (RouteRow208Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 209 RouteRow209 h (RouteRow209Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 210 RouteRow210 h (RouteRow210Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 211 RouteRow211 h (RouteRow211Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 212 RouteRow212 h (RouteRow212Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 213 RouteRow213 h (RouteRow213Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 214 RouteRow214 h (RouteRow214Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 215 RouteRow215 h (RouteRow215Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 216 RouteRow216 h (RouteRow216Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 217 RouteRow217 h (RouteRow217Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 218 RouteRow218 h (RouteRow218Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 219 RouteRow219 h (RouteRow219Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 220 RouteRow220 h (RouteRow220Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 221 RouteRow221 h (RouteRow221Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 222 RouteRow222 h (RouteRow222Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 223 RouteRow223 h (RouteRow223Valid j) rfl
      (by checked_rfl)

theorem rowsPart14 (i : Fin (indexSliceWidth 450 (14 : Fin ((450 + 15) / 16))))
    (j : Fin 450) (h : (indexFromSlice (14 : Fin ((450 + 15) / 16)) i).val ≤ j.val) :
    upperRouteOK (indexFromSlice (14 : Fin ((450 + 15) / 16)) i) j := by
  fin_cases i
  · exact indexedRow _ j 224 RouteRow224 h (RouteRow224Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 225 RouteRow225 h (RouteRow225Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 226 RouteRow226 h (RouteRow226Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 227 RouteRow227 h (RouteRow227Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 228 RouteRow228 h (RouteRow228Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 229 RouteRow229 h (RouteRow229Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 230 RouteRow230 h (RouteRow230Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 231 RouteRow231 h (RouteRow231Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 232 RouteRow232 h (RouteRow232Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 233 RouteRow233 h (RouteRow233Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 234 RouteRow234 h (RouteRow234Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 235 RouteRow235 h (RouteRow235Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 236 RouteRow236 h (RouteRow236Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 237 RouteRow237 h (RouteRow237Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 238 RouteRow238 h (RouteRow238Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 239 RouteRow239 h (RouteRow239Valid j) rfl
      (by checked_rfl)

theorem rowsPart15 (i : Fin (indexSliceWidth 450 (15 : Fin ((450 + 15) / 16))))
    (j : Fin 450) (h : (indexFromSlice (15 : Fin ((450 + 15) / 16)) i).val ≤ j.val) :
    upperRouteOK (indexFromSlice (15 : Fin ((450 + 15) / 16)) i) j := by
  fin_cases i
  · exact indexedRow _ j 240 RouteRow240 h (RouteRow240Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 241 RouteRow241 h (RouteRow241Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 242 RouteRow242 h (RouteRow242Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 243 RouteRow243 h (RouteRow243Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 244 RouteRow244 h (RouteRow244Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 245 RouteRow245 h (RouteRow245Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 246 RouteRow246 h (RouteRow246Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 247 RouteRow247 h (RouteRow247Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 248 RouteRow248 h (RouteRow248Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 249 RouteRow249 h (RouteRow249Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 250 RouteRow250 h (RouteRow250Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 251 RouteRow251 h (RouteRow251Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 252 RouteRow252 h (RouteRow252Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 253 RouteRow253 h (RouteRow253Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 254 RouteRow254 h (RouteRow254Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 255 RouteRow255 h (RouteRow255Valid j) rfl
      (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block350

end
