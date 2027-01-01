/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module
meta import LeanPool.ErdosNesetril.Replay.KernelRfl
public import LeanPool.ErdosNesetril.Certificate.ReplayVerifiedBlock.Block350.Rows4.RouteIndex

/-! Check the selected gluing row in route slices 16 through 19. -/

@[expose] public section

noncomputable section

namespace EN.Certificate.ReplayFlagActions.Block350

open EN.Certificate.ReplayGluingRows.Block350 VerifiedFlagAction

theorem rowsPart16 (i : Fin (indexSliceWidth 450 (16 : Fin ((450 + 15) / 16))))
    (j : Fin 450) (h : (indexFromSlice (16 : Fin ((450 + 15) / 16)) i).val ≤ j.val) :
    upperRouteOK (indexFromSlice (16 : Fin ((450 + 15) / 16)) i) j := by
  fin_cases i
  · exact indexedRow _ j 256 RouteRow256 h (RouteRow256Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 257 RouteRow257 h (RouteRow257Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 258 RouteRow258 h (RouteRow258Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 259 RouteRow259 h (RouteRow259Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 260 RouteRow260 h (RouteRow260Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 261 RouteRow261 h (RouteRow261Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 262 RouteRow262 h (RouteRow262Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 263 RouteRow263 h (RouteRow263Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 264 RouteRow264 h (RouteRow264Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 265 RouteRow265 h (RouteRow265Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 266 RouteRow266 h (RouteRow266Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 267 RouteRow267 h (RouteRow267Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 268 RouteRow268 h (RouteRow268Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 269 RouteRow269 h (RouteRow269Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 270 RouteRow270 h (RouteRow270Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 271 RouteRow271 h (RouteRow271Valid j) rfl
      (by checked_rfl)

theorem rowsPart17 (i : Fin (indexSliceWidth 450 (17 : Fin ((450 + 15) / 16))))
    (j : Fin 450) (h : (indexFromSlice (17 : Fin ((450 + 15) / 16)) i).val ≤ j.val) :
    upperRouteOK (indexFromSlice (17 : Fin ((450 + 15) / 16)) i) j := by
  fin_cases i
  · exact indexedRow _ j 272 RouteRow272 h (RouteRow272Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 273 RouteRow273 h (RouteRow273Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 274 RouteRow274 h (RouteRow274Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 275 RouteRow275 h (RouteRow275Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 276 RouteRow276 h (RouteRow276Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 277 RouteRow277 h (RouteRow277Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 278 RouteRow278 h (RouteRow278Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 279 RouteRow279 h (RouteRow279Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 280 RouteRow280 h (RouteRow280Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 281 RouteRow281 h (RouteRow281Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 282 RouteRow282 h (RouteRow282Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 283 RouteRow283 h (RouteRow283Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 284 RouteRow284 h (RouteRow284Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 285 RouteRow285 h (RouteRow285Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 286 RouteRow286 h (RouteRow286Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 287 RouteRow287 h (RouteRow287Valid j) rfl
      (by checked_rfl)

theorem rowsPart18 (i : Fin (indexSliceWidth 450 (18 : Fin ((450 + 15) / 16))))
    (j : Fin 450) (h : (indexFromSlice (18 : Fin ((450 + 15) / 16)) i).val ≤ j.val) :
    upperRouteOK (indexFromSlice (18 : Fin ((450 + 15) / 16)) i) j := by
  fin_cases i
  · exact indexedRow _ j 288 RouteRow288 h (RouteRow288Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 289 RouteRow289 h (RouteRow289Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 290 RouteRow290 h (RouteRow290Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 291 RouteRow291 h (RouteRow291Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 292 RouteRow292 h (RouteRow292Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 293 RouteRow293 h (RouteRow293Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 294 RouteRow294 h (RouteRow294Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 295 RouteRow295 h (RouteRow295Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 296 RouteRow296 h (RouteRow296Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 297 RouteRow297 h (RouteRow297Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 298 RouteRow298 h (RouteRow298Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 299 RouteRow299 h (RouteRow299Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 300 RouteRow300 h (RouteRow300Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 301 RouteRow301 h (RouteRow301Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 302 RouteRow302 h (RouteRow302Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 303 RouteRow303 h (RouteRow303Valid j) rfl
      (by checked_rfl)

theorem rowsPart19 (i : Fin (indexSliceWidth 450 (19 : Fin ((450 + 15) / 16))))
    (j : Fin 450) (h : (indexFromSlice (19 : Fin ((450 + 15) / 16)) i).val ≤ j.val) :
    upperRouteOK (indexFromSlice (19 : Fin ((450 + 15) / 16)) i) j := by
  fin_cases i
  · exact indexedRow _ j 304 RouteRow304 h (RouteRow304Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 305 RouteRow305 h (RouteRow305Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 306 RouteRow306 h (RouteRow306Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 307 RouteRow307 h (RouteRow307Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 308 RouteRow308 h (RouteRow308Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 309 RouteRow309 h (RouteRow309Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 310 RouteRow310 h (RouteRow310Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 311 RouteRow311 h (RouteRow311Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 312 RouteRow312 h (RouteRow312Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 313 RouteRow313 h (RouteRow313Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 314 RouteRow314 h (RouteRow314Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 315 RouteRow315 h (RouteRow315Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 316 RouteRow316 h (RouteRow316Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 317 RouteRow317 h (RouteRow317Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 318 RouteRow318 h (RouteRow318Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 319 RouteRow319 h (RouteRow319Valid j) rfl
      (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block350

end
