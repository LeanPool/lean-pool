/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module
meta import LeanPool.ErdosNesetril.Replay.KernelRfl
public import LeanPool.ErdosNesetril.Certificate.ReplayVerifiedBlock.Block350.Rows4.RouteIndex

/-! Check the selected gluing row in route slices 8 through 11. -/

@[expose] public section

noncomputable section

namespace EN.Certificate.ReplayFlagActions.Block350

open EN.Certificate.ReplayGluingRows.Block350 VerifiedFlagAction

theorem rowsPart8 (i : Fin (indexSliceWidth 450 (8 : Fin ((450 + 15) / 16))))
    (j : Fin 450) (h : (indexFromSlice (8 : Fin ((450 + 15) / 16)) i).val ≤ j.val) :
    upperRouteOK (indexFromSlice (8 : Fin ((450 + 15) / 16)) i) j := by
  fin_cases i
  · exact indexedRow _ j 128 RouteRow128 h (RouteRow128Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 129 RouteRow129 h (RouteRow129Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 130 RouteRow130 h (RouteRow130Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 131 RouteRow131 h (RouteRow131Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 132 RouteRow132 h (RouteRow132Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 133 RouteRow133 h (RouteRow133Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 134 RouteRow134 h (RouteRow134Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 135 RouteRow135 h (RouteRow135Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 136 RouteRow136 h (RouteRow136Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 137 RouteRow137 h (RouteRow137Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 138 RouteRow138 h (RouteRow138Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 139 RouteRow139 h (RouteRow139Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 140 RouteRow140 h (RouteRow140Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 141 RouteRow141 h (RouteRow141Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 142 RouteRow142 h (RouteRow142Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 143 RouteRow143 h (RouteRow143Valid j) rfl
      (by checked_rfl)

theorem rowsPart9 (i : Fin (indexSliceWidth 450 (9 : Fin ((450 + 15) / 16))))
    (j : Fin 450) (h : (indexFromSlice (9 : Fin ((450 + 15) / 16)) i).val ≤ j.val) :
    upperRouteOK (indexFromSlice (9 : Fin ((450 + 15) / 16)) i) j := by
  fin_cases i
  · exact indexedRow _ j 144 RouteRow144 h (RouteRow144Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 145 RouteRow145 h (RouteRow145Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 146 RouteRow146 h (RouteRow146Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 147 RouteRow147 h (RouteRow147Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 148 RouteRow148 h (RouteRow148Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 149 RouteRow149 h (RouteRow149Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 150 RouteRow150 h (RouteRow150Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 151 RouteRow151 h (RouteRow151Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 152 RouteRow152 h (RouteRow152Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 153 RouteRow153 h (RouteRow153Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 154 RouteRow154 h (RouteRow154Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 155 RouteRow155 h (RouteRow155Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 156 RouteRow156 h (RouteRow156Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 157 RouteRow157 h (RouteRow157Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 158 RouteRow158 h (RouteRow158Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 159 RouteRow159 h (RouteRow159Valid j) rfl
      (by checked_rfl)

theorem rowsPart10 (i : Fin (indexSliceWidth 450 (10 : Fin ((450 + 15) / 16))))
    (j : Fin 450) (h : (indexFromSlice (10 : Fin ((450 + 15) / 16)) i).val ≤ j.val) :
    upperRouteOK (indexFromSlice (10 : Fin ((450 + 15) / 16)) i) j := by
  fin_cases i
  · exact indexedRow _ j 160 RouteRow160 h (RouteRow160Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 161 RouteRow161 h (RouteRow161Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 162 RouteRow162 h (RouteRow162Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 163 RouteRow163 h (RouteRow163Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 164 RouteRow164 h (RouteRow164Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 165 RouteRow165 h (RouteRow165Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 166 RouteRow166 h (RouteRow166Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 167 RouteRow167 h (RouteRow167Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 168 RouteRow168 h (RouteRow168Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 169 RouteRow169 h (RouteRow169Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 170 RouteRow170 h (RouteRow170Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 171 RouteRow171 h (RouteRow171Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 172 RouteRow172 h (RouteRow172Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 173 RouteRow173 h (RouteRow173Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 174 RouteRow174 h (RouteRow174Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 175 RouteRow175 h (RouteRow175Valid j) rfl
      (by checked_rfl)

theorem rowsPart11 (i : Fin (indexSliceWidth 450 (11 : Fin ((450 + 15) / 16))))
    (j : Fin 450) (h : (indexFromSlice (11 : Fin ((450 + 15) / 16)) i).val ≤ j.val) :
    upperRouteOK (indexFromSlice (11 : Fin ((450 + 15) / 16)) i) j := by
  fin_cases i
  · exact indexedRow _ j 176 RouteRow176 h (RouteRow176Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 177 RouteRow177 h (RouteRow177Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 178 RouteRow178 h (RouteRow178Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 179 RouteRow179 h (RouteRow179Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 180 RouteRow180 h (RouteRow180Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 181 RouteRow181 h (RouteRow181Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 182 RouteRow182 h (RouteRow182Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 183 RouteRow183 h (RouteRow183Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 184 RouteRow184 h (RouteRow184Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 185 RouteRow185 h (RouteRow185Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 186 RouteRow186 h (RouteRow186Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 187 RouteRow187 h (RouteRow187Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 188 RouteRow188 h (RouteRow188Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 189 RouteRow189 h (RouteRow189Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 190 RouteRow190 h (RouteRow190Valid j) rfl
      (by checked_rfl)
  · exact indexedRow _ j 191 RouteRow191 h (RouteRow191Valid j) rfl
      (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block350

end
