/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
module

public import LeanPool.Kepler.Nli.Certs.LpCompact.CloseW1Free
public import LeanPool.Kepler.Nli.Certs.LpCompact.CloseW1Cos
public import LeanPool.Kepler.Nli.Certs.LpCompact.CloseW1Shared
public import LeanPool.Kepler.Nli.Certs.LpCompact.CloseW1Simplex
public import LeanPool.Kepler.Nli.Certs.LpCompact.CloseW1Taum

/-!
# Close W1

Kepler.Nli.LpCompact.CloseW1 — Umbrella Export of ALL 41 Wave W1 + Bonus LP NLI Closures.

Closes 40 Wave W1 LP debts + 1 cross-family 0-leaf W3 bonus (`9563139965_d`),
exporting each as `Kepler.Nli.LpCompact.CloseW1.<decl> : lpIneqProp "<id>"`.
Trust: True Standard Three `[propext, Classical.choice, Quot.sound]`,
zero `sorry` / `admit` / `axiom` / `native_decide`.
-/

@[expose] public section

namespace Kepler.Nli.LpCompact.CloseW1

open Kepler.Assembly (lpIneqProp lpIneqIds)


theorem nliLp_1085358243 : lpIneqProp "1085358243" := by
  unfold lpIneqProp
  rw [ite_eq_left (by decide : "1085358243" ∈ lpIneqIds)]
  exact lpW1_1085358243

theorem nliLp_1395142356 : lpIneqProp "1395142356" := by
  unfold lpIneqProp
  rw [ite_eq_left (by decide : "1395142356" ∈ lpIneqIds)]
  exact lpW1_1395142356

theorem nliLp_1642527039 : lpIneqProp "1642527039" := by
  unfold lpIneqProp
  rw [ite_eq_left (by decide : "1642527039" ∈ lpIneqIds)]
  exact lpW1_1642527039

theorem nliLp_2390583444 : lpIneqProp "2390583444" := by
  unfold lpIneqProp
  rw [ite_eq_left (by decide : "2390583444" ∈ lpIneqIds)]
  exact lpW1_2390583444

theorem nliLp_3020140039 : lpIneqProp "3020140039" := by
  unfold lpIneqProp
  rw [ite_eq_left (by decide : "3020140039" ∈ lpIneqIds)]
  exact lpW1_3020140039

theorem nliLp_3318775219 : lpIneqProp "3318775219" := by
  unfold lpIneqProp
  rw [ite_eq_left (by decide : "3318775219" ∈ lpIneqIds)]
  exact lpW1_3318775219

theorem nliLp_3636849632 : lpIneqProp "3636849632" := by
  unfold lpIneqProp
  rw [ite_eq_left (by decide : "3636849632" ∈ lpIneqIds)]
  exact lpW1_3636849632

theorem nliLp_4491491732 : lpIneqProp "4491491732" := by
  unfold lpIneqProp
  rw [ite_eq_left (by decide : "4491491732" ∈ lpIneqIds)]
  exact lpW1_4491491732

theorem nliLp_4750199435 : lpIneqProp "4750199435" := by
  unfold lpIneqProp
  rw [ite_eq_left (by decide : "4750199435" ∈ lpIneqIds)]
  exact lpW1_4750199435

theorem nliLp_5756588587 : lpIneqProp "5756588587" := by
  unfold lpIneqProp
  rw [ite_eq_left (by decide : "5756588587" ∈ lpIneqIds)]
  exact lpW1_5756588587

theorem nliLp_5835568093 : lpIneqProp "5835568093" := by
  unfold lpIneqProp
  rw [ite_eq_left (by decide : "5835568093" ∈ lpIneqIds)]
  exact lpW1_5835568093

theorem nliLp_5943578801 : lpIneqProp "5943578801" := by
  unfold lpIneqProp
  rw [ite_eq_left (by decide : "5943578801" ∈ lpIneqIds)]
  exact lpW1_5943578801

theorem nliLp_6988401556 : lpIneqProp "6988401556" := by
  unfold lpIneqProp
  rw [ite_eq_left (by decide : "6988401556" ∈ lpIneqIds)]
  exact lpW1_6988401556

theorem nliLp_7291663656 : lpIneqProp "7291663656" := by
  unfold lpIneqProp
  rw [ite_eq_left (by decide : "7291663656" ∈ lpIneqIds)]
  exact lpW1_7291663656

theorem nliLp_8082208587 : lpIneqProp "8082208587" := by
  unfold lpIneqProp
  rw [ite_eq_left (by decide : "8082208587" ∈ lpIneqIds)]
  exact lpW1_8082208587

theorem nliLp_9229542852 : lpIneqProp "9229542852" := by
  unfold lpIneqProp
  rw [ite_eq_left (by decide : "9229542852" ∈ lpIneqIds)]
  exact lpW1_9229542852

theorem nliLp_9922699028 : lpIneqProp "9922699028" := by
  unfold lpIneqProp
  rw [ite_eq_left (by decide : "9922699028" ∈ lpIneqIds)]
  exact lpW1_9922699028

theorem nliLp_9995621667 : lpIneqProp "9995621667" := by
  unfold lpIneqProp
  rw [ite_eq_left (by decide : "9995621667" ∈ lpIneqIds)]
  exact lpW1_9995621667

end Kepler.Nli.LpCompact.CloseW1
