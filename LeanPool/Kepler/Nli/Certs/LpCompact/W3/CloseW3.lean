/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
module

public import LeanPool.Kepler.Nli.Certs.LpCompact.W3.CloseW3Cos
public import LeanPool.Kepler.Nli.Certs.LpCompact.W3.CloseW3Taum

/-!
# Close W3

Kepler.Nli.LpCompact.W3.CloseW3 — Umbrella Export of ALL 24 Wave W3 LP NLI Closures
(21 CosElim + 2 Taum + 1 Global-L0 `4840774900`; the 25th W3 debt `9563139965_d` is closed
with 0 leaves in `CloseW1Free`).

Trust: True Standard Three `[propext, Classical.choice, Quot.sound]`,
zero `sorry` / `admit` / `axiom` / `native_decide`.
-/

@[expose] public section

namespace Kepler.Nli.LpCompact.W3.CloseW3

open Kepler.Assembly (lpIneqProp lpIneqIds)


theorem nliLp_3137600529 : lpIneqProp "3137600529" := by
  unfold lpIneqProp
  rw [ite_eq_left (by decide : "3137600529" ∈ lpIneqIds)]
  exact Kepler.Nli.LpCompact.W3.lpW3_3137600529

theorem nliLp_6284721194 : lpIneqProp "6284721194" := by
  unfold lpIneqProp
  rw [ite_eq_left (by decide : "6284721194" ∈ lpIneqIds)]
  exact Kepler.Nli.LpCompact.W3.lpW3_6284721194

theorem nliLp_6725783616 : lpIneqProp "6725783616" := by
  unfold lpIneqProp
  rw [ite_eq_left (by decide : "6725783616" ∈ lpIneqIds)]
  exact Kepler.Nli.LpCompact.W3.lpW3_6725783616

theorem nliLp_7316455966 : lpIneqProp "7316455966" := by
  unfold lpIneqProp
  rw [ite_eq_left (by decide : "7316455966" ∈ lpIneqIds)]
  exact Kepler.Nli.LpCompact.W3.lpW3_7316455966

theorem nliLp_9641946727 : lpIneqProp "9641946727" := by
  unfold lpIneqProp
  rw [ite_eq_left (by decide : "9641946727" ∈ lpIneqIds)]
  exact Kepler.Nli.LpCompact.W3.lpW3_9641946727

theorem nliLp_1894886027 : lpIneqProp "1894886027" := by
  unfold lpIneqProp
  rw [ite_eq_left (by decide : "1894886027" ∈ lpIneqIds)]
  exact Kepler.Nli.LpCompact.W3.lpW3_1894886027

theorem nliLp_3872614111 : lpIneqProp "3872614111" := by
  unfold lpIneqProp
  rw [ite_eq_left (by decide : "3872614111" ∈ lpIneqIds)]
  exact Kepler.Nli.LpCompact.W3.lpW3_3872614111

theorem nliLp_1284543870 : lpIneqProp "1284543870" := by
  unfold lpIneqProp
  rw [ite_eq_left (by decide : "1284543870" ∈ lpIneqIds)]
  exact Kepler.Nli.LpCompact.W3.lpW3_1284543870

theorem nliLp_6836427086 : lpIneqProp "6836427086" := by
  unfold lpIneqProp
  rw [ite_eq_left (by decide : "6836427086" ∈ lpIneqIds)]
  exact Kepler.Nli.LpCompact.W3.lpW3_6836427086

theorem nliLp_7863247282 : lpIneqProp "7863247282" := by
  unfold lpIneqProp
  rw [ite_eq_left (by decide : "7863247282" ∈ lpIneqIds)]
  exact Kepler.Nli.LpCompact.W3.lpW3_7863247282

theorem nliLp_5760733457 : lpIneqProp "5760733457" := by
  unfold lpIneqProp
  rw [ite_eq_left (by decide : "5760733457" ∈ lpIneqIds)]
  exact Kepler.Nli.LpCompact.W3.lpW3_5760733457

theorem nliLp_5000076558 : lpIneqProp "5000076558" := by
  unfold lpIneqProp
  rw [ite_eq_left (by decide : "5000076558" ∈ lpIneqIds)]
  exact Kepler.Nli.LpCompact.W3.lpW3_5000076558

theorem nliLp_9414951439 : lpIneqProp "9414951439" := by
  unfold lpIneqProp
  rw [ite_eq_left (by decide : "9414951439" ∈ lpIneqIds)]
  exact Kepler.Nli.LpCompact.W3.lpW3_9414951439

theorem nliLp_3526497018 : lpIneqProp "3526497018" := by
  unfold lpIneqProp
  rw [ite_eq_left (by decide : "3526497018" ∈ lpIneqIds)]
  exact Kepler.Nli.LpCompact.W3.lpW3_3526497018

theorem nliLp_4047599236 : lpIneqProp "4047599236" := by
  unfold lpIneqProp
  rw [ite_eq_left (by decide : "4047599236" ∈ lpIneqIds)]
  exact Kepler.Nli.LpCompact.W3.lpW3_4047599236

end Kepler.Nli.LpCompact.W3.CloseW3
