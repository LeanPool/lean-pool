/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
module

public import LeanPool.Kepler.Nli.Certs.LpCompact.W2.CloseW2Cos
public import LeanPool.Kepler.Nli.Certs.LpCompact.W2.CloseW2Rhazim
public import LeanPool.Kepler.Nli.Certs.LpCompact.W2.CloseW2Sol
public import LeanPool.Kepler.Nli.Certs.LpCompact.W2.CloseW2Taum

/-!
# Close W2

Kepler.Nli.LpCompact.W2.CloseW2 — Umbrella Export of ALL 18 Wave W2 LP NLI Closures.

Exports every theorem under `Kepler.Nli.LpCompact.W2.CloseW2.<decl>` with exact type
`lpIneqProp "<id>"` (definitionally equal to `CertifiedIneqHolds "<id>"` in `Nli.lean`),
enabling a 1-line `:= Kepler.Nli.LpCompact.W2.CloseW2.<decl>` replacement per theorem.

Trust: True Standard Three `[propext, Classical.choice, Quot.sound]`,
zero `sorry` / `admit` / `axiom` / `native_decide`.
-/

@[expose] public section

namespace Kepler.Nli.LpCompact.W2.CloseW2

open Kepler.Assembly (lpIneqProp lpIneqIds)


theorem nliLp_8248508703 : lpIneqProp "8248508703" := by
  unfold lpIneqProp
  rw [ite_eq_left (by decide : "8248508703" ∈ lpIneqIds)]
  exact Kepler.Nli.LpCompact.W2.lpW2_8248508703

theorem nliLp_9251360200 : lpIneqProp "9251360200" := by
  unfold lpIneqProp
  rw [ite_eq_left (by decide : "9251360200" ∈ lpIneqIds)]
  exact Kepler.Nli.LpCompact.W2.lpW2_9251360200

theorem nliLp_7394240696 : lpIneqProp "7394240696" := by
  unfold lpIneqProp
  rw [ite_eq_left (by decide : "7394240696" ∈ lpIneqIds)]
  exact Kepler.Nli.LpCompact.W2.lpW2_7394240696

theorem nliLp_5957966880 : lpIneqProp "5957966880" := by
  unfold lpIneqProp
  rw [ite_eq_left (by decide : "5957966880" ∈ lpIneqIds)]
  exact Kepler.Nli.LpCompact.W2.lpW2_5957966880

theorem nliLp_7409690040 : lpIneqProp "7409690040" := by
  unfold lpIneqProp
  rw [ite_eq_left (by decide : "7409690040" ∈ lpIneqIds)]
  exact Kepler.Nli.LpCompact.W2.lpW2_7409690040

theorem nliLp_1550635295 : lpIneqProp "1550635295" := by
  unfold lpIneqProp
  rw [ite_eq_left (by decide : "1550635295" ∈ lpIneqIds)]
  exact Kepler.Nli.LpCompact.W2.lpW2_1550635295

theorem nliLp_6410081357 : lpIneqProp "6410081357" := by
  unfold lpIneqProp
  rw [ite_eq_left (by decide : "6410081357" ∈ lpIneqIds)]
  exact Kepler.Nli.LpCompact.W2.lpW2_6410081357

theorem nliLp_6987934000 : lpIneqProp "6987934000" := by
  unfold lpIneqProp
  rw [ite_eq_left (by decide : "6987934000" ∈ lpIneqIds)]
  exact Kepler.Nli.LpCompact.W2.lpW2_6987934000

theorem nliLp_4306175952 : lpIneqProp "4306175952" := by
  unfold lpIneqProp
  rw [ite_eq_left (by decide : "4306175952" ∈ lpIneqIds)]
  exact Kepler.Nli.LpCompact.W2.lpW2_4306175952

end Kepler.Nli.LpCompact.W2.CloseW2
