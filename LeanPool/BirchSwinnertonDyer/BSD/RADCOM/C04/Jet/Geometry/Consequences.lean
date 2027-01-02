/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.Jet.Basic
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.Jet.Measure
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.First.Rules
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.Jet.Geometry
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.Jet.GeometryProof

/-! # Consequences of `GeometryAPI` -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Jet

open Set Tape First OAI.NumberTheory.HeckeWeil.AR

variable {T : First} {E : Curve} {ι : Type} [Fintype ι] [DecidableEq ι]

variable [T.Valid] {p : Page T E ι}

lemma Page.Valid.geo (hp : p.Valid) : p.Geometry := GeometryAPI.geometry hp

lemma Page.Valid.charts (hp : p.Valid) : p.HasCharts := GeometryAPI.charts hp

end OAI.NumberTheory.BSD.RADCOM.Jet
