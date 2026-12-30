/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module

public import LeanPool.EllipticCurveModularity.RankCircuits.LT.CFT.Sharp
public import LeanPool.EllipticCurveModularity.RankCircuits.LT.CFT.Flag
public import LeanPool.EllipticCurveModularity.RankCircuits.LT.CFT.Tri
public import LeanPool.EllipticCurveModularity.RankCircuits.LT.CFT.Local.Box
public import LeanPool.EllipticCurveModularity.RankCircuits.LT.CFT.Local.Done
public import LeanPool.EllipticCurveModularity.RankCircuits.LT.CFT.Wind.Base
public import LeanPool.EllipticCurveModularity.RankCircuits.LT.CFT.Wind.Dirichlet
public import LeanPool.EllipticCurveModularity.RankCircuits.LT.CFT.Wind.Law
public import LeanPool.EllipticCurveModularity.RankCircuits.XL.Seed.Dress

/-! # The global class field theory laws -/

public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.LT.CFT
open XL Seed North Filter Topology

open scoped Classical in
private lemma hasse
    {K : Type} [Field K] [NumberField K]
    {L : Type} [Field L] [NumberField L]
    (t : Flight K L)
    (x : Kˣ) (e : ∃ y, t.NAU y = Ade.diagU x) : ∃ y, t.NU y = x := by
  obtain ⟨_,c,_,_,_,h⟩ := ready (Pennon.flag t)
  obtain ⟨y,ey⟩ := e
  exact h.hasse c x y ey

open scoped Classical in
instance doneGlobal : Global where
  isOpenMap := row_sum_open
  hasseIdele := hasse
  hasse t := raw_bridge t (hasse t)
  normCharacter t := by
    obtain ⟨_,_,_,_,_,h⟩ := ready (Pennon.flag t)
    exact h.character
  trivial χ c f := stop χ (cold χ c f)
  dirichlet := dirichlet
  artin tc a χ c f := by
    obtain ⟨θ,c,m,h⟩ := law a χ c f tc
    exact ⟨θ,c,f.subset m,h⟩
  tri := tri

end OAI.NumberTheory.RankCircuits.LT.CFT
