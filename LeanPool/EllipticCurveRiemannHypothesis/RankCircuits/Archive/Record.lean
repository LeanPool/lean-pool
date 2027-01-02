/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

/- Changed for OAI.NumberTheory.EllipticRank: base moved to Foundation; new station holder. -/
module

public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Archive.Foundation
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Rectangle.Port

/-! # Nested records assembling a station from parameters -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits
open Igneous NSA Growth ScaleSeq Square

namespace Square

/-- A motor, liner and printing layered over parameters `q`. -/
structure Shell (q : Params) where
  /-- The motor over the parameters `q`. -/
  motor : Motor q
  /-- The liner built on top of the motor. -/
  liner : Liner true ⟨q,motor⟩
  /-- The printing built on top of the motor and liner. -/
  printing : Printing (plain:=true) ⟨⟨q,motor⟩,liner⟩

/-- The plates obtained by bundling `q` with the motor, liner and printing of a shell. -/
abbrev Shell.plates {q} (s : Shell q) : Plates true :=
  ⟨⟨⟨q,s.motor⟩,s.liner⟩,s.printing⟩

/-- Further data over plates `t`: pages with unit rate, a discounted rate, a page price, an
anchorage and a grid action. -/
structure Moor (t : Plates true) where
  pages : Pages t
  unit_eq : t.unit = 1
  discount : t.rate.val ≺ₐ[t.h.v] 1
  price_page : PricePage t
  anchor : Anchorage ⟨⟨t,pages⟩,unit_eq,discount,price_page⟩
  /-- The grid action on the sheets of the plates `t`. -/
  grid : GridAction t.toSheets

/-- A shell over `q` together with a mooring of its plates. -/
structure Dock (q : Params) where
  /-- The shell over the parameters `q`. -/
  shell : Shell q
  /-- The mooring of the plates of the shell. -/
  moor : Moor shell.plates

/-- The station assembled from the shell and mooring of a dock. -/
abbrev Dock.station {q} (s : Dock q) : Station :=
  ⟨⟨⟨s.shell.plates,s.moor.pages⟩,s.moor.unit_eq,s.moor.discount,s.moor.price_page⟩,s.moor.anchor,
      s.moor.grid⟩

theorem Dock.ofStation {q : Params} (z : Station) (e : z.toParams = q) :
    ∃ s : Dock q, s.station = z := by
  subst q
  exact ⟨⟨⟨z.motor,z.liner,z.printing⟩,⟨z.pages,z.unit_eq,z.discount,z.price_page,z.anchor,
      z.grid⟩⟩, rfl⟩

end Square

/-- Archive for activation and torque, with station on prescribed parameters.
Additional availability for particular steps is kept separately. -/
structure Archive extends Filing where
  /-- The shell and mooring over the parameters of the underlying filing. -/
  dock : Dock toFiling.params

namespace Archive

/-- The station of the archive's dock. -/
abbrev main (z : Archive) := z.dock.station

instance (z : Archive) : Pages z.main.toPlates := z.main.pages
instance (z : Archive) : PricePage z.main.toPlates := z.main.price_page
instance (z : Archive) : z.main.C.Compact := z.main.compact

instance : Camp.main.G.Pocket := by
  constructor
  have h : logHorizonCore ≤ hlog horizonH := by
    have l := horizonH_bounds
    standardize with l
    exact (Real.le_log_iff_exp_le ((Real.exp_pos _).trans_le l.1)).mpr l.1
  trop [logHorizonCore_pos, Slack_horizon_gap (i:=600000000) (by decide)]

instance (z : Archive) (g : Scale) [Fact (g < Camp.main.G)] :
    Arena.BoxCompact (z.main.C.views g) := z.main.box g

example (z : Archive) : Pages z.main.toPlates := inferInstance
example (z : Archive) : z.main.C.Compact := inferInstance
example (z : Archive) : z.main.G.Pocket := inferInstance

end Archive
end OAI.NumberTheory.RankCircuits
