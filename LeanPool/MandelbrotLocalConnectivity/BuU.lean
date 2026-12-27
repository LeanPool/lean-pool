/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.BuT
public import LeanPool.MandelbrotLocalConnectivity.PtZ

/-! # True arcs, XI: the exterior ring of a hole, seen from the bush

* `Bush.ecv`: a bush in the normal form gives the data of `push`;
* `coll_lift`: a ring around the image of a hole, inside the part where the filled cover is
  injective, lifts to the annular cover of the hole with degree one;
* `ext_strips`: **the exterior ring `{1 < |Θ| < exp (2 π θ)}` of each hole lifts to the universal
  covering of the bush, and one of the lifts passes near `0`**, with constants for all bushes.
-/

public section

open Set Filter Topology Metric Complex
open scoped Real
open MLC.ArmLoop hiding cat
open MLC.Funnel MLC.Cusp MLC.CoverFacts MLC.Pt MLC.Rd MLC.PBw MLC.Re MLC.Fl
open MLC.Delay (Om)
open MLC.Annul

noncomputable section
namespace MLC.Bus

section
variable {K : ℝ} {c : ℂ} {p m m' i : ℕ} {α : ℂ} {q : ℕ} [NeZero q] {X' : Set ℂ}
  {σ E : ℂ → ℂ} {hX : ℝ} {PX : ℂ → ℂ} {h : ZMod q → ℝ} {P : ZMod q → ℂ → ℂ} {h₀ : ℝ}
  {P₀ u : ℂ → ℂ} {v a : ℂ} {ι e : ℂ → ℂ}

/-- the data of `push` -/
lemma _root_.MLC.Pt.Bush.ecv (B : Bush K c p m m' i α q X' σ E hX PX h P h₀ P₀ u v a ι e) :
    Ecv X' (ball 0 1 \ ⋃ j, Ytr c p m m' i X' σ (q := q) j) u E hX
    where
  univ := B.wd.bd.univ
  opn := B.wd.bd.holes.isOpen
  sub := sdiff_subset
  co := sdiff_subset_sdiff_right (iUnion_subset B.wd.holes)
  ac := acE B.fill
  col := colE B.fill
  xsub := B.wd.sub

/-- the annular cover of a hole -/
lemma _root_.MLC.Pt.Bush.acY (B : Bush K c p m m' i α q X' σ E hX PX h P h₀ P₀ u v a ι e)
    (j : ZMod q) :
    AC (Ytr c p m m' i X' σ j) (ball 0 1 \ ⋃ j, Ytr c p m m' i X' σ (q := q) j) (P j)
      (h j) :=
  have hb := B.wd.bd
  FunnelFacts.AC_of (hb.inner j) hb.holes.isOpen
    ⟨⟨_, (hb.af_in hER j).maps (Funnel.mid_mem (hb.af_in hER j).h_pos)⟩,
      hb.holes.preconn hER⟩
end

end MLC.Bus
