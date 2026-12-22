/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
-- Consolidated from: LpGeoCoreR2, LpGeoCoreR2G, LpGeoG8Box, LpGeoCoreXBody
module

public import LeanPool.Kepler.LP.GeoCore.LpGeoD1Assembly
public import LeanPool.Kepler.LP.GeoCore.LpModelSatX

/-! ### Section: `LpGeoCoreR2` -/

@[expose] public section

section
namespace Kepler.Text.LP.GeoCore.GeoCoreR2

open Kepler.Geom Kepler.Text Kepler.Text.Fan Kepler.Text.TameLp Kepler.Text.LP Kepler.Text.LP.G5
open Kepler.Graphs
open Kepler.Text.LP.GeoCore.Point Kepler.Text.LP.GeoCore.RealEmit
open Kepler.Text.LP.GeoCore.Bridge Kepler.Text.LP.GeoCore.HeadSupply
open Kepler.Text.LP.GeoCore.OrbitSums Kepler.Text.LP.GeoCore.StdNonlin
open Kepler.Text.LP.GeoCore.ModelR
open Kepler.Text.LP.GeoCore.ModelR2

/-! ## §1 Geometric core (HOL `Contravening ⇒ lp_cond` twin) -/

/-- **R2 Geometric Core**: the geometry half of the R2 bridge — mirror of
`LpGeoCoreR` (`LpModelSatR.lean:167-173`) with the true-guard `ModelSatR2`.
**UNRESOLVED (M2/M3 supply)**: no closed term `LpGeoCoreR2_closed` is
claimed in this wave.  The fan-point supply needs
(a) the quad block `ineq119`/`ineq120`: v10 atoms (10 open + 1 gate, fleet
pattern authorized) + dart4 geometric dictionary + `delta_y`; the y8/y9
half of the `dart_std4` box is already free
(`ModelR2.dartStd4Box_hi89_of_modelSatR2`), and the **`y4 ≥ 2.52` datum
(the component M0 removed from the certificate-side guard) is supplied on
this half by the fan non-edge-pair bound ≥ 2.52 — `diag4_lo`-class
conforming geometry, already landed as
`LpGeoIneq106.y4pFan_ge_252_of_card_gt_3`** — M2 wires it into the quad
bridges, and
(b) the 123 conditional families (per-family boxes, M2 pilots).  Final
guard variant (V1 box / V2 True) waits for M0's two-variant sweep. -/
def LpGeoCoreR2 : Prop :=
  Kepler.Assembly.LpIneqs → lp_main_estimate →
    ∀ (V : Set V3) (hfan : FAN 0 V (Kepler.Assembly.ESTD V)) (L : fgraph ℕ),
      L ∈ Kepler.Assembly.tameArchiveLists →
      Kepler.Assembly.FanHypermapIsoList V hfan L →
      Kepler.Assembly.Contravening V →
      ∃ P : LpPointX, NonnegX P ∧ ModelSatR2 ⟨L⟩ true P ∧ MainSatX ⟨L⟩ P

/-! ## §2 Archive certificate (HOL `verify_lp_certificate` supply) -/

/-- **R2 Archive Certificate** (WO-3' target): every tame archive graph has
an R2 certificate tree over the root path condition `MainSatX` — mirror of
`LpArchiveCertifiedR` (`LpModelSatR.lean:192-196`). -/
def LpArchiveCertifiedR2 : Prop :=
  ∀ L ∈ Kepler.Assembly.tameArchiveLists,
    ∃ (t : LpCaseTree) (bc : LpSplitNode → Nat → LpPointX → Prop)
      (cg : LpSplitNode → Nat → GraphData → GraphData),
      TreeOKR2 bc cg ⟨L⟩ (fun P => MainSatX ⟨L⟩ P) t

/-! ## §3 Global cover bridge -/

/-- **R2 Global Cover Bridge**: `LpGeoCoreR2` + `LpArchiveCertifiedR2` ⟹
the frozen `Kepler.Assembly.lpArchiveCertificatesDebt` statement
byte-for-byte (mirror of `lpCoverBridgeR`, `LpModelSatR.lean:201-210`). -/
theorem lpCoverBridgeR2 (hgeo : LpGeoCoreR2) (hcert : LpArchiveCertifiedR2)
    (hlpineq : Kepler.Assembly.LpIneqs) (hmain : lp_main_estimate) :
    ∀ (V : Set V3) (hfan : FAN 0 V (Kepler.Assembly.ESTD V)) (L : fgraph ℕ),
      L ∈ Kepler.Assembly.tameArchiveLists →
      Kepler.Assembly.FanHypermapIsoList V hfan L →
      ¬Kepler.Assembly.Contravening V := by
  intro V hfan L hL hiso hC
  obtain ⟨P, hP0, hMs, hMn⟩ := hgeo hlpineq hmain V hfan L hL hiso hC
  obtain ⟨t, bc, cg, htree⟩ := hcert L hL
  exact treeWalkR2 bc cg htree P hP0 hMs hMn

/-- **Direct M4 wiring shape**: once M2/M3 supply a closed geo core term
`LpGeoCoreR2_closed : LpGeoCoreR2` (not proved in this wave — UNRESOLVED)
and WO-3' supplies `hcert : LpArchiveCertifiedR2`,
`lpArchiveCertificates_of_coverR2 LpGeoCoreR2_closed hcert hlpineq hmain`
closes `Kepler.Assembly.lpArchiveCertificatesDebt` in 1 line.  Here the geo
core stays an explicit hypothesis so every claim in this module is proved. -/
theorem lpArchiveCertificates_of_coverR2 (hgeo : LpGeoCoreR2)
    (hcert : LpArchiveCertifiedR2)
    (hlpineq : Kepler.Assembly.LpIneqs) (hmain : lp_main_estimate) :
    ∀ (V : Set V3) (hfan : FAN 0 V (Kepler.Assembly.ESTD V)) (L : fgraph ℕ),
      L ∈ Kepler.Assembly.tameArchiveLists →
      Kepler.Assembly.FanHypermapIsoList V hfan L →
      ¬Kepler.Assembly.Contravening V :=
  lpCoverBridgeR2 hgeo hcert hlpineq hmain

/-! ## §4 Certificate-half obligation pin -/

/-- The obligation `LpArchiveCertifiedR2` imposes at each archive graph:
no nonnegative point satisfies the true-guard model together with the main
row (mirror of `hcert2_implies_refutation`; single-terminal graphs have no
`acc` branch, so every guard of a recorded instance must come from
`ModelSatR2` itself — the M0 variant-census datum). -/
theorem hcert2_refutation_of_archives (hcert : LpArchiveCertifiedR2)
    {L : fgraph ℕ} (hL : L ∈ Kepler.Assembly.tameArchiveLists) :
    ∀ P, NonnegX P → ModelSatR2 ⟨L⟩ true P → MainSatX ⟨L⟩ P → False := by
  obtain ⟨t, bc, cg, ht⟩ := hcert L hL
  exact fun P hP hM hMn => treeWalkR2 bc cg ht P hP hM hMn


end Kepler.Text.LP.GeoCore.GeoCoreR2
end

/-! ### Section: `LpGeoCoreR2G` -/
section
namespace Kepler.Text.LP.GeoCore.GeoCoreR2G

open Kepler.Geom Kepler.Text Kepler.Text.Fan Kepler.Text.TameLp Kepler.Text.LP
open Kepler.Text.LP.G5 (MainSatX NonnegX LpPointX GraphData)
open Kepler.Graphs
open Kepler.Text.LP.GeoCore.ModelR2 Kepler.Text.LP.GeoCore.ModelX
open Kepler.Text.LP.GeoCore.GeoCoreR2

/-! ## §1 The G-parameterized archive certificate

Same per-graph tree obligation as `LpArchiveCertifiedR2`
(`LpGeoCoreR2.lean:76`) — every tame archive graph carries a `TreeOKR2`
certificate over the root path condition `MainSatX` — but stated with the
two frozen LP hypotheses in scope so M2.5's per-graph proofs (whose L-family
row supply, `mSatRX_ineqNN_guarded` and friends, consumes them) can be
handed to the bridge without a bespoke wrapper. -/
/-- Every tame archive graph has a certified case tree excluding assignments satisfying its main
LP conditions. -/
def LpArchiveCertifiedR2G (_ : Kepler.Assembly.LpIneqs) (_ : lp_main_estimate) : Prop :=
  ∀ L ∈ Kepler.Assembly.tameArchiveLists,
    ∃ (t : LpCaseTree) (bc : LpSplitNode → Nat → LpPointX → Prop)
      (cg : LpSplitNode → Nat → GraphData → GraphData),
      TreeOKR2 bc cg ⟨L⟩ (fun P => MainSatX ⟨L⟩ P) t

/-! ## §2 The G form and the R2 form are one proposition (defeq, no axiom) -/

/-- **M3 (and any R2 certificate) feeds the G bridge unchanged**: the plain
archive certificate implies the G-parameterized one for every choice of
`hlpineq`/`hmain` (the proposition does not mention them; `fun _ _ => h`). -/
theorem lpArchiveCertifiedR2G_of_R2 (h : LpArchiveCertifiedR2) :
    ∀ (hlpineq : Kepler.Assembly.LpIneqs) (hmain : lp_main_estimate),
      LpArchiveCertifiedR2G hlpineq hmain :=
  fun _ _ => h

/-- **The G form is still an R2 certificate**: forget the two hypotheses
(definitional identity, `h` itself typechecks). -/
theorem LpArchiveCertifiedR2G.toR2 {hlpineq : Kepler.Assembly.LpIneqs}
    {hmain : lp_main_estimate} (h : LpArchiveCertifiedR2G hlpineq hmain) :
    LpArchiveCertifiedR2 :=
  h

/-! ## §3 The M2.5 geo core (canonical 225-family guarded model)

Mirror of `LpGeoCoreR2` (`LpGeoCoreR2.lean:63`) with the model conjunct
switched from `ModelSatR2` to the canonical guarded `ModelX.ModelSatX`
(the target of the M2.5 row supply).  The two frozen LP hypotheses stay
bound outside the per-graph conclusion, matching `LpGeoCoreR2` and the
frozen `Kepler.Assembly.lpArchiveCertificatesDebt` binder order. -/
/-- Construct an assignment satisfying the nonnegativity and LP model constraints of a
contravening fan. -/
def LpGeoCoreX : Prop :=
  Kepler.Assembly.LpIneqs → lp_main_estimate →
    ∀ (V : Set V3) (hfan : FAN 0 V (Kepler.Assembly.ESTD V)) (L : fgraph ℕ),
      L ∈ Kepler.Assembly.tameArchiveLists →
      Kepler.Assembly.FanHypermapIsoList V hfan L →
      Kepler.Assembly.Contravening V →
      ∃ P : LpPointX, NonnegX P ∧ ModelSatX ⟨L⟩ P ∧ MainSatX ⟨L⟩ P

/-- **The X geo core is stronger**: `ModelSatX` implies `ModelSatR2 g true`
(`ModelSatX.toModelSatR2`), so an M2.5 geo core yields the R2 geo core
pointwise.  This is the exact route by which the G bridge walks a `TreeOKR2`
certificate from a `ModelSatX` witness. -/
theorem LpGeoCoreX.toR2 (h : LpGeoCoreX) : LpGeoCoreR2 :=
  fun hlpineq hmain V hfan L hL hiso hC => by
    obtain ⟨P, hP0, hMX, hMn⟩ := h hlpineq hmain V hfan L hL hiso hC
    exact ⟨P, hP0, ModelSatX.toModelSatR2 hMX, hMn⟩

/-! ## §4 The cover bridges (frozen-debt statement shape) -/

/-- **G cover bridge (R2 geo core)**: `LpGeoCoreR2` + a uniform G
certificate supply imply the frozen
`Kepler.Assembly.lpArchiveCertificatesDebt` conclusion, byte-shape
identical (mirror of `lpCoverBridgeR2`, `LpGeoCoreR2.lean:87`, with the
certificate supply and the geo core both instantiated at the bridge's own
`hlpineq`/`hmain`). -/
theorem lpCoverBridgeR2G (hgeo : LpGeoCoreR2)
    (hcert : ∀ (hlpineq : Kepler.Assembly.LpIneqs) (hmain : lp_main_estimate),
      LpArchiveCertifiedR2G hlpineq hmain)
    (hlpineq : Kepler.Assembly.LpIneqs) (hmain : lp_main_estimate) :
    ∀ (V : Set V3) (hfan : FAN 0 V (Kepler.Assembly.ESTD V)) (L : fgraph ℕ),
      L ∈ Kepler.Assembly.tameArchiveLists →
      Kepler.Assembly.FanHypermapIsoList V hfan L →
      ¬Kepler.Assembly.Contravening V := by
  intro V hfan L hL hiso hC
  obtain ⟨P, hP0, hMs, hMn⟩ := hgeo hlpineq hmain V hfan L hL hiso hC
  obtain ⟨t, bc, cg, htree⟩ := hcert hlpineq hmain L hL
  exact treeWalkR2 bc cg htree P hP0 hMs hMn

/-- **G cover bridge (X geo core)**: the M2.5 path — `LpGeoCoreX` (canonical
guarded model) + the G certificate supply.  The tree certificate is the
landed `TreeOKR2`; the walk goes through `ModelSatX.toModelSatR2`
(`treeWalkX_of_treeOKR2`). -/
theorem lpCoverBridgeXG (hgeo : LpGeoCoreX)
    (hcert : ∀ (hlpineq : Kepler.Assembly.LpIneqs) (hmain : lp_main_estimate),
      LpArchiveCertifiedR2G hlpineq hmain)
    (hlpineq : Kepler.Assembly.LpIneqs) (hmain : lp_main_estimate) :
    ∀ (V : Set V3) (hfan : FAN 0 V (Kepler.Assembly.ESTD V)) (L : fgraph ℕ),
      L ∈ Kepler.Assembly.tameArchiveLists →
      Kepler.Assembly.FanHypermapIsoList V hfan L →
      ¬Kepler.Assembly.Contravening V := by
  intro V hfan L hL hiso hC
  obtain ⟨P, hP0, hMX, hMn⟩ := hgeo hlpineq hmain V hfan L hL hiso hC
  obtain ⟨t, bc, cg, htree⟩ := hcert hlpineq hmain L hL
  exact treeWalkX_of_treeOKR2 bc cg htree P hP0 hMX hMn

/-- **Per-argument variant** (no uniformity over `hlpineq`/`hmain`
required): the caller supplies the certificate already instantiated at the
bridge's own hypotheses.  Weaker hypothesis than `lpCoverBridgeR2G`;
`lpCoverBridgeR2G` is recovered by `fun _ _ => hcert`. -/
theorem lpCoverBridgeR2G_at (hgeo : LpGeoCoreR2)
    (hlpineq : Kepler.Assembly.LpIneqs) (hmain : lp_main_estimate)
    (hcert : LpArchiveCertifiedR2G hlpineq hmain) :
    ∀ (V : Set V3) (hfan : FAN 0 V (Kepler.Assembly.ESTD V)) (L : fgraph ℕ),
      L ∈ Kepler.Assembly.tameArchiveLists →
      Kepler.Assembly.FanHypermapIsoList V hfan L →
      ¬Kepler.Assembly.Contravening V :=
  lpCoverBridgeR2G hgeo (fun _ _ => hcert) hlpineq hmain

/-! ## §5 Direct M4 wiring shapes (one line each) -/

/-- M4 line (X path / M2.5): substitute for the explicit `hgeo` hypothesis
of `Kepler.Assembly.lpArchiveCertificatesDebt`. -/
theorem lpArchiveCertificates_of_coverXG (hgeo : LpGeoCoreX)
    (hcert : ∀ (hlpineq : Kepler.Assembly.LpIneqs) (hmain : lp_main_estimate),
      LpArchiveCertifiedR2G hlpineq hmain)
    (hlpineq : Kepler.Assembly.LpIneqs) (hmain : lp_main_estimate) :
    ∀ (V : Set V3) (hfan : FAN 0 V (Kepler.Assembly.ESTD V)) (L : fgraph ℕ),
      L ∈ Kepler.Assembly.tameArchiveLists →
      Kepler.Assembly.FanHypermapIsoList V hfan L →
      ¬Kepler.Assembly.Contravening V :=
  lpCoverBridgeXG hgeo hcert hlpineq hmain

/-- M4 line (R2 path): the R2-geo-core counterpart. -/
theorem lpArchiveCertificates_of_coverR2G (hgeo : LpGeoCoreR2)
    (hcert : ∀ (hlpineq : Kepler.Assembly.LpIneqs) (hmain : lp_main_estimate),
      LpArchiveCertifiedR2G hlpineq hmain)
    (hlpineq : Kepler.Assembly.LpIneqs) (hmain : lp_main_estimate) :
    ∀ (V : Set V3) (hfan : FAN 0 V (Kepler.Assembly.ESTD V)) (L : fgraph ℕ),
      L ∈ Kepler.Assembly.tameArchiveLists →
      Kepler.Assembly.FanHypermapIsoList V hfan L →
      ¬Kepler.Assembly.Contravening V :=
  lpCoverBridgeR2G hgeo hcert hlpineq hmain

/-- M4 line (M3-compatible): a *plain* R2 archive certificate (the landed
M3 output shape, `LpArchiveCertifiedR2`) feeds the G bridge through
`lpArchiveCertifiedR2G_of_R2` — no rework of M3's certificate supply. -/
theorem lpArchiveCertificates_of_coverR2G_of_R2 (hgeo : LpGeoCoreR2)
    (hcert : LpArchiveCertifiedR2)
    (hlpineq : Kepler.Assembly.LpIneqs) (hmain : lp_main_estimate) :
    ∀ (V : Set V3) (hfan : FAN 0 V (Kepler.Assembly.ESTD V)) (L : fgraph ℕ),
      L ∈ Kepler.Assembly.tameArchiveLists →
      Kepler.Assembly.FanHypermapIsoList V hfan L →
      ¬Kepler.Assembly.Contravening V :=
  lpCoverBridgeR2G hgeo (lpArchiveCertifiedR2G_of_R2 hcert) hlpineq hmain

/-- M4 line (X path via projection): an X geo core alone yields the R2 geo
core, so the R2 bridge also consumes it.  Kept as a named composition so the
assembly lane has both routes with one call each. -/
theorem lpArchiveCertificates_of_coverXG_toR2 (hgeo : LpGeoCoreX)
    (hcert : ∀ (hlpineq : Kepler.Assembly.LpIneqs) (hmain : lp_main_estimate),
      LpArchiveCertifiedR2G hlpineq hmain)
    (hlpineq : Kepler.Assembly.LpIneqs) (hmain : lp_main_estimate) :
    ∀ (V : Set V3) (hfan : FAN 0 V (Kepler.Assembly.ESTD V)) (L : fgraph ℕ),
      L ∈ Kepler.Assembly.tameArchiveLists →
      Kepler.Assembly.FanHypermapIsoList V hfan L →
      ¬Kepler.Assembly.Contravening V :=
  lpCoverBridgeR2G hgeo.toR2 hcert hlpineq hmain

/-! ## §6 Per-graph pinned obligations (fleet-facing) -/

/-- The obligation `LpArchiveCertifiedR2G` imposes at each archive graph in
the R2 reading (mirror of `hcert2_refutation_of_archives`,
`LpGeoCoreR2.lean:118`; certificate-half semantics, no branch to discharge
guards from at the root). -/
theorem LpArchiveCertifiedR2G.refutation {hlpineq : Kepler.Assembly.LpIneqs}
    {hmain : lp_main_estimate} (hcert : LpArchiveCertifiedR2G hlpineq hmain)
    {L : fgraph ℕ} (hL : L ∈ Kepler.Assembly.tameArchiveLists) :
    ∀ P, NonnegX P → ModelSatR2 ⟨L⟩ true P → MainSatX ⟨L⟩ P → False := by
  obtain ⟨t, bc, cg, ht⟩ := hcert L hL
  exact fun P hP hM hMn => treeWalkR2 bc cg ht P hP hM hMn

/-- The same obligation in the canonical-model reading: any M2.5 certificate
also refutes every nonnegative point of the *guarded* 225-family model that
satisfies the main row.  This is the shape the fleet's per-graph assembly
must land (via `treeWalkX_of_treeOKR2`). -/
theorem LpArchiveCertifiedR2G.xRefutation {hlpineq : Kepler.Assembly.LpIneqs}
    {hmain : lp_main_estimate} (hcert : LpArchiveCertifiedR2G hlpineq hmain)
    {L : fgraph ℕ} (hL : L ∈ Kepler.Assembly.tameArchiveLists) :
    ∀ P, NonnegX P → ModelSatX ⟨L⟩ P → MainSatX ⟨L⟩ P → False := by
  obtain ⟨t, bc, cg, ht⟩ := hcert L hL
  exact fun P hP hMX hMn => treeWalkX_of_treeOKR2 bc cg ht P hP hMX hMn


end Kepler.Text.LP.GeoCore.GeoCoreR2G
end

/-! ### Section: `LpGeoG8Box` -/
section
namespace Kepler.Text.LP.GeoCore.G8Box

open Kepler.Geom Kepler.Text Kepler.Text.Fan Kepler.Text.TameLp Kepler.Text.LP
open Kepler.Text.LP.G5
open Kepler.Graphs
open Kepler.Text.LP.GeoCore.Point Kepler.Text.LP.GeoCore.RealEmit
open Kepler.Text.LP.GeoCore.Bridge Kepler.Text.LP.GeoCore.HeadSupply
open Kepler.Text.LP.GeoCore.YBridge
open Kepler.Text.LP.GeoCore.ModelR Kepler.Text.LP.GeoCore.ModelR2

/-! ## §1 Pure `GraphData` dart-index membership (any `g : GraphData`) -/

/-- Every `k`-face dart `dk g k i` (for `i ∈ dartKIdx g k`) belongs to `g.darts`. -/
theorem dk_mem_darts {g : GraphData} {k i : Nat} (hi : i ∈ dartKIdx g k) :
    dk g k i ∈ g.darts := by
  have hlt : i < (g.dartsK k).length := List.mem_range.mp hi
  have hmemK : dk g k i ∈ g.dartsK k := by
    unfold dk
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
    exact List.getElem_mem hlt
  unfold GraphData.dartsK at hmemK
  rw [List.mem_flatten] at hmemK
  obtain ⟨l, hl_fm, hdl⟩ := hmemK
  rw [List.mem_filterMap] at hl_fm
  obtain ⟨p, hp_zip, hp_eq⟩ := hl_fm
  have hl_p2 : p.2 = l := by
    by_cases hc : (p.1.length == k) = true
    · rw [ite_eq_left hc] at hp_eq
      exact Option.some.inj hp_eq
    · rw [ite_eq_right hc] at hp_eq
      cases hp_eq
  have hl_mem : l ∈ g.pairLists := by
    rw [← hl_p2]
    exact (List.of_mem_zip hp_zip).2
  unfold GraphData.darts
  exact List.mem_flatten.mpr ⟨l, hl_mem, hdl⟩

/-- Any dart `d ∈ g.darts` has a `dartIdx g` witness `j` with `dr g j = d`. -/
theorem exists_dartIdx_eq_of_mem_darts {g : GraphData} {d : Nat × Nat}
    (hd : d ∈ g.darts) :
    ∃ j ∈ dartIdx g, dr g j = d := by
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hd
  refine ⟨j, List.mem_range.mpr hj, ?_⟩
  unfold dr
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]

/-- For ANY `g : GraphData` and ANY dart `d ∈ g.darts`, `g.prevDart d ∈ g.darts`. -/
theorem prevDart_mem_darts {g : GraphData} {d : Nat × Nat} (hd : d ∈ g.darts) :
    g.prevDart d ∈ g.darts := by
  unfold GraphData.darts at hd ⊢
  obtain ⟨f0, hf0_mem, hdf0⟩ := List.mem_flatten.mp hd
  cases hfind : g.pairLists.findIdx? (fun f => f.contains d) with
  | none =>
    exfalso
    have hnone := List.findIdx?_eq_none_iff.mp hfind f0 hf0_mem
    have hcont : f0.contains d = true := List.contains_iff_mem.mpr hdf0
    rw [hcont] at hnone
    exact absurd hnone (by decide)
  | some idx =>
    have hspec := List.findIdx?_eq_some_iff_getElem.mp hfind
    obtain ⟨hidx_lt, hcont, _⟩ := hspec
    have hfaceOf : g.faceOf d = idx := by
      unfold GraphData.faceOf
      rw [hfind]
      rfl
    have hd_in_f : d ∈ g.pairLists[idx] := List.contains_iff_mem.mp hcont
    have hf_pos : 0 < (g.pairLists[idx]).length :=
      List.length_pos_of_mem hd_in_f
    have hgetD : g.pairLists.getD (g.faceOf d) [] = g.pairLists[idx] := by
      rw [hfaceOf, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx_lt,
        Option.getD_some]
    unfold GraphData.prevDart
    dsimp only
    rw [hgetD]
    have hmod_lt : (g.posInFace d + (g.pairLists[idx]).length - 1) %
        (g.pairLists[idx]).length < (g.pairLists[idx]).length :=
      Nat.mod_lt _ hf_pos
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hmod_lt, Option.getD_some]
    exact List.mem_flatten.mpr
      ⟨g.pairLists[idx], List.getElem_mem hidx_lt, List.getElem_mem hmod_lt⟩

/-! ## §2 Row extraction for `yy10`, `y6_def`, `y5_def` -/

/-- The root97 row `yy10` is `P (ye (dr g j)) ≤ 63/25 = 2.52`. -/
theorem mSatRX_yy10_bound (g : GraphData) (P : LpPointX) (j : Nat)
    (h : mSatRX P (modelOfReal g .yy10 j)) :
    P (LpVarX.inl (LpVar.ye (dr g j))) ≤ (2.52 : ℝ) := by
  have h0 : P (LpVarX.inl (LpVar.ye (dr g j))) ≤ ((63 / 25 : ℚ) : ℝ) := by
    simpa only [mSatRX, modelOfReal, modelOfXR, castModelXR, modelOfX, lsumR,
      List.map_cons, List.map_nil, Rat.cast_one, one_mul, add_zero] using h
  have h25 : ((63 / 25 : ℚ) : ℝ) ≤ (2.52 : ℝ) := by norm_num
  exact h0.trans h25

/-- The root97 row `y6_def` gives `P (y6 (dr g j)) ≤ P (ye (dr g j))`. -/
theorem mSatRX_y6_def_le (g : GraphData) (P : LpPointX) (j : Nat)
    (h : mSatRX P (modelOfReal g (.inl .y6_def) j)) :
    P (LpVarX.inl (LpVar.y6 (dr g j))) ≤ P (LpVarX.inl (LpVar.ye (dr g j))) := by
  have h0 : (1 : ℝ) * P (LpVarX.inl (LpVar.y6 (dr g j))) +
      ((-1 : ℝ) * P (LpVarX.inl (LpVar.ye (dr g j))) + 0) ≤ 0 := by
    simpa only [mSatRX, modelOfReal, modelOfXR, castModelXR, modelOfX, liftModel,
      modelOf, lsumR, List.map_cons, List.map_nil, Rat.cast_one, Rat.cast_neg,
      Rat.cast_zero] using h
  linarith

/-- The root97 row `y5_def` gives `P (y5 (dr g j)) ≤ P (ye (g.prevDart (dr g j)))`. -/
theorem mSatRX_y5_def_le (g : GraphData) (P : LpPointX) (j : Nat)
    (h : mSatRX P (modelOfReal g (.inl .y5_def) j)) :
    P (LpVarX.inl (LpVar.y5 (dr g j))) ≤
      P (LpVarX.inl (LpVar.ye (g.prevDart (dr g j)))) := by
  have h0 : (1 : ℝ) * P (LpVarX.inl (LpVar.y5 (dr g j))) +
      ((-1 : ℝ) * P (LpVarX.inl (LpVar.ye (g.prevDart (dr g j)))) + 0) ≤ 0 := by
    simpa only [mSatRX, modelOfReal, modelOfXR, castModelXR, modelOfX, liftModel,
      modelOf, lsumR, List.map_cons, List.map_nil, Rat.cast_one, Rat.cast_neg,
      Rat.cast_zero] using h
  linarith

/-! ## §3 Unconditional G8 closure on `ModelSatR2` (certificate side) -/

/-- **G8 (`y5/y6 ≤ 2.52` half) from `ModelSatR2` alone**: for ANY `g : GraphData`,
ANY `P : LpPointX` satisfying `ModelSatR2 g true P`, and ANY `i ∈ dartKIdx g 4`,
both `P (y5 (dk g 4 i)) ≤ 2.52` and `P (y6 (dk g 4 i)) ≤ 2.52` hold via the
root97 rows `y5_def`, `y6_def`, and `yy10`. -/
theorem dartStd4Box_hi56_of_modelSatR2 {g : GraphData} {P : LpPointX}
    (hM : ModelSatR2 g true P) {i : Nat} (hi : i ∈ dartKIdx g 4) :
    P (LpVarX.inl (LpVar.y5 (dk g 4 i))) ≤ (2.52 : ℝ) ∧
      P (LpVarX.inl (LpVar.y6 (dk g 4 i))) ≤ (2.52 : ℝ) := by
  have hd : dk g 4 i ∈ g.darts := dk_mem_darts hi
  obtain ⟨j, hj, hjd⟩ := exists_dartIdx_eq_of_mem_darts hd
  obtain ⟨jp, hjp, hjpd⟩ := exists_dartIdx_eq_of_mem_darts (prevDart_mem_darts hd)
  have hg5 : famGuard2 g true (.inl .y5_def) P j :=
    famGuard2Var_root_true false g P j (.inl .y5_def) (by decide)
  have hg6 : famGuard2 g true (.inl .y6_def) P j :=
    famGuard2Var_root_true false g P j (.inl .y6_def) (by decide)
  have hg10_j : famGuard2 g true .yy10 P j :=
    famGuard2Var_root_true false g P j .yy10 (by decide)
  have hg10_jp : famGuard2 g true .yy10 P jp :=
    famGuard2Var_root_true false g P jp .yy10 (by decide)
  have hy5 : P (LpVarX.inl (LpVar.y5 (dk g 4 i))) ≤ (2.52 : ℝ) := by
    have hle := mSatRX_y5_def_le g P j (hM (.inl .y5_def) j hj hg5)
    have hye := mSatRX_yy10_bound g P jp (hM .yy10 jp hjp hg10_jp)
    rw [hjd] at hle
    rw [hjpd] at hye
    exact hle.trans hye
  have hy6 : P (LpVarX.inl (LpVar.y6 (dk g 4 i))) ≤ (2.52 : ℝ) := by
    have hle := mSatRX_y6_def_le g P j (hM (.inl .y6_def) j hj hg6)
    have hye := mSatRX_yy10_bound g P j (hM .yy10 j hj hg10_j)
    rw [hjd] at hle hye
    exact hle.trans hye
  exact ⟨hy5, hy6⟩

/-- **Full G8 closure (`dartStd4Box`) from `ModelSatR2` alone**: ZERO extra
hypotheses, ZERO `hbox119`/`hbox120`, ZERO per-graph `decide` witnesses! -/
theorem dartStd4Box_of_modelSatR2 {g : GraphData} {P : LpPointX}
    (hM : ModelSatR2 g true P) {i : Nat} (hi : i ∈ dartKIdx g 4) :
    dartStd4Box g P i := by
  have hd : dk g 4 i ∈ g.darts := dk_mem_darts hi
  obtain ⟨j, hj, hjd⟩ := exists_dartIdx_eq_of_mem_darts hd
  obtain ⟨h5, h6⟩ := dartStd4Box_hi56_of_modelSatR2 hM hi
  obtain ⟨h8, h9⟩ := dartStd4Box_hi89_of_modelSatR2 hM i ⟨j, hj, hjd⟩ ⟨j, hj, hjd⟩
  exact ⟨h5, h6, h8, h9⟩

/-- Direct V1 guard discharge for `ineq119` from `ModelSatR2` + index legality. -/
theorem famGuard2_ineq119_of_modelSatR2 {g : GraphData} {P : LpPointX}
    (hM : ModelSatR2 g true P) {i : Nat}
    (hi : i ∈ famIndicesX g (.inl .ineq119)) :
    famGuard2 g true (.inl .ineq119) P i :=
  famGuard2Var_ineq119_box (dartStd4Box_of_modelSatR2 hM hi)

/-- Direct V1 guard discharge for `ineq120` from `ModelSatR2` + index legality. -/
theorem famGuard2_ineq120_of_modelSatR2 {g : GraphData} {P : LpPointX}
    (hM : ModelSatR2 g true P) {i : Nat}
    (hi : i ∈ famIndicesX g (.inl .ineq120)) :
    famGuard2 g true (.inl .ineq120) P i :=
  famGuard2Var_ineq120_box (dartStd4Box_of_modelSatR2 hM hi)

/-- Direct unconditional row extraction for `ineq119` from `ModelSatR2`. -/
theorem mSatRX_ineq119_of_modelSatR2 {g : GraphData} {P : LpPointX}
    (hM : ModelSatR2 g true P) {i : Nat}
    (hi : i ∈ famIndicesX g (.inl .ineq119)) :
    mSatRX P (modelOfReal g (.inl .ineq119) i) :=
  hM (.inl .ineq119) i hi (famGuard2_ineq119_of_modelSatR2 hM hi)

/-- Direct unconditional row extraction for `ineq120` from `ModelSatR2`. -/
theorem mSatRX_ineq120_of_modelSatR2 {g : GraphData} {P : LpPointX}
    (hM : ModelSatR2 g true P) {i : Nat}
    (hi : i ∈ famIndicesX g (.inl .ineq120)) :
    mSatRX P (modelOfReal g (.inl .ineq120) i) :=
  hM (.inl .ineq120) i hi (famGuard2_ineq120_of_modelSatR2 hM hi)

/-! ## §4 Direct geometric G8 closure on `LpGeoCtx` (`E = ESTD V`) -/

/-- **Direct geometric closure of `dartStd4Box`** at `ctx.P = lpGeoPoint` when
`ctx.E = ESTD ctx.V` (HOL `y5_hi_std2`/`y6_hi_std2`/`y8_hi_std`/`y9_hi_std`,
no `hlpineq` or `hmain` needed). -/
theorem dartStd4Box_of_ctx (ctx : LpGeoCtx) (hE : ctx.E = ESTD ctx.V)
    {i : Nat} (hi : i ∈ dartKIdx ctx.gdata 4) :
    dartStd4Box ctx.gdata ctx.P i := by
  have hd1 : ctx.g (dk ctx.gdata 4 i) ∈ dart1OfFan ctx.V ctx.E :=
    ctx.g_mem_dart1 (ctx.dk_mem_darts hi)
  have hh0 : (2 : ℝ) * h0 = 2.52 := by change (2 : ℝ) * 1.26 = 2.52; norm_num
  have h5 : y5Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 4 i)) ≤ (2.52 : ℝ) := by
    have := y5_hi_std2 ctx.hfan hE hd1; linarith
  have h6 : y6Fan (ctx.g (dk ctx.gdata 4 i)) ≤ (2.52 : ℝ) := by
    have := y6_hi_std2 hE hd1; linarith
  have h8 : y8Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 4 i)) ≤ (2.52 : ℝ) := by
    have := y8_hi_std ctx.hfan hE hd1; linarith
  have h9 : y9Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 4 i)) ≤ (2.52 : ℝ) := by
    have := y9_hi_std ctx.hfan hE hd1; linarith
  exact ⟨h5, h6, h8, h9⟩


end Kepler.Text.LP.GeoCore.G8Box
end

/-! ### Section: `LpGeoCoreXBody` -/
section
namespace Kepler.Text.LP.GeoCore.GeoCoreXBody

open Kepler.Geom Kepler.Text Kepler.Text.Fan Kepler.Text.TameLp Kepler.Text.LP
open Kepler.Text.LP.G5
open Kepler.Graphs
open Kepler.Text.LP.GeoCore.Point Kepler.Text.LP.GeoCore.RealEmit
open Kepler.Text.LP.GeoCore.Bridge Kepler.Text.LP.GeoCore.HeadSupply
open Kepler.Text.LP.GeoCore.OrbitSums Kepler.Text.LP.GeoCore.StdNonlin
open Kepler.Text.LP.GeoCore.Ineq106 Kepler.Text.LP.GeoCore.CondTemplate
open Kepler.Text.LP.GeoCore.YBridge Kepler.Text.LP.GeoCore.Quad
open Kepler.Text.LP.GeoCore.ModelR Kepler.Text.LP.GeoCore.ModelR2
open Kepler.Text.LP.GeoCore.ModelX
open Kepler.Text.LP.GeoCore.GeoCoreR2 Kepler.Text.LP.GeoCore.GeoCoreR2G

/-! ## §1 Unconditional `ineq119` & `ineq120` supplies (G8 + D1 closed) -/

/-- Unconditional `ineq119` model-row supply on a standard fan (`E = ESTD V`),
combining G8 (`dartStd4Box_of_ctx`) and D1 (`SplitFan.ineq119TauVEF_uncond`). -/
theorem mSatRX_ineq119_uncond (ctx : LpGeoCtx) (hE : ctx.E = ESTD ctx.V)
    (hlpineq : Kepler.Assembly.LpIneqs) (hmain : lp_main_estimate)
    {i : Nat} (hi : i ∈ famIndicesX ctx.gdata (.inl .ineq119)) :
    mSatRX ctx.P (modelOfReal ctx.gdata (.inl .ineq119) i) := by
  have hbox := G8Box.dartStd4Box_of_ctx ctx hE hi
  have hd4 := ctx.g_dk_mem_dartsK hi
  rcases ctx with ⟨V, E, hfan, L, hL, hnodes, g, h, hlpfan, hgBij, hcomm, hbijH, hgdec, hiff⟩
  dsimp only at hE hd4 hbox ⊢
  subst hE
  obtain ⟨hdarts, hcard⟩ := hd4
  set d : V3 × V3 := g (dk ⟨L⟩ 4 i) with hd
  have hd1 : d ∈ dart1OfFan V (ESTD V) := by
    rw [hd]; exact dartsTl_mem hdarts
  have h4 : ((hypermapOfFanTl V (ESTD V) hfan).face d).ncard = 4 := by
    rw [hd]; exact hcard
  dsimp only [dartStd4Box] at hbox
  obtain ⟨hb5, hb6, hb8, hb9⟩ := hbox
  have hq := SplitFan.ineq119TauVEF_uncond (V := V) hlpfan hlpineq hmain
    (v := d.1) (w := d.2) hd1 h4 hb5 hb6 hb8 hb9
  have h0206 : (0.206 : ℝ) ≤ tauVEF_p2 V (ESTD V) ((hypermapOfFanTl V (ESTD V) hfan).face d) :=
    ineq_tau4_tauVEF_std V hlpfan hmain.1 d ⟨mem_dartsTl hd1, h4⟩
  have htau_nn : 0 ≤ tauVEF_p2 V (ESTD V) ((hypermapOfFanTl V (ESTD V) hfan).face d) :=
    le_trans (by norm_num) h0206
  exact mSatRX_ineq119_of_quad
    ⟨V, ESTD V, hfan, L, hL, hnodes, g, h, hlpfan, hgBij, hcomm, hbijH, hgdec, hiff⟩
    hi htau_nn hq

/-- Unconditional `ineq120` model-row supply on a standard fan (`E = ESTD V`),
combining G8 (`dartStd4Box_of_ctx`) and D1 (`SplitFan.dart4_tauVEF_eq_tauq`). -/
theorem mSatRX_ineq120_uncond (ctx : LpGeoCtx) (hE : ctx.E = ESTD ctx.V)
    (hlpineq : Kepler.Assembly.LpIneqs) (hmain : lp_main_estimate)
    {i : Nat} (hi : i ∈ famIndicesX ctx.gdata (.inl .ineq120)) :
    mSatRX ctx.P (modelOfReal ctx.gdata (.inl .ineq120) i) := by
  have hd4 := ctx.g_dk_mem_dartsK hi
  have hd1 : ctx.g (dk ctx.gdata 4 i) ∈ dart1OfFan ctx.V ctx.E :=
    dartsTl_mem hd4.1
  exact mSatRX_ineq120_supply ctx hE hlpineq hmain hi
    (G8Box.dartStd4Box_of_ctx ctx hE hi)
    (SplitFan.dart4_tauVEF_eq_tauq ctx.hfan ctx.hlpfan.2.1 ctx.hlpfan.2.2.2.1 hd1 hd4.2)

/-! ## §2 100% Unconditional closure of `ModelSatR2` and `LpGeoCoreR2` -/

/-- **Unconditional `ModelSatR2` at `ctx.P`** across ALL 226 `FamX` constructors
on a standard contravening fan (`E = ESTD V`). -/
theorem modelSatR2_of_ctx (ctx : LpGeoCtx) (hE : ctx.E = ESTD ctx.V)
    (hc : Kepler.Assembly.Contravening ctx.V)
    (hlpineq : Kepler.Assembly.LpIneqs) (hmain : lp_main_estimate) :
    ModelSatR2 ctx.gdata true ctx.P := by
  intro f i hi hg
  by_cases h97 : isClosedRootFam97 f = true
  · exact modelSatR_of_ctx ctx hE hc hlpineq hmain f i hi (by
      unfold famGuard; rw [ite_eq_left ⟨rfl, h97⟩]; trivial)
  · by_cases harm : isM1TrueGuardArm f = true
    · by_cases h119 : f = .inl .ineq119
      · subst h119; exact mSatRX_ineq119_uncond ctx hE hlpineq hmain hi
      · by_cases h120 : f = .inl .ineq120
        · subst h120; exact mSatRX_ineq120_uncond ctx hE hlpineq hmain hi
        · have hgR : famGuard ctx.gdata true f ctx.P i := by
            have h97f : isClosedRootFam97 f = false := by
              cases hb : isClosedRootFam97 f with
              | false => rfl
              | true => exact absurd hb h97
            have hc97 : ¬((true : Bool) = true ∧ isClosedRootFam97 f = true) := by
              simp [h97f]
            have hcq : ¬((false : Bool) = true ∧
                (f = .inl .ineq119 ∨ f = .inl .ineq120)) := by simp
            unfold famGuard2 famGuard2Var at hg
            rw [ite_eq_right hc97, ite_eq_right hcq] at hg
            unfold famGuard
            rw [ite_eq_right hc97]
            cases f with
            | inl f0 =>
              cases f0 with
              | ineq106 => exact hg
              | ineq119 => exact absurd rfl h119
              | ineq120 => exact absurd rfl h120
              | _ => exact hg
            | RHBLO => exact hg
            | RHBHI => exact hg
            | yy1 | yy2 => exact hg
            | _ =>
              simp [isM1TrueGuardArm, h97f] at harm
          exact modelSatR_of_ctx ctx hE hc hlpineq hmain f i hi hgR
    · have hfalse : isM1TrueGuardArm f = false := by
        cases hb : isM1TrueGuardArm f with
        | false => rfl
        | true => exact absurd hb harm
      rw [famGuard2_of_not_arm hfalse] at hg
      exact hg

/-- G8 (`dartStd4Box`) from `ModelSatX` (1-line corollary via `ModelSatX.toModelSatR2`). -/
theorem dartStd4Box_of_modelSatX {g : GraphData} {P : LpPointX}
    (hM : ModelX.ModelSatX g P) {i : Nat} (hi : i ∈ dartKIdx g 4) :
    dartStd4Box g P i :=
  G8Box.dartStd4Box_of_modelSatR2 hM.toModelSatR2 hi


end Kepler.Text.LP.GeoCore.GeoCoreXBody
end
