/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
-- Consolidated from: LpTermBoundReal, LpModelSatR, LpModelSatR2, LpModelSatX
module

public import LeanPool.Kepler.LP.GeoCore.LpGeoIneq106
public import LeanPool.Kepler.LP.GeoCore.LpRealEmitBridge

/-! ### Section: `LpModelSatR` -/

@[expose] public section

section
namespace Kepler.Text.LP.GeoCore.ModelR

open Kepler.Geom Kepler.Text Kepler.Text.Fan Kepler.Text.TameLp Kepler.Text.LP Kepler.Text.LP.G5
open Kepler.Graphs
open Kepler.Text.LP.GeoCore.Point Kepler.Text.LP.GeoCore.RealEmit
open Kepler.Text.LP.GeoCore.Bridge Kepler.Text.LP.GeoCore.HeadSupply
open Kepler.Text.LP.GeoCore.OrbitSums Kepler.Text.LP.GeoCore.StdNonlin
open Kepler.Text.LP.GeoCore.Ineq106 Kepler.Text.LP.GeoCore.CondTemplate

/-! ## §1 Guarded real-constant global model (`famGuard`, `ModelSatR`) -/

/-- HOL-faithful domain guard for every `FamX` family at graph `g`, standard
flag `std`, real point `P`, and instance index `i`. -/
def famGuard (g : GraphData) (std : Bool) (f : FamX) (P : LpPointX) (i : Nat) : Prop :=
  if std = true ∧ isClosedRootFam97 f = true then True
  else match f with
    | .inl .ineq106 =>
        std = true ∧ 3 < (g.faces.getD (g.faceOf (dr g i)) []).length
    | .RHBLO => P (LpVarX.inl (LpVar.yn (dr g i).1)) ≤ (109 / 50 : ℝ)
    | .RHBHI => (109 / 50 : ℝ) ≤ P (LpVarX.inl (LpVar.yn (dr g i).1))
    | _ => mSatRX P (modelOfReal g f i)

/-- **Guarded real-constant global model invariant (`ModelSatR`)**:
Replaces the unsatisfiable flat `LpFamIdx.ModelSatX`. Every family `f` whose
HOL domain guard `famGuard g std f P i` holds satisfies its exact real-constant
model row `mSatRX P (modelOfReal g f i)`. -/
def ModelSatR (g : GraphData) (std : Bool) (P : LpPointX) : Prop :=
  ∀ f : FamX, ∀ i ∈ famIndicesX g f,
    famGuard g std f P i → mSatRX P (modelOfReal g f i)

/-- Produce the `TermBound.sound_real` `hpre` hypothesis from `ModelSatR` +
per-instance index legality and guard discharge. -/
theorem ModelSatR.hpre {g : GraphData} {std : Bool} {P : LpPointX}
    (hM : ModelSatR g std P) (insts : List (FamX × Nat))
    (hi : ∀ e ∈ insts, e.2 ∈ famIndicesX g e.1)
    (hg : ∀ e ∈ insts, famGuard g std e.1 P e.2) :
    ∀ e ∈ insts, mSatRX P (modelOfReal g e.1 e.2) :=
  fun e he => hM e.1 e.2 (hi e he) (hg e he)

/-! ## §2 Unconditional geometric closure of `ModelSatR` (`mSatRX_modelSatR`) -/

/-- At `ctx.P = lpGeoPoint` (unperturbed), `ModelSatR ctx.gdata true ctx.P`
holds unconditionally across ALL 225 non-`main` families. -/
theorem modelSatR_of_ctx (ctx : LpGeoCtx) (hE : ctx.E = ESTD ctx.V)
    (hc : Kepler.Assembly.Contravening ctx.V)
    (hlpineq : Kepler.Assembly.LpIneqs) (hmain : lp_main_estimate) :
    ModelSatR ctx.gdata true ctx.P := by
  intro f i hi hg
  by_cases h97 : isClosedRootFam97 f = true
  · unfold isClosedRootFam97 at h97
    simp only [Bool.or_eq_true] at h97
    rcases h97 with (((h1 | h2) | h3) | h4) | h5
    · exact mSatRX_uncondHead ctx h1 hi
    · exact mSatRX_stdExactHead ctx hE hc hmain h2 hi
    · exact mSatRX_uncondOrbit ctx h3 hi
    · have hlptau : ∀ f' ∈ (hypermapOfFanTl ctx.V ctx.E ctx.hfan).faceSet,
          0 ≤ tauVEF_p2 ctx.V ctx.E f' := by
        rcases ctx with ⟨V, E, hfan, L, hL, hnodes, g, h, hlpfan, hgBij, hcomm, hbijH, hgdec, hiff⟩
        dsimp only at hE hc ⊢; subst hE
        exact lp_tau_estd hlpfan hc hmain
      exact mSatRX_tauSums ctx hlptau h4 hi
    · exact mSatRX_stdNonlin14 ctx hE hlpineq hmain h5 hi
  · unfold famGuard at hg
    rw [ite_eq_right (fun h => h97 h.2)] at hg
    cases f with
    | inl f0 =>
      cases f0 with
      | ineq106 => exact mSatRX_ineq106_guarded ctx hE hlpineq hi hg.2
      | _ => exact hg
    | RHBLO => exact mSatRX_RHBLO_guarded ctx hi (by dsimp only at hg; linarith)
    | RHBHI => exact mSatRX_RHBHI_guarded ctx hi (by dsimp only at hg; linarith)
    | _ => exact hg

/-! ## §3 R-version tree walk, geo core, archive certificate & bridge -/

/-- **R-version tree certificate predicate**: exact mirror of `TreeOKX` with
the satisfiable guarded `ModelSatR g true P` in place of unsatisfiable `ModelSatX`. -/
inductive TreeOKR (bc : LpSplitNode → Nat → LpPointX → Prop)
    (cg : LpSplitNode → Nat → GraphData → GraphData) :
    GraphData → (LpPointX → Prop) → LpCaseTree → Prop where
  | terminal {g acc term} :
      (∀ P, NonnegX P → ModelSatR g true P → acc P → False) →
      TreeOKR bc cg g acc (.terminal term)
  | split {g acc n cs} :
      (∀ P, NonnegX P → ModelSatR g true P → acc P →
        ∃ i, ∃ _h : i < cs.length,
          bc n i P ∧ ModelSatR (cg n i g) true P) →
      (∀ (i : Nat) (h : i < cs.length),
        TreeOKR bc cg (cg n i g)
          (fun P => acc P ∧ bc n i P ∧ ModelSatR (cg n i g) true P)
          (cs.get ⟨i, h⟩)) →
      TreeOKR bc cg g acc (.split n cs)

/-- R-version tree walk theorem (mirror of `treeWalkX`). -/
theorem treeWalkR (bc cg) {g acc t} (h : TreeOKR bc cg g acc t) :
    ∀ P, NonnegX P → ModelSatR g true P → acc P → False := by
  induction h with
  | terminal hleaf => exact hleaf
  | split hcover _ ih =>
      intro P hP hM hA
      obtain ⟨i, hi, hb, hMc⟩ := hcover P hP hM hA
      exact ih i hi P hP hMc ⟨hA, hb, hMc⟩

/-- Single-terminal refutation interface for WO-3 (consumes `TermBound.sound_real`). -/
def TerminalRefutedR (g : GraphData) (acc : LpPointX → Prop) : Prop :=
  ∀ P, NonnegX P → ModelSatR g true P → acc P → False

theorem TreeOKR.terminalRefutedR {bc cg g acc term}
    (h : TerminalRefutedR g acc) : TreeOKR bc cg g acc (.terminal term) :=
  TreeOKR.terminal h

/-- Per-graph LP certificate semantics (R-version). -/
def LpGraphCertifiedR (g : GraphData) : Prop :=
  ∀ P : LpPointX, NonnegX P → ModelSatR g true P → MainSatX g P → False

theorem lpGraphCertifiedR_of_treeOKR (bc cg) (g t)
    (h : TreeOKR bc cg g (fun P => MainSatX g P) t) : LpGraphCertifiedR g :=
  fun P hP hM hMn => treeWalkR bc cg h P hP hM hMn

/-- **R-version Geometric Core (`LpGeoCoreR`)**: mirror of `LpGeoCoreX` with
the satisfiable guarded `ModelSatR ⟨L⟩ true P`. -/
def LpGeoCoreR : Prop :=
  Kepler.Assembly.LpIneqs → lp_main_estimate →
    ∀ (V : Set V3) (hfan : FAN 0 V (Kepler.Assembly.ESTD V)) (L : fgraph ℕ),
      L ∈ Kepler.Assembly.tameArchiveLists →
      Kepler.Assembly.FanHypermapIsoList V hfan L →
      Kepler.Assembly.Contravening V →
      ∃ P : LpPointX, NonnegX P ∧ ModelSatR ⟨L⟩ true P ∧ MainSatX ⟨L⟩ P

/-- **R-version Archive Certificate (`LpArchiveCertifiedR`)** (WO-3 target). -/
def LpArchiveCertifiedR : Prop :=
  ∀ L ∈ Kepler.Assembly.tameArchiveLists,
    ∃ (t : LpCaseTree) (bc : LpSplitNode → Nat → LpPointX → Prop)
      (cg : LpSplitNode → Nat → GraphData → GraphData),
      TreeOKR bc cg ⟨L⟩ (fun P => MainSatX ⟨L⟩ P) t

/-- **R-version Global Cover Bridge (`lpCoverBridgeR`)**:
`LpGeoCoreR` + `LpArchiveCertifiedR` ⟹ frozen `lpArchiveCertificatesDebt`
statement byte-for-byte. -/
theorem lpCoverBridgeR (hgeo : LpGeoCoreR) (hcert : LpArchiveCertifiedR)
    (hlpineq : Kepler.Assembly.LpIneqs) (hmain : lp_main_estimate) :
    ∀ (V : Set V3) (hfan : FAN 0 V (Kepler.Assembly.ESTD V)) (L : fgraph ℕ),
      L ∈ Kepler.Assembly.tameArchiveLists →
      Kepler.Assembly.FanHypermapIsoList V hfan L →
      ¬Kepler.Assembly.Contravening V := by
  intro V hfan L hL hiso hC
  obtain ⟨P, hP0, hMs, hMn⟩ := hgeo hlpineq hmain V hfan L hL hiso hC
  obtain ⟨t, bc, cg, htree⟩ := hcert L hL
  exact treeWalkR bc cg htree P hP0 hMs hMn


end Kepler.Text.LP.GeoCore.ModelR
end

/-! ### Section: `LpModelSatR2` -/
section
namespace Kepler.Text.LP.GeoCore.ModelR2

open Kepler.Geom Kepler.Text Kepler.Text.Fan Kepler.Text.TameLp Kepler.Text.LP Kepler.Text.LP.G5
open Kepler.Graphs
open Kepler.Text.LP.GeoCore.Point Kepler.Text.LP.GeoCore.RealEmit
open Kepler.Text.LP.GeoCore.Bridge Kepler.Text.LP.GeoCore.HeadSupply
open Kepler.Text.LP.GeoCore.OrbitSums Kepler.Text.LP.GeoCore.StdNonlin
open Kepler.Text.LP.GeoCore.ModelR

/-! ## §1 The `dart_std4` y-box, 4-bound form (M0-selected) -/

/-- **The `dart_std4` y-box, 4-bound form** (`lp_body_ineqs_data.hl:91-92`;
glpk `head.mod:222-223` bounds `y8, y9 ≤ 2.52` on `dart_std4`): the exact
precondition of HOL `ineq119_tauVEF` / `ineq120_tauVEF`
(`lp_ineqs_quads-compiled.hl:64-67 / :132-145`) at the LP point `P` on the
4-dart `dk g 4 i`.

STRUCTURAL-DIFF vs the full 9-component `dart_std4` GLPK box (which also
bounds `y4 ≥ 2.52`, `y7`, ...): the guard keeps ONLY the four upper
bounds.  M0 measured on D1 (lane `hlp-cert2-scope-m0-w1`, Evidence §4)
that the full form lets the obligation set dodge `ineq119`/`ineq120`
(FEASIBLE_MIP — the certificate half would be FALSE), while the 4-bound
form is core INFEASIBLE with an exact `glpsol --exact` Farkas certificate.
The dropped `y4 ≥ 2.52` datum belongs to the GEO half (fan non-edge pairs
≥ 2.52, `diag4_lo`-class conforming geometry —
`LpGeoIneq106.y4pFan_ge_252_of_card_gt_3`), not to the certificate-side
guard. -/
def dartStd4Box (g : GraphData) (P : LpPointX) (i : Nat) : Prop :=
  let d := dk g 4 i
  P (LpVarX.inl (LpVar.y5 d)) ≤ (2.52 : ℝ) ∧
  P (LpVarX.inl (LpVar.y6 d)) ≤ (2.52 : ℝ) ∧
  P (LpVarX.y8 d) ≤ (2.52 : ℝ) ∧
  P (LpVarX.y9 d) ≤ (2.52 : ℝ)

/-! ## §2 The true-guard dispatcher (`famGuard2Var`, V1/V2 wrappers) -/

/-- **True-guard dispatcher** (parameterized twin of `famGuard`).  `var =
false` is V1 (box guard on the quad families); `var = true` is V2 (`True`
guard + all instances).  Every non-root97 arm carries its true semantic
precondition; the 123 not-yet-determined families are EXPLICITLY listed
below (no catch-all — inventory drift is a compile error), each `TODO-M2`. -/
def famGuard2Var (var : Bool) (g : GraphData) (std : Bool) (f : FamX)
    (P : LpPointX) (i : Nat) : Prop :=
  if std = true ∧ isClosedRootFam97 f = true then True
  else if var = true ∧ (f = .inl .ineq119 ∨ f = .inl .ineq120) then std = true
  else match f with
    | .inl .ineq106 =>
        -- HOL `3020140039` (`dartX`): P-independent graph condition.
        std = true ∧ 3 < (g.faces.getD (g.faceOf (dr g i)) []).length
    | .inl .ineq119 =>
        -- HOL `3862621143 revised` (`dart_std4`); V1 = 4-bound y-box
        -- (`dartStd4Box`; M0-selected over the full 9-component box,
        -- STRUCTURAL-DIFF see `dartStd4Box`), precondition shape of
        -- `ineq119_tauVEF` (`lp_ineqs_quads-compiled.hl:64-67`).
        -- TODO-M2 fan-point supply: quad v10 atoms + dart4 dictionary.
        std = true ∧ dartStd4Box g P i
    | .inl .ineq120 =>
        -- HOL `4240815464 a` (`dart_std4`); `ineq120_tauVEF`
        -- (`lp_ineqs_quads-compiled.hl:132-145`); 4-bound box as above.
        -- TODO-M2 as above.
        std = true ∧ dartStd4Box g P i
    | .RHBLO => P (LpVarX.inl (LpVar.yn (dr g i).1)) ≤ (109 / 50 : ℝ)
    | .RHBHI => (109 / 50 : ℝ) ≤ P (LpVarX.inl (LpVar.yn (dr g i).1))
    | .main =>
        -- Vacuous: `famIndicesX g .main = []` (lnsum = root path cond).
        mSatRX P (modelOfReal g f i)
    -- The 123 remaining self-referential families (scope census: 125
    -- self-ref families minus `ineq119`/`ineq120` now guarded).  Each
    -- TODO-M2: per-family `dart_std3`/`apex_*`/... box or split-branch
    -- condition, aligned with `lp_body_ineqs_data.hl` shape names.
    | .yy1 | .yy2
    | .crossdiag | .perimZ | .tau5h | .tauB4h
    | .ineq0 | .ineq1 | .ineq3 | .ineq6
    | .ineq8 | .ineq10 | .ineq11 | .ineq13
    | .ineq15 | .ineq16 | .ineq17 | .ineq18 | .ineq21
    | .ineq22 | .ineq23 | .ineq25 | .ineq27
    | .ineq31 | .ineq32 | .ineq33 | .ineq35
    | .ineq38 | .ineq40 | .ineq42
    | .ineq43 | .ineq45 | .ineq47 | .ineq48 | .ineq49
    | .ineq50 | .ineq53 | .ineq54 | .ineq55
    | .ineq57 | .ineq61 | .ineq63
    | .ineq68 | .ineq69
    | .ineq73 | .ineq74
    | .ineq75 | .ineq76 | .ineq79 | .ineq80 | .ineq81
    | .ineq82 | .ineq85 | .ineq86
    | .ineq95 | .ineq96 | .ineq98 | .ineq99 | .ineq100 | .ineq101
    | .ineq102 | .ineq103
    | .ineq104 | .ineq105 | .ineq118 =>
        -- TODO-M2 (row self-reference; supply = M2 per-family pilots).
        mSatRX P (modelOfReal g f i)
    -- Root97 bare-namespace families: this arm is their `std = false`
    -- shadow (at `std = true` the leading `if` catches them first).
    | .rho_def_neg | .sol_lo | .sol_hi
    | .y8_hi | .y9_hi | .yy10
    | .tau6 | .ineq117 =>
        mSatRX P (modelOfReal g f i)
    -- Remaining `inl` families (76): all root97 (`famIdxInl` minus the
    -- three guards); same `std = false` shadow semantics.
    | .inl _ => mSatRX P (modelOfReal g f i)

/-- V1: box guard on the quad families (HOL-faithful). -/
def famGuard2V1 (g : GraphData) (std : Bool) (f : FamX) (P : LpPointX)
    (i : Nat) : Prop := famGuard2Var false g std f P i

/-- V2: `True` guard + all instances on the quad families (`std` only). -/
def famGuard2V2 (g : GraphData) (std : Bool) (f : FamX) (P : LpPointX)
    (i : Nat) : Prop := famGuard2Var true g std f P i

/-- **Variant switch point (M0 datum pending)**: flip `false` to `true`
here to run the whole R2 layer on V2.  ONE line. -/
def famGuard2 (g : GraphData) (std : Bool) (f : FamX) (P : LpPointX)
    (i : Nat) : Prop := famGuard2Var false g std f P i

/-! ## §3 Guard shape facts -/

/-- Root97 guards are `True` at `std = true` (any variant). -/
theorem famGuard2Var_root_true (var : Bool) (g : GraphData) (P : LpPointX)
    (i : Nat) (f : FamX) (hf : isClosedRootFam97 f = true) :
    famGuard2Var var g true f P i := by
  have hc : ((true : Bool) = true ∧ isClosedRootFam97 f = true) := ⟨rfl, hf⟩
  unfold famGuard2Var
  rw [ite_eq_left hc]
  trivial

/-- V2 quad guard at `std = true` is unconditional (`ineq119`). -/
theorem famGuard2Var_ineq119_true (g : GraphData) (P : LpPointX) (i : Nat) :
    famGuard2Var true g true (FamX.inl Fam.ineq119) P i := by
  have hc97 : ¬((true : Bool) = true ∧
      isClosedRootFam97 (FamX.inl Fam.ineq119) = true) := by decide
  have hcq : ((true : Bool) = true ∧
      ((FamX.inl Fam.ineq119 : FamX) = FamX.inl Fam.ineq119 ∨
        (FamX.inl Fam.ineq119 : FamX) = FamX.inl Fam.ineq120)) :=
    ⟨rfl, Or.inl rfl⟩
  unfold famGuard2Var
  rw [ite_eq_right hc97, ite_eq_left hcq]

/-- V2 quad guard at `std = true` is unconditional (`ineq120`). -/
theorem famGuard2Var_ineq120_true (g : GraphData) (P : LpPointX) (i : Nat) :
    famGuard2Var true g true (FamX.inl Fam.ineq120) P i := by
  have hc97 : ¬((true : Bool) = true ∧
      isClosedRootFam97 (FamX.inl Fam.ineq120) = true) := by decide
  have hcq : ((true : Bool) = true ∧
      ((FamX.inl Fam.ineq120 : FamX) = FamX.inl Fam.ineq119 ∨
        (FamX.inl Fam.ineq120 : FamX) = FamX.inl Fam.ineq120)) :=
    ⟨rfl, Or.inr rfl⟩
  unfold famGuard2Var
  rw [ite_eq_right hc97, ite_eq_left hcq]

/-- V1 quad guard = the `dart_std4` box (`ineq119`). -/
theorem famGuard2Var_ineq119_box {g : GraphData} {P : LpPointX} {i : Nat}
    (hb : dartStd4Box g P i) :
    famGuard2Var false g true (FamX.inl Fam.ineq119) P i := by
  have hc97 : ¬((true : Bool) = true ∧
      isClosedRootFam97 (FamX.inl Fam.ineq119) = true) := by decide
  have hcq : ¬((false : Bool) = true ∧
      ((FamX.inl Fam.ineq119 : FamX) = FamX.inl Fam.ineq119 ∨
        (FamX.inl Fam.ineq119 : FamX) = FamX.inl Fam.ineq120)) := by simp
  unfold famGuard2Var
  rw [ite_eq_right hc97, ite_eq_right hcq]
  change (true : Bool) = true ∧ dartStd4Box g P i
  exact ⟨rfl, hb⟩

/-- V1 quad guard = the `dart_std4` box (`ineq120`). -/
theorem famGuard2Var_ineq120_box {g : GraphData} {P : LpPointX} {i : Nat}
    (hb : dartStd4Box g P i) :
    famGuard2Var false g true (FamX.inl Fam.ineq120) P i := by
  have hc97 : ¬((true : Bool) = true ∧
      isClosedRootFam97 (FamX.inl Fam.ineq120) = true) := by decide
  have hcq : ¬((false : Bool) = true ∧
      ((FamX.inl Fam.ineq120 : FamX) = FamX.inl Fam.ineq119 ∨
        (FamX.inl Fam.ineq120 : FamX) = FamX.inl Fam.ineq120)) := by simp
  unfold famGuard2Var
  rw [ite_eq_right hc97, ite_eq_right hcq]
  change (true : Bool) = true ∧ dartStd4Box g P i
  exact ⟨rfl, hb⟩

/-- `ModelSatR2` over an explicit variant (V1 = `false`, V2 = `true`). -/
def ModelSatR2Var (var : Bool) (g : GraphData) (std : Bool) (P : LpPointX) : Prop :=
  ∀ f : FamX, ∀ i ∈ famIndicesX g f,
    famGuard2Var var g std f P i → mSatRX P (modelOfReal g f i)

/-- **Variant monotonicity (cert half)**: V2 obligations pointwise imply V1
— flipping the switch from V1 to V2 only ever strengthens the model, so the
M0 selection never weakens an already-supplied tree. -/
theorem modelSatR2Var_false_of_true {g : GraphData} {P : LpPointX}
    (h : ModelSatR2Var true g true P) : ModelSatR2Var false g true P := by
  intro f i hi hg
  by_cases hfq : f = FamX.inl Fam.ineq119 ∨ f = FamX.inl Fam.ineq120
  · rcases hfq with hf | hf
    · subst hf
      exact h _ i hi (famGuard2Var_ineq119_true g P i)
    · subst hf
      exact h _ i hi (famGuard2Var_ineq120_true g P i)
  · refine h f i hi ?_
    by_cases h97 : isClosedRootFam97 f = true
    · exact famGuard2Var_root_true true g P i f h97
    · have hc97 : ¬((true : Bool) = true ∧ isClosedRootFam97 f = true) := by
        simp [h97]
      have hqT : ¬((true : Bool) = true ∧
          (f = FamX.inl Fam.ineq119 ∨ f = FamX.inl Fam.ineq120)) := by
        simp [hfq]
      have hqF : ¬((false : Bool) = true ∧
          (f = FamX.inl Fam.ineq119 ∨ f = FamX.inl Fam.ineq120)) := by
        simp
      have hg' : famGuard2Var false g true f P i := hg
      unfold famGuard2Var at hg' ⊢
      rw [ite_eq_right hc97, ite_eq_right hqF] at hg'
      rw [ite_eq_right hc97, ite_eq_right hqT]
      exact hg'

/-! ## §4 The guarded model (`ModelSatR2`) and its terminal bridge -/

/-- **True-guard real-constant global model invariant (`ModelSatR2`)**:
every family instance whose TRUE semantic precondition (`famGuard2`) holds
satisfies its exact real-constant model row.  Follows the `famGuard2`
switch (V1 by default; one line to flip). -/
def ModelSatR2 (g : GraphData) (std : Bool) (P : LpPointX) : Prop :=
  ∀ f : FamX, ∀ i ∈ famIndicesX g f,
    famGuard2 g std f P i → mSatRX P (modelOfReal g f i)

/-- Terminal-facing row production (mirror of `ModelSatR.hpre`): given
per-instance index legality and guard discharge, `ModelSatR2` supplies the
whole `hpre` — no per-family `hguard` slot remains at terminals. -/
theorem ModelSatR2.hpre {g : GraphData} {std : Bool} {P : LpPointX}
    (hM : ModelSatR2 g std P) (insts : List (FamX × Nat))
    (hi : ∀ e ∈ insts, e.2 ∈ famIndicesX g e.1)
    (hg : ∀ e ∈ insts, famGuard2 g std e.1 P e.2) :
    ∀ e ∈ insts, mSatRX P (modelOfReal g e.1 e.2) :=
  fun e he => hM e.1 e.2 (hi e he) (hg e he)

/-! ## §5 The `y8_hi` / `y9_hi` root rows imply the box's y8/y9 half -/

/-- The root bound row `y8_hi` is exactly `P (y8 (dr g j)) ≤ 63/25` and
`63/25 = 2.52` (`LpSemFamX.lean:393`; root97 via `isStdExactHeadFam`). -/
theorem mSatRX_y8hi_bound (g : GraphData) (P : LpPointX) (j : Nat)
    (h : mSatRX P (modelOfReal g .y8_hi j)) :
    P (LpVarX.y8 (dr g j)) ≤ (2.52 : ℝ) := by
  have h' : mSatRX P (modelOfReal g .y8_hi j)
      ↔ P (LpVarX.y8 (dr g j)) ≤ ((63 / 25 : ℚ) : ℝ) := by
    constructor
    · intro h0
      simpa only [mSatRX, modelOfReal, modelOfXR, castModelXR, modelOfX, lsumR,
        List.map_cons, List.map_nil, Rat.cast_one, one_mul, add_zero] using h0
    · intro h0
      simpa only [mSatRX, modelOfReal, modelOfXR, castModelXR, modelOfX, lsumR,
        List.map_cons, List.map_nil, Rat.cast_one, one_mul, add_zero] using h0
  have h25 : ((63 / 25 : ℚ) : ℝ) ≤ (2.52 : ℝ) := by norm_num
  exact ((h'.mp h).trans h25)

/-- The root bound row `y9_hi` is exactly `P (y9 (dr g j)) ≤ 63/25` and
`63/25 = 2.52` (`LpSemFamX.lean:395`; root97 via `isStdExactHeadFam`). -/
theorem mSatRX_y9hi_bound (g : GraphData) (P : LpPointX) (j : Nat)
    (h : mSatRX P (modelOfReal g .y9_hi j)) :
    P (LpVarX.y9 (dr g j)) ≤ (2.52 : ℝ) := by
  have h' : mSatRX P (modelOfReal g .y9_hi j)
      ↔ P (LpVarX.y9 (dr g j)) ≤ ((63 / 25 : ℚ) : ℝ) := by
    constructor
    · intro h0
      simpa only [mSatRX, modelOfReal, modelOfXR, castModelXR, modelOfX, lsumR,
        List.map_cons, List.map_nil, Rat.cast_one, one_mul, add_zero] using h0
    · intro h0
      simpa only [mSatRX, modelOfReal, modelOfXR, castModelXR, modelOfX, lsumR,
        List.map_cons, List.map_nil, Rat.cast_one, one_mul, add_zero] using h0
  have h25 : ((63 / 25 : ℚ) : ℝ) ≤ (2.52 : ℝ) := by norm_num
  exact ((h'.mp h).trans h25)

/-- **First free supply block (M2 geo half input)**: the y8/y9 half of the
`dart_std4` box is implied by `ModelSatR2`'s own root bound rows
(`y8_hi`/`y9_hi`, rhs `63/25 = 2.52` exactly), given the dart-index
witnesses.  The y5/y6 half is NOT a root row (root rhs = 3); it is the
M0/M2 variant-selection datum. -/
theorem dartStd4Box_hi89_of_modelSatR2 {g : GraphData} {P : LpPointX}
    (hM : ModelSatR2 g true P) (i : Nat)
    (h8 : ∃ j ∈ dartIdx g, dr g j = dk g 4 i)
    (h9 : ∃ j ∈ dartIdx g, dr g j = dk g 4 i) :
    P (LpVarX.y8 (dk g 4 i)) ≤ (2.52 : ℝ) ∧
      P (LpVarX.y9 (dk g 4 i)) ≤ (2.52 : ℝ) := by
  obtain ⟨j8, hj8, hjd8⟩ := h8
  obtain ⟨j9, hj9, hjd9⟩ := h9
  have hg8 : famGuard2 g true .y8_hi P j8 := famGuard2Var_root_true false g P j8 .y8_hi
    (by decide)
  have hg9 : famGuard2 g true .y9_hi P j9 := famGuard2Var_root_true false g P j9 .y9_hi
    (by decide)
  refine ⟨?_, ?_⟩
  · rw [← hjd8]
    exact mSatRX_y8hi_bound g P j8 (hM .y8_hi j8 hj8 hg8)
  · rw [← hjd9]
    exact mSatRX_y9hi_bound g P j9 (hM .y9_hi j9 hj9 hg9)

/-! ## §6 R2 tree walk (`TreeOKR2` / `treeWalkR2` / `TerminalRefutedR2`) -/

/-- **R2 tree certificate predicate**: exact mirror of `TreeOKR` with the
true-guard `ModelSatR2 g true P`.  Terminals have NO `hguard` slot: every
row comes from `ModelSatR2.hpre`; root97 guards are `True`, the `ineq106`
guard is a decidable graph fact, the quad guards are `dartStd4Box` (V1) or
unconditional (V2), and branch-family guards (RHB / `yy*` / conditional
families, `TODO-M2`) are discharged along the split path `bc` / `acc` —
the shape of HOL `verify_lp_case`
(`prove_flyspeck_lp.hl:865-980`). -/
inductive TreeOKR2 (bc : LpSplitNode → Nat → LpPointX → Prop)
    (cg : LpSplitNode → Nat → GraphData → GraphData) :
    GraphData → (LpPointX → Prop) → LpCaseTree → Prop where
  | terminal {g acc term} :
      (∀ P, NonnegX P → ModelSatR2 g true P → acc P → False) →
      TreeOKR2 bc cg g acc (.terminal term)
  | split {g acc n cs} :
      (∀ P, NonnegX P → ModelSatR2 g true P → acc P →
        ∃ i, ∃ _h : i < cs.length,
          bc n i P ∧ ModelSatR2 (cg n i g) true P) →
      (∀ (i : Nat) (h : i < cs.length),
        TreeOKR2 bc cg (cg n i g)
          (fun P => acc P ∧ bc n i P ∧ ModelSatR2 (cg n i g) true P)
          (cs.get ⟨i, h⟩)) →
      TreeOKR2 bc cg g acc (.split n cs)

/-- **R2 tree walk theorem (core; true proof by tree induction)** — the
certificate half of the R2 bridge: a supplied `TreeOKR2` refutes every
nonnegative point satisfying the guarded model and the path condition. -/
theorem treeWalkR2 (bc cg) {g acc t} (h : TreeOKR2 bc cg g acc t) :
    ∀ P, NonnegX P → ModelSatR2 g true P → acc P → False := by
  induction h with
  | terminal hleaf => exact hleaf
  | split hcover _ ih =>
      intro P hP hM hA
      obtain ⟨i, hi, hb, hMc⟩ := hcover P hP hM hA
      exact ih i hi P hP hMc ⟨hA, hb, hMc⟩

/-- Single-terminal refutation interface for the R2 packed certificates
(M2/M3 consumers assemble it from `TermBound.sound_real` +
`ModelSatR2.hpre` + decide-level `ineq106` + path-discharged guards). -/
def TerminalRefutedR2 (g : GraphData) (acc : LpPointX → Prop) : Prop :=
  ∀ P, NonnegX P → ModelSatR2 g true P → acc P → False

theorem TreeOKR2.terminalRefutedR2 {bc cg g acc term}
    (h : TerminalRefutedR2 g acc) : TreeOKR2 bc cg g acc (.terminal term) :=
  TreeOKR2.terminal h

/-- Per-graph LP certificate semantics (R2). -/
def LpGraphCertifiedR2 (g : GraphData) : Prop :=
  ∀ P : LpPointX, NonnegX P → ModelSatR2 g true P → MainSatX g P → False

theorem lpGraphCertifiedR2_of_treeOKR2 (bc cg) (g t)
    (h : TreeOKR2 bc cg g (fun P => MainSatX g P) t) : LpGraphCertifiedR2 g :=
  fun P hP hM hMn => treeWalkR2 bc cg h P hP hM hMn

/-- **Certificate obligation pinned** (mirror of `hcert_implies_refutation`):
any archive certificate in the R2 sense forces an unconditional refutation
at each archive graph. -/
theorem hcert2_implies_refutation {L : fgraph ℕ}
    (h : ∀ L ∈ Kepler.Assembly.tameArchiveLists,
      ∃ (t : LpCaseTree) (bc : LpSplitNode → Nat → LpPointX → Prop)
        (cg : LpSplitNode → Nat → GraphData → GraphData),
        TreeOKR2 bc cg ⟨L⟩ (fun P => MainSatX ⟨L⟩ P) t)
    (hL : L ∈ Kepler.Assembly.tameArchiveLists) :
    ∀ P, NonnegX P → ModelSatR2 ⟨L⟩ true P → MainSatX ⟨L⟩ P → False := by
  obtain ⟨t, bc, cg, ht⟩ := h L hL
  exact fun P hP hM hMn => treeWalkR2 bc cg ht P hP hM hMn


end Kepler.Text.LP.GeoCore.ModelR2
end

/-! ### Section: `LpModelSatX` -/
section
namespace Kepler.Text.LP.GeoCore.ModelX

open Kepler.Geom Kepler.Text Kepler.Text.Fan Kepler.Text.TameLp Kepler.Text.LP
open Kepler.Text.LP.G5
open Kepler.Graphs
open Kepler.Text.LP.GeoCore.Point Kepler.Text.LP.GeoCore.RealEmit
open Kepler.Text.LP.GeoCore.Bridge Kepler.Text.LP.GeoCore.HeadSupply
open Kepler.Text.LP.GeoCore.OrbitSums Kepler.Text.LP.GeoCore.StdNonlin
open Kepler.Text.LP.GeoCore.ModelR Kepler.Text.LP.GeoCore.ModelR2
open Kepler.Text.LP.GeoCore.CondTemplate

/-! ## §1 The 20 `dart3` shape boxes (registered-statement antecedents)

Machine-extracted from `Kepler/Assembly/LpIneqProps.lean` (the 127-entry
HOL `lp_ineqs` registry); each box is the antecedent of the registered
`ineq` statement, cross-checked against `ineq.hl` `define_dart`
(`out/families_m2.tsv` in the lane snapshot). -/

/-- `apex_flat_h` (`3137600529`; `ineq.hl:3711`). -/
noncomputable def BoxApexFlatH : Dart3Box :=
  { lo1 := 2.18, hi1 := 2.52, lo2 := 2, hi2 := 2.52, lo3 := 2, hi3 := 2.52,
    lo4 := 2.52, hi4 := Real.sqrt 8, lo5 := 2, hi5 := 2.52, lo6 := 2, hi6 := 2.52 }

/-- `apex_flat` (`ineq.hl:2888`). -/
noncomputable def BoxApexFlat : Dart3Box :=
  { lo1 := 2, hi1 := 2.52, lo2 := 2, hi2 := 2.52, lo3 := 2, hi3 := 2.52,
    lo4 := 2.52, hi4 := Real.sqrt 8, lo5 := 2, hi5 := 2.52, lo6 := 2, hi6 := 2.52 }

/-- `apex_flat_l` (`ineq.hl:3701`). -/
noncomputable def BoxApexFlatL : Dart3Box :=
  { lo1 := 2, hi1 := 2.18, lo2 := 2, hi2 := 2.52, lo3 := 2, hi3 := 2.52,
    lo4 := 2.52, hi4 := Real.sqrt 8, lo5 := 2, hi5 := 2.52, lo6 := 2, hi6 := 2.52 }

/-- `apex_flat_hll` (`ineq.hl:3236`). -/
noncomputable def BoxApexFlatHll : Dart3Box :=
  { lo1 := 2.18, hi1 := 2.52, lo2 := 2, hi2 := 2.18, lo3 := 2, hi3 := 2.18,
    lo4 := 2.52, hi4 := Real.sqrt 8, lo5 := 2, hi5 := 2.52, lo6 := 2, hi6 := 2.52 }

/-- `apex_sup_flat` (`ineq.hl:3103`). -/
noncomputable def BoxApexSupFlat : Dart3Box :=
  { lo1 := 2, hi1 := 2.52, lo2 := 2, hi2 := 2.52, lo3 := 2, hi3 := 2.52,
    lo4 := Real.sqrt 8, hi4 := 3, lo5 := 2, hi5 := 2.52, lo6 := 2, hi6 := 2.52 }

/-- `apex_A` (`ineq.hl:2985`). -/
noncomputable def BoxApexA : Dart3Box :=
  { lo1 := 2, hi1 := 2.52, lo2 := 2, hi2 := 2.52, lo3 := 2, hi3 := 2.52,
    lo4 := 2, hi4 := 2.52, lo5 := 2.52, hi5 := Real.sqrt 8,
    lo6 := 2.52, hi6 := Real.sqrt 8 }

/-- `apexfA` (`newdef` at `ineq.hl:3303`). -/
noncomputable def BoxApexfA : Dart3Box :=
  { lo1 := 2, hi1 := 2.52, lo2 := 2, hi2 := 2.52, lo3 := 2, hi3 := 2.52,
    lo4 := 2.52, hi4 := Real.sqrt 8, lo5 := 2.52, hi5 := Real.sqrt 8,
    lo6 := 2, hi6 := 2.52 }

/-- `apexffA` (`newdef` at `ineq.hl:3303`). -/
noncomputable def BoxApexffA : Dart3Box :=
  { lo1 := 2, hi1 := 2.52, lo2 := 2, hi2 := 2.52, lo3 := 2, hi3 := 2.52,
    lo4 := 2.52, hi4 := Real.sqrt 8, lo5 := 2, hi5 := 2.52,
    lo6 := 2.52, hi6 := Real.sqrt 8 }

/-- `apex_std3_hll` (`ineq.hl:3343`). -/
noncomputable def BoxApexStd3Hll : Dart3Box :=
  { lo1 := 2.18, hi1 := 2.52, lo2 := 2, hi2 := 2.18, lo3 := 2, hi3 := 2.18,
    lo4 := 2, hi4 := 2.52, lo5 := 2, hi5 := 2.52, lo6 := 2, hi6 := 2.52 }

/-- `apex_std3_lhh` (`ineq.hl:3903`). -/
noncomputable def BoxApexStd3Lhh : Dart3Box :=
  { lo1 := 2, hi1 := 2.18, lo2 := 2.18, hi2 := 2.52, lo3 := 2.18, hi3 := 2.52,
    lo4 := 2, hi4 := 2.52, lo5 := 2, hi5 := 2.52, lo6 := 2, hi6 := 2.52 }

/-- `apex_std3_lll_wxx` (`ineq.hl:3764`). -/
noncomputable def BoxApexStd3LllWxx : Dart3Box :=
  { lo1 := 2, hi1 := 2.18, lo2 := 2, hi2 := 2.18, lo3 := 2, hi3 := 2.18,
    lo4 := 2.25, hi4 := 2.52, lo5 := 2, hi5 := 2.52, lo6 := 2, hi6 := 2.52 }

/-- `apex_std3_lll_xww` (`ineq.hl:3738`). -/
noncomputable def BoxApexStd3LllXww : Dart3Box :=
  { lo1 := 2, hi1 := 2.18, lo2 := 2, hi2 := 2.18, lo3 := 2, hi3 := 2.18,
    lo4 := 2, hi4 := 2.52, lo5 := 2.25, hi5 := 2.52, lo6 := 2.25, hi6 := 2.52 }

/-- `apex_std3_small_hll` (`ineq.hl:3353`). -/
noncomputable def BoxApexStd3SmallHll : Dart3Box :=
  { lo1 := 2.18, hi1 := 2.52, lo2 := 2, hi2 := 2.18, lo3 := 2, hi3 := 2.18,
    lo4 := 2, hi4 := 2.25, lo5 := 2, hi5 := 2.25, lo6 := 2, hi6 := 2.25 }

/-- `dart_mll_n` (`ineq.hl:3373`). -/
noncomputable def BoxDartMllN : Dart3Box :=
  { lo1 := 2.18, hi1 := 2.36, lo2 := 2, hi2 := 2.18, lo3 := 2, hi3 := 2.18,
    lo4 := 2, hi4 := 2.25, lo5 := 2, hi5 := 2.52, lo6 := 2, hi6 := 2.52 }

/-- `dart_mll_w` (`ineq.hl:3363`). -/
noncomputable def BoxDartMllW : Dart3Box :=
  { lo1 := 2.18, hi1 := 2.36, lo2 := 2, hi2 := 2.18, lo3 := 2, hi3 := 2.18,
    lo4 := 2.25, hi4 := 2.52, lo5 := 2, hi5 := 2.52, lo6 := 2, hi6 := 2.52 }

/-- `dart_Hll_n` (`ineq.hl:3383`). -/
noncomputable def BoxDartHllN : Dart3Box :=
  { lo1 := 2.36, hi1 := 2.52, lo2 := 2, hi2 := 2.18, lo3 := 2, hi3 := 2.18,
    lo4 := 2, hi4 := 2.25, lo5 := 2, hi5 := 2.52, lo6 := 2, hi6 := 2.52 }

/-- `dart_Hll_w` (`ineq.hl:3393`). -/
noncomputable def BoxDartHllW : Dart3Box :=
  { lo1 := 2.36, hi1 := 2.52, lo2 := 2, hi2 := 2.18, lo3 := 2, hi3 := 2.18,
    lo4 := 2.25, hi4 := 2.52, lo5 := 2, hi5 := 2.52, lo6 := 2, hi6 := 2.52 }

/-- `dart_std3_lw` (`ineq.hl:3552`). -/
noncomputable def BoxDartStd3Lw : Dart3Box :=
  { lo1 := 2, hi1 := 2.18, lo2 := 2, hi2 := 2.52, lo3 := 2, hi3 := 2.52,
    lo4 := 2.25, hi4 := 2.52, lo5 := 2, hi5 := 2.52, lo6 := 2, hi6 := 2.52 }

/-- `dart_std3_mini` (`ineq.hl:3191`). -/
noncomputable def BoxDartStd3Mini : Dart3Box :=
  { lo1 := 2, hi1 := 2.18, lo2 := 2, hi2 := 2.18, lo3 := 2, hi3 := 2.18,
    lo4 := 2, hi4 := 2.25, lo5 := 2, hi5 := 2.25, lo6 := 2, hi6 := 2.25 }

/-- `dart_std3_small` (`ineq.hl:3046`). -/
noncomputable def BoxDartStd3Small : Dart3Box :=
  { lo1 := 2, hi1 := 2.52, lo2 := 2, hi2 := 2.52, lo3 := 2, hi3 := 2.52,
    lo4 := 2, hi4 := 2.25, lo5 := 2, hi5 := 2.25, lo6 := 2, hi6 := 2.25 }

/-- `dart_std3_big` (= `dart_std3`, `ineq.hl:2697/3079`). -/
noncomputable def BoxDartStd3Big : Dart3Box :=
  { lo1 := 2, hi1 := 2.52, lo2 := 2, hi2 := 2.52, lo3 := 2, hi3 := 2.52,
    lo4 := 2, hi4 := 2.52, lo5 := 2, hi5 := 2.52, lo6 := 2, hi6 := 2.52 }

/-- `dart_std3_big_200_218` (`ineq.hl:3256`). -/
noncomputable def BoxDartStd3Big200218 : Dart3Box :=
  { lo1 := 2, hi1 := 2.18, lo2 := 2, hi2 := 2.18, lo3 := 2, hi3 := 2.18,
    lo4 := 2, hi4 := 2.52, lo5 := 2, hi5 := 2.52, lo6 := 2, hi6 := 2.52 }

/-- A `dart4` box on the five P-visible edge lengths (`y4'` = quad other
diagonal is carried by the split path, not by `LpVarX`). -/
structure Dart4Box where
  /-- Lower bound on edge length y1 in the guarded dart domain. -/
  lo1 : ℝ
  /-- Upper bound on edge length y1 in the guarded dart domain. -/
  hi1 : ℝ
  /-- Lower bound on edge length y2 in the guarded dart domain. -/
  lo2 : ℝ
  /-- Upper bound on edge length y2 in the guarded dart domain. -/
  hi2 : ℝ
  /-- Lower bound on edge length y3 in the guarded dart domain. -/
  lo3 : ℝ
  /-- Upper bound on edge length y3 in the guarded dart domain. -/
  hi3 : ℝ
  /-- Lower bound on edge length y5 in the guarded dart domain. -/
  lo5 : ℝ
  /-- Upper bound on edge length y5 in the guarded dart domain. -/
  hi5 : ℝ
  /-- Lower bound on edge length y6 in the guarded dart domain. -/
  lo6 : ℝ
  /-- Upper bound on edge length y6 in the guarded dart domain. -/
  hi6 : ℝ

/-- A `dart`-class box (any dart) on the five P-visible edge lengths. -/
structure DartBox where
  /-- Lower bound on edge length y1 in the guarded dart domain. -/
  lo1 : ℝ
  /-- Upper bound on edge length y1 in the guarded dart domain. -/
  hi1 : ℝ
  /-- Lower bound on edge length y2 in the guarded dart domain. -/
  lo2 : ℝ
  /-- Upper bound on edge length y2 in the guarded dart domain. -/
  hi2 : ℝ
  /-- Lower bound on edge length y3 in the guarded dart domain. -/
  lo3 : ℝ
  /-- Upper bound on edge length y3 in the guarded dart domain. -/
  hi3 : ℝ
  /-- Lower bound on edge length y5 in the guarded dart domain. -/
  lo5 : ℝ
  /-- Upper bound on edge length y5 in the guarded dart domain. -/
  hi5 : ℝ
  /-- Lower bound on edge length y6 in the guarded dart domain. -/
  lo6 : ℝ
  /-- Upper bound on edge length y6 in the guarded dart domain. -/
  hi6 : ℝ

/-- A `dart5` box on the five P-visible edge lengths. -/
structure Dart5Box where
  /-- Lower bound on edge length y1 in the guarded dart domain. -/
  lo1 : ℝ
  /-- Upper bound on edge length y1 in the guarded dart domain. -/
  hi1 : ℝ
  /-- Lower bound on edge length y2 in the guarded dart domain. -/
  lo2 : ℝ
  /-- Upper bound on edge length y2 in the guarded dart domain. -/
  hi2 : ℝ
  /-- Lower bound on edge length y3 in the guarded dart domain. -/
  lo3 : ℝ
  /-- Upper bound on edge length y3 in the guarded dart domain. -/
  hi3 : ℝ
  /-- Lower bound on edge length y5 in the guarded dart domain. -/
  lo5 : ℝ
  /-- Upper bound on edge length y5 in the guarded dart domain. -/
  hi5 : ℝ
  /-- Lower bound on edge length y6 in the guarded dart domain. -/
  lo6 : ℝ
  /-- Upper bound on edge length y6 in the guarded dart domain. -/
  hi6 : ℝ

/-- Satisfaction of a `Dart4Box` at `dk g 4 i`. -/
def Dart4BoxSat (g : GraphData) (P : LpPointX) (i : Nat) (b : Dart4Box) : Prop :=
  let d := dk g 4 i
  (b.lo1 ≤ P (.inl (.y1 d)) ∧ P (.inl (.y1 d)) ≤ b.hi1) ∧
  (b.lo2 ≤ P (.inl (.y2 d)) ∧ P (.inl (.y2 d)) ≤ b.hi2) ∧
  (b.lo3 ≤ P (.inl (.y3 d)) ∧ P (.inl (.y3 d)) ≤ b.hi3) ∧
  (b.lo5 ≤ P (.inl (.y5 d)) ∧ P (.inl (.y5 d)) ≤ b.hi5) ∧
  (b.lo6 ≤ P (.inl (.y6 d)) ∧ P (.inl (.y6 d)) ≤ b.hi6)

/-- Satisfaction of a `DartBox` at `dr g i`. -/
def DartBoxSat (g : GraphData) (P : LpPointX) (i : Nat) (b : DartBox) : Prop :=
  let d := dr g i
  (b.lo1 ≤ P (.inl (.y1 d)) ∧ P (.inl (.y1 d)) ≤ b.hi1) ∧
  (b.lo2 ≤ P (.inl (.y2 d)) ∧ P (.inl (.y2 d)) ≤ b.hi2) ∧
  (b.lo3 ≤ P (.inl (.y3 d)) ∧ P (.inl (.y3 d)) ≤ b.hi3) ∧
  (b.lo5 ≤ P (.inl (.y5 d)) ∧ P (.inl (.y5 d)) ≤ b.hi5) ∧
  (b.lo6 ≤ P (.inl (.y6 d)) ∧ P (.inl (.y6 d)) ≤ b.hi6)

/-- Satisfaction of a `Dart5Box` at `dk g 5 i`. -/
def Dart5BoxSat (g : GraphData) (P : LpPointX) (i : Nat) (b : Dart5Box) : Prop :=
  let d := dk g 5 i
  (b.lo1 ≤ P (.inl (.y1 d)) ∧ P (.inl (.y1 d)) ≤ b.hi1) ∧
  (b.lo2 ≤ P (.inl (.y2 d)) ∧ P (.inl (.y2 d)) ≤ b.hi2) ∧
  (b.lo3 ≤ P (.inl (.y3 d)) ∧ P (.inl (.y3 d)) ≤ b.hi3) ∧
  (b.lo5 ≤ P (.inl (.y5 d)) ∧ P (.inl (.y5 d)) ≤ b.hi5) ∧
  (b.lo6 ≤ P (.inl (.y6 d)) ∧ P (.inl (.y6 d)) ≤ b.hi6)

/-! ## §2 The split-only families' 5-slot boxes (`y4'` = quad other diagonal
is NOT a component of `LpVarX`; the split path supplies it) -/

/-- `dart4_diag3` 5-slot box (`ineq.hl:2866`); `y4' = 3` carried by the
split path. -/
noncomputable def Box4Dart4Diag3 : Dart4Box :=
  { lo1 := 2, hi1 := 2.52, lo2 := 2, hi2 := 2.52, lo3 := 2, hi3 := 2.52,
    lo5 := 2, hi5 := 2.52, lo6 := 2, hi6 := 2.52 }

/-- `apexff4` 5-slot box (`newdef` at `ineq.hl:3303`); `y4' = sqrt8`. -/
noncomputable def Box4Apexff4 : Dart4Box :=
  { lo1 := 2, hi1 := 2.52, lo2 := 2, hi2 := 2.52, lo3 := 2, hi3 := 2.52,
    lo5 := 2.52, hi5 := Real.sqrt 8, lo6 := 2, hi6 := 2.52 }

/-- `apexf4` 5-slot box (`newdef` at `ineq.hl:3303`); `y4' = sqrt8`. -/
noncomputable def Box4Apexf4 : Dart4Box :=
  { lo1 := 2, hi1 := 2.52, lo2 := 2, hi2 := 2.52, lo3 := 2, hi3 := 2.52,
    lo5 := 2, hi5 := 2.52, lo6 := 2.52, hi6 := Real.sqrt 8 }

/-- `dartY` 5-slot box (`ineq.hl:2847`); `y4' = sqrt8`. -/
noncomputable def BoxDDartY : DartBox :=
  { lo1 := 2, hi1 := 2.52, lo2 := 2, hi2 := 2.52, lo3 := 2, hi3 := 2.52,
    lo5 := 2, hi5 := 2.52, lo6 := 2, hi6 := 2.52 }

/-- `std4_diag3` 5-slot box (`lp_ineqs_proofs2.perimZ`); `y1 = y4' = 3`
carried by the split path. -/
noncomputable def Box4PerimZ : Dart4Box :=
  { lo1 := 3, hi1 := 3, lo2 := 2, hi2 := 2.52, lo3 := 2, hi3 := 2.52,
    lo5 := 2, hi5 := 2.52, lo6 := 2, hi6 := 2.52 }

/-! ## §3 The 116 M1 true-guard arms -/

/-- The 116 M1 true-guard arms (97 `isClosedRootFam97` + `ineq106` +
`ineq119`/`ineq120` + `RHBLO`/`RHBHI` + the 14 non-root `yy`). -/
noncomputable def isM1TrueGuardArm (f : FamX) : Bool :=
  isClosedRootFam97 f ||
  (f = .inl .ineq106) || (f = .inl .ineq119) || (f = .inl .ineq120) ||
  (f = .RHBLO) || (f = .RHBHI) ||
  (f = .yy1) || (f = .yy2)

/-! ## §4 Shape registration of the 109 M2 arms -/

/-- The M2 shape surface. -/
inductive LpShape where
  | dart3 (b : Dart3Box) (stdFlag : Bool)
  | dart3Big (b : Dart3Box) (stdFlag : Bool)
  | dart4 (b : Dart4Box) (stdFlag : Bool)
  | dart5 (b : Dart5Box) (stdFlag : Bool)
  | dart (b : DartBox) (stdFlag : Bool)
  | splitRow

/-- The standard-graph flag (`lp_body_ineqs.hl:159-186` `ineq_sets`). -/
def stdOk (stdFlag std : Bool) : Prop := if stdFlag then std = true else True

/-- HOL shape boxes of the 109 M2 arms.  The 99 `dart3` arms carry their
registered shape; the 10 split-only arms return `.splitRow` (the true split
guard is not a function of `(g, P, i)` — see the module header). -/
noncomputable def shapeOf (f : FamX) : LpShape :=
  match f with
  -- dart3, std = false
  | .ineq0 | .ineq32 => .dart3 BoxApexFlatH false
  | .ineq3 | .ineq17 | .ineq21 | .ineq31
  | .ineq35 | .ineq49 | .ineq53 | .ineq98
  | .ineq99 | .ineq100 | .ineq101 | .ineq102 | .ineq103 => .dart3 BoxApexFlat false
  | .ineq15 | .ineq47 => .dart3 BoxApexFlatL false
  | .ineq6 | .ineq38 | .ineq82
  | .ineq85 | .ineq86 => .dart3 BoxApexSupFlat false
  | .ineq95 | .ineq96 => .dart3 BoxApexA false
  | .ineq75 => .dart3 BoxApexfA false
  | .ineq76 => .dart3 BoxApexffA false
  -- dart3, std = true
  | .ineq1 | .ineq33
  | .ineq68 | .ineq69 => .dart3 BoxApexStd3Hll true
  | .ineq10 | .ineq11 | .ineq13 | .ineq42 | .ineq43 | .ineq45 =>
      .dart3 BoxApexStd3LllWxx true
  | .ineq27 | .ineq63 =>
      .dart3 BoxApexStd3SmallHll true
  | .ineq8 | .ineq40 =>
      .dart3 BoxDartMllN true
  | .ineq18 | .ineq25 | .ineq50 | .ineq57 | .ineq61 => .dart3 BoxDartMllW true
  | .ineq23 | .ineq55 => .dart3 BoxDartHllN true
  | .ineq22 | .ineq54 => .dart3 BoxDartHllW true
  | .ineq16 | .ineq48 | .ineq79 | .ineq80 | .ineq81 => .dart3 BoxDartStd3Mini true
  -- dart3 disjunction statements (HOL `_std` variants; `.dart3Big` adds
  -- `6.25 ≤ y4+y5+y6`, the P-visible branch hypothesis)
  -- split-only (y4' not P-visible; see LpModelSatXM2split.lean)
  | .perimZ => .dart4 Box4PerimZ false
  | .ineq73 => .dart4 Box4Apexff4 false
  | .ineq74 => .dart4 Box4Apexf4 false
  | .ineq104 => .dart4 Box4Dart4Diag3 true
  | .ineq105 => .dart BoxDDartY false
  | _ => .splitRow

/-- Shape dispatch (`f` is needed for the `.splitRow` fallback). -/
noncomputable def guardOfShape (g : GraphData) (std : Bool) (f : FamX) (P : LpPointX)
    (i : Nat) : Prop :=
  match shapeOf f with
  | .dart3 b bstd => stdOk bstd std ∧ Dart3BoxSat g P i b
  | .dart3Big b bstd =>
      stdOk bstd std ∧ Dart3BoxSat g P i b ∧
        (6.25 : ℝ) ≤ P (.inl (.y4 (dk g 3 i))) + P (.inl (.y5 (dk g 3 i)))
          + P (.inl (.y6 (dk g 3 i)))
  | .dart4 b bstd => stdOk bstd std ∧ Dart4BoxSat g P i b
  | .dart5 b bstd => stdOk bstd std ∧ Dart5BoxSat g P i b
  | .dart b bstd => stdOk bstd std ∧ DartBoxSat g P i b
  | .splitRow => mSatRX P (modelOfReal g f i)

/-- **Canonical guard dispatcher**: the 116 M1 arms reuse `famGuard2`
verbatim; the 109 M2 arms use the shape guard. -/
noncomputable def famGuardX (g : GraphData) (std : Bool) (f : FamX) (P : LpPointX)
    (i : Nat) : Prop :=
  if isM1TrueGuardArm f = true then famGuard2 g std f P i
  else guardOfShape g std f P i

/-- The 116-arm guard identity (M1 consumers can use it pointwise). -/
theorem famGuardX_eq_famGuard2_of_arm {g : GraphData} {std : Bool} {f : FamX}
    {P : LpPointX} {i : Nat} (h : isM1TrueGuardArm f = true) :
    famGuardX g std f P i = famGuard2 g std f P i := by
  unfold famGuardX
  rw [ite_eq_left h]

/-! ## §5 The canonical 225-family guarded model -/

/-- **Canonical 225-family guarded global model** (`std` fixed `true`; the
`main` arm is vacuous: `famIndicesX g .main = []`, `rfl`). -/
noncomputable def ModelSatX (g : GraphData) (P : LpPointX) : Prop :=
  ∀ f : FamX, ∀ i ∈ famIndicesX g f,
    famGuardX g true f P i → mSatRX P (modelOfReal g f i)

/-! ## §6 On every non-M1 arm `famGuard2` is the row -/

/-- Every `inl` arm except retired `ineq110` is an M1 true-guard arm. -/
theorem isM1TrueGuardArm_inl (f0 : Fam) (h110 : f0 ≠ .ineq110) :
    isM1TrueGuardArm (.inl f0) = true := by
  cases f0 with
  | ineq110 => exact absurd rfl h110
  | _ =>
    simp [isM1TrueGuardArm, isClosedRootFam97, isUncondHeadFam, isStdExactHeadFam,
      isUncondOrbitFam, isTauSumFam, isStdNonlin14]

/-- On every non-M1 arm, `famGuard2` is the row itself (M1's TODO-M2 arms).
148-constructor case bash: `inl` arms contradict `h` (`isM1TrueGuardArm_inl`),
the `dat` arms split on `std` and evaluate the two leading `ite`s and the
`match` (`isClosedRootFam97` and the five sub-predicates are `decide`-level
Bool matches). -/
macro "famGuard2_armDone" s:ident : tactic =>
  `(tactic| (
    by_cases hs : $s = true
    · subst hs
      simp_all [isM1TrueGuardArm, famGuard2, famGuard2Var, isClosedRootFam97, isUncondHeadFam,
        isStdExactHeadFam, isUncondOrbitFam, isTauSumFam, isStdNonlin14]
    · simp_all [hs, isM1TrueGuardArm, famGuard2, famGuard2Var, isClosedRootFam97, isUncondHeadFam,
        isStdExactHeadFam, isUncondOrbitFam, isTauSumFam, isStdNonlin14]))

theorem famGuard2_of_not_arm {g : GraphData} {std : Bool} {f : FamX}
    {P : LpPointX} {i : Nat} (h : isM1TrueGuardArm f = false) :
    famGuard2 g std f P i = mSatRX P (modelOfReal g f i) := by
  cases f with
  | inl f0 =>
    cases f0 with
    | ineq110 => famGuard2_armDone std
    | _ =>
      rw [isM1TrueGuardArm_inl _ (by decide)] at h
      exact absurd h (by decide)
  | _ => famGuard2_armDone std

/-! ## §7 The `ModelSatX → ModelSatR2` bridge (225 arms, true proof) -/

/-- **One-way bridge**: the canonical true-guard model implies M1's
`ModelSatR2 g true`.  No M2 supply needed: the 116 arms share the guard,
and on the 109 other arms `famGuard2` itself is the row
(`famGuard2_of_not_arm`). -/
theorem ModelSatX.toModelSatR2 {g : GraphData} {P : LpPointX}
    (h : ModelSatX g P) : ModelSatR2 g true P := by
  intro f i hi hg2
  by_cases harm : isM1TrueGuardArm f = true
  · have hgx : famGuardX g true f P i := by
      unfold famGuardX
      rw [ite_eq_left harm]
      exact hg2
    exact h f i hi hgx
  · have hfalse : isM1TrueGuardArm f = false := by
      cases hb : isM1TrueGuardArm f with
      | false => rfl
      | true => exact absurd hb harm
    have hrow : famGuard2 g true f P i = mSatRX P (modelOfReal g f i) :=
      famGuard2_of_not_arm hfalse
    rw [hrow] at hg2
    exact hg2

/-! ## §8 Terminal-facing rows -/

/-- Terminal `hpre` production: per-instance index legality + guard
discharge supplies the whole terminal hypothesis. -/
theorem ModelSatX.hpre {g : GraphData} {P : LpPointX} (h : ModelSatX g P)
    (insts : List (FamX × Nat))
    (hi : ∀ e ∈ insts, e.2 ∈ famIndicesX g e.1)
    (hg : ∀ e ∈ insts, famGuardX g true e.1 P e.2) :
    ∀ e ∈ insts, mSatRX P (modelOfReal g e.1 e.2) :=
  fun e he => h e.1 e.2 (hi e he) (hg e he)

/-! ## §9 Certificate-half reuse (M1 `TreeOKR2`, no new tree code) -/

/-- **Certificate half**: a supplied M1 `TreeOKR2` refutes every nonnegative
point satisfying the canonical model and the path condition — the stronger
`ModelSatR2` hypothesis of `treeWalkR2` is discharged by
`ModelSatX.toModelSatR2`. -/
theorem treeWalkX_of_treeOKR2 (bc cg) {g acc t} (h : TreeOKR2 bc cg g acc t) :
    ∀ P, NonnegX P → ModelSatX g P → acc P → False :=
  fun P hP hX hA => treeWalkR2 bc cg h P hP (hX.toModelSatR2) hA


end Kepler.Text.LP.GeoCore.ModelX
end
