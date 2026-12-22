/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
module

public import LeanPool.Kepler.LP.GeoCore.LpSplitTau
public import LeanPool.Kepler.LP.GeoCore.LpGeoCoreXBody

/-!
# Lp Tree OKR2F

Kepler.Text.LP.GeoCore.LpTreeOKR2F — Context-transporting B2 split tree
  (`LpGeoState` / `TreeOKGeo` / `treeWalkGeo` / `TreeOKGeo.splitQuad` /
  `TreeOKGeo.splitPent` / `TermBound.sound_real_perm` / `LpArchiveCertifiedGeo` /
  `lpCoverBridgeGeo`), lane `hlp-h2a-split-transport-w1`, 2026-12-10 (PURE ADDITION).

  ## Architectural finding (why `TreeOKGeo` upgrades frozen `TreeOKR2` / `M25.TreeF.TreeOKR2F`)

  1. Frozen `TreeOKR2` (`LpModelSatR2.lean:385`) and `M25.TreeF.TreeOKR2F`
     (`M25/TreeF.lean:27`) keep `P : LpPointX` fixed across parent and child
     and hardcode `ModelSatR2 (cg n i g) true P` (`std = true`) at every child.
  2. On multi-terminal M2.5 graphs (462 face-only graphs; 865 shared splits =
     815 `quad` + 50 `pent`, 0 `hex`), `ModelSatR2 ⟨L⟩ true P ∧ MainSatX ⟨L⟩ P`
     is FEASIBLE (verified on `46026013883`: `max Σ ln = 12.09880359 > 12`),
     so `TreeOKR2` / `LpArchiveCertifiedR2` / `LpArchiveCertifiedR2G` are
     mathematically FALSE on split graphs — and face splits change the fan
     `E → addDiag V E (g d)`, change the witness point `ctx.P → ctx'.P`, and
     drop `std` to `false` (HOL `prove_flyspeck_lp.hl:982, 1006`).
  3. `TreeOKGeo` fixes all three defects cleanly as a **pure addition** with
     **ZERO DEF-FIX to `Kepler.Assembly.lpArchiveCertificatesDebt`**:
     * carries `LpGeoState` (exact Lean mirror of HOL `lp_verification_arg`);
     * transports `LpGeoState` across `quad` (5-way `split4_cases` + `lpCondTrans1`
       + `lpTau_split4`) and `pent` (11-way `split5_cases` + `lpCondTrans1` /
       `lpCondTrans2`) splits covering 865/865 = 100% of M2.5 face-only splits;
     * directly integrates M05-REUSE bound leaves via `TermBound.sound_real_perm`
       and `TermBound.sound_packed_real_perm` (`List.Perm` fix for `hln`);
     * directly embeds M3 / `LpGeoCoreR2_closed` / `TreeOKR2` via
       `TreeOKGeo.ofTreeOKR2` (`GeoCoreXBody.modelSatR2_of_ctx`);
     * proves the exact frozen `Kepler.Assembly.lpArchiveCertificatesDebt`
       signature via `lpCoverBridgeGeo` / `lpArchiveCertificates_of_coverGeo`.

  Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/

@[expose] public section

namespace Kepler.Text.LP.GeoCore.TreeOKR2F

open Kepler.Geom Kepler.Text Kepler.Text.Fan Kepler.Text.TameLp
open Kepler.Assembly (LpIneqs listOfDarts findFaceDarts prevEl)
open Kepler.Graphs (fgraph)
open Kepler.Text.LP Kepler.Text.LP.G5
open Kepler.Text.LP.GeoCore.Point
open Kepler.Text.LP.GeoCore.RealEmit
open Kepler.Text.LP.GeoCore.Bridge
open Kepler.Text.LP.GeoCore.HeadSupply
open Kepler.Text.LP.GeoCore.OrbitSums
open Kepler.Text.LP.GeoCore.ModelR2
open Kepler.Text.LP.GeoCore.GeoCoreR2
open Kepler.Text.LP.GeoCore.GeoCoreR2G
open Kepler.Text.LP.GeoCore.GeoCoreXBody
open Kepler.Text.LP.GeoCore.SplitFan
open Kepler.Text.LP.GeoCore.SplitListComb
open Kepler.Text.LP.GeoCore.SplitTransport
open Kepler.Text.LP.GeoCore.SplitTau

/-! ## §2 `LpGeoState` (exact Lean mirror of HOL `lp_verification_arg`) -/

/-- Context-level state carried along the split tree (exact Lean mirror of
HOL `lp_verification_arg`, `prove_flyspeck_lp.hl:700-713`). -/
structure LpGeoState where
  /-- Fan geometry and its correspondence with the indexed graph. -/
  ctx : LpGeoCtx
  /-- Whether the current fan has exactly the standard edges of the packing. -/
  std : Bool
  hlptau : LpTau ctx.V ctx.E ctx.hfan
  hE_std : std = true → ctx.E = ESTD ctx.V
  hE_sub : ESTD ctx.V ⊆ ctx.E
  hc : Kepler.Assembly.Contravening ctx.V
  hmain_sat : MainSatX ctx.gdata ctx.P

namespace LpGeoState

/-- Construct the root `LpGeoState` from `Contravening V` + `FanHypermapIsoList`
for any `GoodList` graph `L` with `GoodListNodesTl L hL'`. -/
theorem exists_of_root (hmain : lp_main_estimate)
    {V : Set V3} {hfan : FAN 0 V (ESTD V)} {L : fgraph ℕ}
    (hL' : Kepler.Assembly.GoodList L)
    (hnodes : GoodListNodesTl L hL')
    (hiso : Kepler.Assembly.FanHypermapIsoList V hfan L)
    (hc : Kepler.Assembly.Contravening V) :
    ∃ st : LpGeoState, st.ctx.gdata = ⟨L⟩ ∧ st.std = true := by
  obtain ⟨_, g, h, hlpfan, _, hnodes', hgBij, hcomm, hbijH, hgdec, hiff, _, _, _⟩ :=
    Kepler.Text.LP.GeoCore.Iso.contraveningLpCondOfFanIso hc hnodes hiso
  let ctx : LpGeoCtx :=
    { V := V, E := ESTD V, hfan := hfan, L := L, hL := hL', hnodes := hnodes',
      g := g, h := h, hlpfan := hlpfan, hgBij := hgBij, hcomm := hcomm,
      hbijH := hbijH, hgdec := hgdec, hiff := hiff }
  have hVfin : V.Finite := hlpfan.1.2.2.1.1
  exact ⟨{ ctx := ctx
           std := true
           hlptau := lpTau_of_root (hfan := hfan) hlpfan hc hmain
           hE_std := fun _ => rfl
           hE_sub := Set.Subset.rfl
           hc := hc
           hmain_sat := mainSatX_of_contravening g h hbijH hVfin hc }, rfl, rfl⟩

/-- At any unsplit (`std = true`) state, `ModelSatR2` holds unconditionally
(via H1a `GeoCoreXBody.modelSatR2_of_ctx`). -/
theorem modelSatR2_of_std (st : LpGeoState) (hstd : st.std = true)
    (hlpineq : LpIneqs) (hmain : lp_main_estimate) :
    ModelSatR2 st.ctx.gdata true st.ctx.P :=
  modelSatR2_of_ctx st.ctx (st.hE_std hstd) st.hc hlpineq hmain

/-- ALL 54 unconditional head families hold at EVERY `LpGeoState` (root OR split!). -/
theorem uncondHead (st : LpGeoState) {f : FamX} (hf : isUncondHeadFam f = true)
    {i : Nat} (hi : i ∈ famIndicesX st.ctx.gdata f) :
    mSatRX st.ctx.P (modelOfReal st.ctx.gdata f i) :=
  mSatRX_uncondHead st.ctx hf hi

/-- ALL 13 unconditional orbit-sum families hold at EVERY `LpGeoState` (root OR split!). -/
theorem uncondOrbit (st : LpGeoState) {f : FamX} (hf : isUncondOrbitFam f = true)
    {i : Nat} (hi : i ∈ famIndicesX st.ctx.gdata f) :
    mSatRX st.ctx.P (modelOfReal st.ctx.gdata f i) :=
  mSatRX_uncondOrbit st.ctx hf hi

/-- ALL 8 tau-sum families hold at EVERY `LpGeoState` (root OR split!). -/
theorem tauSums (st : LpGeoState) {f : FamX} (hf : isTauSumFam f = true)
    {i : Nat} (hi : i ∈ famIndicesX st.ctx.gdata f) :
    mSatRX st.ctx.P (modelOfReal st.ctx.gdata f i) :=
  mSatRX_tauSums st.ctx st.hlptau hf hi

/-- Every original standard edge `{h p.1, h p.2} ∈ ESTD st.ctx.V` keeps `ye(p) ≤ 2.52`
at EVERY depth of the split tree! -/
theorem stdEdge_le_252 (st : LpGeoState) {p : ℕ × ℕ}
    (hmem : ({st.ctx.h p.1, st.ctx.h p.2} : Set V3) ∈ ESTD st.ctx.V) :
    st.ctx.P (.inl (.ye p)) ≤ 2.52 := by
  have hh0 : (2 : ℝ) * h0 = 2.52 := by unfold h0; norm_num
  obtain ⟨v, w, he, -, -, -, hle⟩ := hmem
  have hdist : dist (st.ctx.h p.1) (st.ctx.h p.2) ≤ 2 * h0 := by
    rcases Set.pair_eq_pair_iff.mp he with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]; exact hle
    · rw [h1, h2, dist_comm]; exact hle
  change dist (st.ctx.g p).1 (st.ctx.g p).2 ≤ 2.52
  rw [st.ctx.hgdec]
  exact hdist.trans_eq hh0

/-- General single-step state transport across `lpCondTrans1` given `hlptau'`. -/
noncomputable def stepSplit (st : LpGeoState) {d : ℕ × ℕ}
    (hd : d ∈ listOfDarts st.ctx.L) (h3 : 3 < (findFaceDarts st.ctx.L d).length)
    (hlptau' : LpTau (lpCondTrans1 st.ctx hd h3).V (lpCondTrans1 st.ctx hd h3).E
      (lpCondTrans1 st.ctx hd h3).hfan) : LpGeoState :=
  { ctx := lpCondTrans1 st.ctx hd h3
    std := false
    hlptau := hlptau'
    hE_std := fun h => absurd h (by decide)
    hE_sub := lpCondTrans1_estd_sub st.ctx hd h3 st.hE_sub
    hc := st.hc
    hmain_sat := lpCondTrans1_mainSatX st.ctx hd h3 st.hmain_sat }

/-- **Quad-split state transport** (discharges `hlptau'` automatically via `lpTau_split4`!). -/
noncomputable def stepQuad (st : LpGeoState) (hlpineq : LpIneqs) {d : ℕ × ℕ}
    (hd : d ∈ listOfDarts st.ctx.L) (h4 : (findFaceDarts st.ctx.L d).length = 4)
    (hb5 : y5Fan st.ctx.V st.ctx.E (st.ctx.g d) ≤ 2.52)
    (hb6 : y6Fan (st.ctx.g d) ≤ 2.52)
    (hb8 : y8Fan st.ctx.V st.ctx.E (st.ctx.g d) ≤ 2.52)
    (hb9 : y9Fan st.ctx.V st.ctx.E (st.ctx.g d) ≤ 2.52)
    (hy4 : y4pFan st.ctx.V st.ctx.E (st.ctx.g d) ≤ 3) : LpGeoState :=
  have h3 : 3 < (findFaceDarts st.ctx.L d).length := by omega
  have hd4 : st.ctx.g d ∈ dartsK 4 (hypermapOfFanTl st.ctx.V st.ctx.E st.ctx.hfan) :=
    ⟨mem_dartsTl (st.ctx.g_mem_dart1 hd), by rw [ctx_face_ncard_eq st.ctx hd, h4]⟩
  st.stepSplit hd h3
    (lpTau_split4 st.ctx.hlpfan st.hlptau hlpineq hd4 (lpCondTrans1 st.ctx hd h3).hfan
      hb5 hb6 hb8 hb9 hy4)

end LpGeoState

/-! ## §3 Context-transporting B2 split tree (`TreeOKGeo` / `treeWalkGeo`) -/

/-- **Context-transporting B2 split tree predicate (`TreeOKGeo`)**:
the HOL-faithful upgrade of `TreeOKR2` / `M25.TreeF.TreeOKR2F`.  Each split
node transitions `st ↦ st'` via `step n i st st'` while matching `cg n i g`,
and accumulates the full ancestor/branch proof chain into the child's `acc`. -/
inductive TreeOKGeo
    (step : LpSplitNode → Nat → LpGeoState → LpGeoState → Prop)
    (cg : LpSplitNode → Nat → GraphData → GraphData) :
    GraphData → (LpGeoState → Prop) → LpCaseTree → Prop where
  | terminal {g acc term} :
      (∀ st : LpGeoState, st.ctx.gdata = g → acc st → False) →
      TreeOKGeo step cg g acc (.terminal term)
  | split {g acc n cs} :
      (∀ st : LpGeoState, st.ctx.gdata = g → acc st →
        ∃ i, ∃ _h : i < cs.length,
          ∃ st' : LpGeoState, st'.ctx.gdata = cg n i g ∧ step n i st st') →
      (∀ (i : Nat) (h : i < cs.length),
        TreeOKGeo step cg (cg n i g)
          (fun st' => ∃ st : LpGeoState, st.ctx.gdata = g ∧ acc st ∧ step n i st st')
          (cs.get ⟨i, h⟩)) →
      TreeOKGeo step cg g acc (.split n cs)

/-- **B2 Tree Walk Theorem**: any supplied `TreeOKGeo` refutes every geometric
state matching `g` and `acc`. -/
theorem treeWalkGeo (step cg) {g acc t} (h : TreeOKGeo step cg g acc t) :
    ∀ st : LpGeoState, st.ctx.gdata = g → acc st → False := by
  induction h with
  | terminal hleaf => exact hleaf
  | split hcover _ ih =>
    intro st hgd hA
    obtain ⟨i, hi, st', hgd', hst⟩ := hcover st hgd hA
    exact ih i hi st' hgd' ⟨st, hgd, hA, hst⟩

/-- **M3 / `TreeOKR2` seamless embedding into `TreeOKGeo`**:
any root (`std = true`) `TreeOKR2` certificate (including all 19,237 M3 graphs!)
immediately yields a `TreeOKGeo` certificate via `GeoCoreXBody.modelSatR2_of_ctx`! -/
theorem TreeOKGeo.ofTreeOKR2 (hlpineq : LpIneqs) (hmain : lp_main_estimate)
    {bc cgR2 g t} (h : TreeOKR2 bc cgR2 g (fun P => MainSatX g P) t)
    (step : LpSplitNode → Nat → LpGeoState → LpGeoState → Prop)
    (cg : LpSplitNode → Nat → GraphData → GraphData)
    {term : LpTerminalCase} :
    TreeOKGeo step cg g (fun st => st.std = true) (.terminal term) := by
  refine TreeOKGeo.terminal ?_
  intro st hgd hstd
  have hM : ModelSatR2 g true st.ctx.P := by
    rw [← hgd]; exact st.modelSatR2_of_std hstd hlpineq hmain
  have hMn : MainSatX g st.ctx.P := by
    rw [← hgd]; exact st.hmain_sat
  exact treeWalkR2 bc cgR2 h st.ctx.P st.ctx.nonnegP hM hMn

/-! ## §4 Standard face-only step relation (`faceSplitStep`) + `splitQuad` & `splitPent` combinators
-/

/-- Branch-condition + state-transition relation for face-only M2.5 splits
(`quad` 5-way and `pent` 11-way — covering 865/865 = 100% of all 462 face-only graphs!). -/
def faceSplitStep (n : LpSplitNode) (i : Nat) (st st' : LpGeoState) : Prop :=
  match n.splitType with
  | .quad =>
    let v0 := (n.splitFace.getD 0 0).natAbs
    let v1 := (n.splitFace.getD 1 0).natAbs
    let v2 := (n.splitFace.getD 2 0).natAbs
    let v3 := (n.splitFace.getD 3 0).natAbs
    let a := st.ctx.P (.inl (.ye (v0, v2)))
    let b := st.ctx.P (.inl (.ye (v1, v3)))
    match i with
    | 0 => a ≤ b ∧ a ≤ sqrt8 ∧ st'.ctx.V = st.ctx.V ∧ st'.ctx.h = st.ctx.h ∧
           st'.ctx.E = addDiag st.ctx.V st.ctx.E (st.ctx.g (v1, v2))
    | 1 => b ≤ a ∧ b ≤ sqrt8 ∧ st'.ctx.V = st.ctx.V ∧ st'.ctx.h = st.ctx.h ∧
           st'.ctx.E = addDiag st.ctx.V st.ctx.E (st.ctx.g (v0, v1))
    | 2 => a ≤ b ∧ sqrt8 ≤ a ∧ a ≤ 3 ∧ st'.ctx.V = st.ctx.V ∧ st'.ctx.h = st.ctx.h ∧
           st'.ctx.E = addDiag st.ctx.V st.ctx.E (st.ctx.g (v1, v2))
    | 3 => b ≤ a ∧ sqrt8 ≤ b ∧ b ≤ 3 ∧ st'.ctx.V = st.ctx.V ∧ st'.ctx.h = st.ctx.h ∧
           st'.ctx.E = addDiag st.ctx.V st.ctx.E (st.ctx.g (v0, v1))
    | 4 => 3 ≤ a ∧ 3 ≤ b ∧ st' = st
    | _ => False
  | .pent =>
    let v0 := (n.splitFace.getD 0 0).natAbs
    let v1 := (n.splitFace.getD 1 0).natAbs
    let v2 := (n.splitFace.getD 2 0).natAbs
    let v3 := (n.splitFace.getD 3 0).natAbs
    let v4 := (n.splitFace.getD 4 0).natAbs
    let a0 := st.ctx.P (.inl (.ye (v0, v2)))
    let a1 := st.ctx.P (.inl (.ye (v1, v3)))
    let a2 := st.ctx.P (.inl (.ye (v2, v4)))
    let a3 := st.ctx.P (.inl (.ye (v3, v0)))
    let a4 := st.ctx.P (.inl (.ye (v4, v1)))
    let d0 := (v1, v2); let d1 := (v2, v3); let d2 := (v3, v4)
    let d3 := (v4, v0); let d4 := (v0, v1)
    match i with
    | 0 => sqrt8 ≤ a0 ∧ sqrt8 ≤ a1 ∧ sqrt8 ≤ a2 ∧ sqrt8 ≤ a3 ∧ sqrt8 ≤ a4 ∧ st' = st
    | 1 => a0 ≤ sqrt8 ∧ sqrt8 ≤ a2 ∧ sqrt8 ≤ a3 ∧ st'.ctx.V = st.ctx.V ∧ st'.ctx.h = st.ctx.h ∧
           st'.ctx.E = addDiag st.ctx.V st.ctx.E (st.ctx.g d0)
    | 2 => a1 ≤ sqrt8 ∧ sqrt8 ≤ a3 ∧ sqrt8 ≤ a4 ∧ st'.ctx.V = st.ctx.V ∧ st'.ctx.h = st.ctx.h ∧
           st'.ctx.E = addDiag st.ctx.V st.ctx.E (st.ctx.g d1)
    | 3 => a2 ≤ sqrt8 ∧ sqrt8 ≤ a4 ∧ sqrt8 ≤ a0 ∧ st'.ctx.V = st.ctx.V ∧ st'.ctx.h = st.ctx.h ∧
           st'.ctx.E = addDiag st.ctx.V st.ctx.E (st.ctx.g d2)
    | 4 => a3 ≤ sqrt8 ∧ sqrt8 ≤ a0 ∧ sqrt8 ≤ a1 ∧ st'.ctx.V = st.ctx.V ∧ st'.ctx.h = st.ctx.h ∧
           st'.ctx.E = addDiag st.ctx.V st.ctx.E (st.ctx.g d3)
    | 5 => a4 ≤ sqrt8 ∧ sqrt8 ≤ a1 ∧ sqrt8 ≤ a2 ∧ st'.ctx.V = st.ctx.V ∧ st'.ctx.h = st.ctx.h ∧
           st'.ctx.E = addDiag st.ctx.V st.ctx.E (st.ctx.g d4)
    | 6 => a0 ≤ sqrt8 ∧ a2 ≤ sqrt8 ∧ st'.ctx.V = st.ctx.V ∧ st'.ctx.h = st.ctx.h ∧
           st'.ctx.E = addDiag st.ctx.V (addDiag st.ctx.V st.ctx.E (st.ctx.g d0)) (st.ctx.g d2)
    | 7 => a1 ≤ sqrt8 ∧ a3 ≤ sqrt8 ∧ st'.ctx.V = st.ctx.V ∧ st'.ctx.h = st.ctx.h ∧
           st'.ctx.E = addDiag st.ctx.V (addDiag st.ctx.V st.ctx.E (st.ctx.g d1)) (st.ctx.g d3)
    | 8 => a2 ≤ sqrt8 ∧ a4 ≤ sqrt8 ∧ st'.ctx.V = st.ctx.V ∧ st'.ctx.h = st.ctx.h ∧
           st'.ctx.E = addDiag st.ctx.V (addDiag st.ctx.V st.ctx.E (st.ctx.g d2)) (st.ctx.g d4)
    | 9 => a3 ≤ sqrt8 ∧ a0 ≤ sqrt8 ∧ st'.ctx.V = st.ctx.V ∧ st'.ctx.h = st.ctx.h ∧
           st'.ctx.E = addDiag st.ctx.V (addDiag st.ctx.V st.ctx.E (st.ctx.g d3)) (st.ctx.g d0)
    | 10 => a4 ≤ sqrt8 ∧ a1 ≤ sqrt8 ∧ st'.ctx.V = st.ctx.V ∧ st'.ctx.h = st.ctx.h ∧
           st'.ctx.E = addDiag st.ctx.V (addDiag st.ctx.V st.ctx.E (st.ctx.g d4)) (st.ctx.g d1)
    | _ => False
  | _ => st' = st

/-- Helper: on a quad face `[v0, v1, v2, v3]` of `ctx.L`, `y4pFan (ctx.g (v1, v2)) = ye (v0, v2)`
and `y4pFan (ctx.g (v0, v1)) = ye (v1, v3)`! -/
theorem quad_y4p_eq_ye (ctx : LpGeoCtx) {v0 v1 v2 v3 : ℕ}
    (h12 : (v1, v2) ∈ listOfDarts ctx.L) (h01 : (v0, v1) ∈ listOfDarts ctx.L)
    (hprev12 : prevEl (findFaceDarts ctx.L (v1, v2)) (v1, v2) = (v0, v1))
    (hprev01 : prevEl (findFaceDarts ctx.L (v0, v1)) (v0, v1) = (v3, v0)) :
    y4pFan ctx.V ctx.E (ctx.g (v1, v2)) = ctx.P (.inl (.ye (v0, v2))) ∧
    y4pFan ctx.V ctx.E (ctx.g (v0, v1)) = ctx.P (.inl (.ye (v1, v3))) := by
  constructor
  · have hσ := ctx_h_w1_eq_sigma ctx h12
    rw [hprev12] at hσ
    have hy := (ys_eq_alt ctx.hfan (ctx.g_mem_dart1 h12)).2.2.2.1
    rw [hy, ← hσ]
    change dist (ctx.g (v1, v2)).2 (ctx.h v0) = dist (ctx.g (v0, v2)).1 (ctx.g (v0, v2)).2
    rw [ctx.hgdec, ctx.hgdec, dist_comm]
  · have hσ := ctx_h_w1_eq_sigma ctx h01
    rw [hprev01] at hσ
    have hy := (ys_eq_alt ctx.hfan (ctx.g_mem_dart1 h01)).2.2.2.1
    rw [hy, ← hσ]
    change dist (ctx.g (v0, v1)).2 (ctx.h v3) = dist (ctx.g (v1, v3)).1 (ctx.g (v1, v3)).2
    rw [ctx.hgdec, ctx.hgdec]

/-- Case-tree split instruction for the four specified vertices of a quadrilateral. -/
abbrev quadSplitNode (v0 v1 v2 v3 : ℕ) : LpSplitNode :=
  ⟨.quad, [(v0 : Int), (v1 : Int), (v2 : Int), (v3 : Int)]⟩

/-- Case-tree split instruction for the five specified vertices of a pentagon. -/
abbrev pentSplitNode (v0 v1 v2 v3 v4 : ℕ) : LpSplitNode :=
  ⟨.pent, [(v0 : Int), (v1 : Int), (v2 : Int), (v3 : Int), (v4 : Int)]⟩

/-- **High-level Quad Split Combinator (`TreeOKGeo.splitQuad`)**:
automatically proves the 5-way exhaustive coverage + `lpCondTrans1` + `lpTau_split4`
for ANY quad split node `⟨.quad, [v0, v1, v2, v3]⟩` (covers 815/865 M2.5 splits)! -/
theorem TreeOKGeo.splitQuad (hlpineq : LpIneqs)
    {g : GraphData} {acc : LpGeoState → Prop}
    {v0 v1 v2 v3 : ℕ} {c0 c1 c2 c3 c4 : LpCaseTree}
    (h12 : (v1, v2) ∈ listOfDarts g.faces)
    (h01 : (v0, v1) ∈ listOfDarts g.faces)
    (h4_12 : (findFaceDarts g.faces (v1, v2)).length = 4)
    (h4_01 : (findFaceDarts g.faces (v0, v1)).length = 4)
    (hprev12 : prevEl (findFaceDarts g.faces (v1, v2)) (v1, v2) = (v0, v1))
    (hprev01 : prevEl (findFaceDarts g.faces (v0, v1)) (v0, v1) = (v3, v0))
    (hedges12 : ∀ st : LpGeoState, st.ctx.gdata = g → acc st →
      y5Fan st.ctx.V st.ctx.E (st.ctx.g (v1, v2)) ≤ 2.52 ∧
      y6Fan (st.ctx.g (v1, v2)) ≤ 2.52 ∧
      y8Fan st.ctx.V st.ctx.E (st.ctx.g (v1, v2)) ≤ 2.52 ∧
      y9Fan st.ctx.V st.ctx.E (st.ctx.g (v1, v2)) ≤ 2.52)
    (hedges01 : ∀ st : LpGeoState, st.ctx.gdata = g → acc st →
      y5Fan st.ctx.V st.ctx.E (st.ctx.g (v0, v1)) ≤ 2.52 ∧
      y6Fan (st.ctx.g (v0, v1)) ≤ 2.52 ∧
      y8Fan st.ctx.V st.ctx.E (st.ctx.g (v0, v1)) ≤ 2.52 ∧
      y9Fan st.ctx.V st.ctx.E (st.ctx.g (v0, v1)) ≤ 2.52)
    (hc0 : TreeOKGeo faceSplitStep cgU2 (cgU2 (quadSplitNode v0 v1 v2 v3) 0 g)
      (fun st' => ∃ st, st.ctx.gdata = g ∧ acc st ∧ faceSplitStep (quadSplitNode v0 v1 v2 v3) 0 st
        st') c0)
    (hc1 : TreeOKGeo faceSplitStep cgU2 (cgU2 (quadSplitNode v0 v1 v2 v3) 1 g)
      (fun st' => ∃ st, st.ctx.gdata = g ∧ acc st ∧ faceSplitStep (quadSplitNode v0 v1 v2 v3) 1 st
        st') c1)
    (hc2 : TreeOKGeo faceSplitStep cgU2 (cgU2 (quadSplitNode v0 v1 v2 v3) 2 g)
      (fun st' => ∃ st, st.ctx.gdata = g ∧ acc st ∧ faceSplitStep (quadSplitNode v0 v1 v2 v3) 2 st
        st') c2)
    (hc3 : TreeOKGeo faceSplitStep cgU2 (cgU2 (quadSplitNode v0 v1 v2 v3) 3 g)
      (fun st' => ∃ st, st.ctx.gdata = g ∧ acc st ∧ faceSplitStep (quadSplitNode v0 v1 v2 v3) 3 st
        st') c3)
    (hc4 : TreeOKGeo faceSplitStep cgU2 (cgU2 (quadSplitNode v0 v1 v2 v3) 4 g)
      (fun st' => ∃ st, st.ctx.gdata = g ∧ acc st ∧ faceSplitStep (quadSplitNode v0 v1 v2 v3) 4 st
        st') c4) :
    TreeOKGeo faceSplitStep cgU2 g acc (.split (quadSplitNode v0 v1 v2 v3) [c0, c1, c2, c3, c4]) :=
      by
  refine TreeOKGeo.split ?_ ?_
  · intro st hgd hA
    have hL_eq : st.ctx.L = g.faces := congrArg GraphData.faces hgd
    have h12' : (v1, v2) ∈ listOfDarts st.ctx.L := hL_eq ▸ h12
    have h01' : (v0, v1) ∈ listOfDarts st.ctx.L := hL_eq ▸ h01
    have h4_12' : (findFaceDarts st.ctx.L (v1, v2)).length = 4 := hL_eq ▸ h4_12
    have h4_01' : (findFaceDarts st.ctx.L (v0, v1)).length = 4 := hL_eq ▸ h4_01
    have hprev12' : prevEl (findFaceDarts st.ctx.L (v1, v2)) (v1, v2) = (v0, v1) :=
      hL_eq ▸ hprev12
    have hprev01' : prevEl (findFaceDarts st.ctx.L (v0, v1)) (v0, v1) = (v3, v0) :=
      hL_eq ▸ hprev01
    obtain ⟨hy4_12, hy4_01⟩ := quad_y4p_eq_ye st.ctx h12' h01' hprev12' hprev01'
    obtain ⟨e12_5, e12_6, e12_8, e12_9⟩ := hedges12 st hgd hA
    obtain ⟨e01_5, e01_6, e01_8, e01_9⟩ := hedges01 st hgd hA
    have hs8_le_3 : sqrt8 ≤ (3 : ℝ) := by
      unfold sqrt8; rw [Real.sqrt_le_left (by norm_num)]; norm_num
    set a := st.ctx.P (.inl (.ye (v0, v2)))
    set b := st.ctx.P (.inl (.ye (v1, v3)))
    rcases split4_cases a b with ⟨hab, ha8⟩ | ⟨hba, hb8⟩ | ⟨hab, h8a, ha3⟩ | ⟨hba, h8b, hb3⟩ | ⟨h3a,
      h3b⟩
    · -- Kid 0: `a ≤ b ∧ a ≤ √8` → split at `(v1, v2)`
      let st' := st.stepQuad hlpineq h12' h4_12' e12_5 e12_6 e12_8 e12_9
        (by rw [hy4_12]; exact le_trans ha8 hs8_le_3)
      refine ⟨0, by simp, st', ?_, ?_⟩
      · change u2splitAt st.ctx.gdata (v1, v2) = cgU2 (quadSplitNode v0 v1 v2 v3) 0 g
        rw [hgd]; rfl
      · exact ⟨hab, ha8, rfl, rfl, rfl⟩
    · -- Kid 1: `b ≤ a ∧ b ≤ √8` → split at `(v0, v1)`
      let st' := st.stepQuad hlpineq h01' h4_01' e01_5 e01_6 e01_8 e01_9
        (by rw [hy4_01]; exact le_trans hb8 hs8_le_3)
      refine ⟨1, by simp, st', ?_, ?_⟩
      · change u2splitAt st.ctx.gdata (v0, v1) = cgU2 (quadSplitNode v0 v1 v2 v3) 1 g
        rw [hgd]; rfl
      · exact ⟨hba, hb8, rfl, rfl, rfl⟩
    · -- Kid 2: `a ≤ b ∧ √8 ≤ a ∧ a ≤ 3` → split at `(v1, v2)`
      let st' := st.stepQuad hlpineq h12' h4_12' e12_5 e12_6 e12_8 e12_9
        (by rw [hy4_12]; exact ha3)
      refine ⟨2, by simp, st', ?_, ?_⟩
      · change u2splitAt st.ctx.gdata (v1, v2) = cgU2 (quadSplitNode v0 v1 v2 v3) 2 g
        rw [hgd]; rfl
      · exact ⟨hab, h8a, ha3, rfl, rfl, rfl⟩
    · -- Kid 3: `b ≤ a ∧ √8 ≤ b ∧ b ≤ 3` → split at `(v0, v1)`
      let st' := st.stepQuad hlpineq h01' h4_01' e01_5 e01_6 e01_8 e01_9
        (by rw [hy4_01]; exact hb3)
      refine ⟨3, by simp, st', ?_, ?_⟩
      · change u2splitAt st.ctx.gdata (v0, v1) = cgU2 (quadSplitNode v0 v1 v2 v3) 3 g
        rw [hgd]; rfl
      · exact ⟨hba, h8b, hb3, rfl, rfl, rfl⟩
    · -- Kid 4: `3 ≤ a ∧ 3 ≤ b` → identity (unsplit!)
      refine ⟨4, by simp, st, ?_, ?_⟩
      · show st.ctx.gdata = cgU2 (quadSplitNode v0 v1 v2 v3) 4 g
        rw [hgd]; rfl
      · exact ⟨h3a, h3b, rfl⟩
  · intro i hi
    match i with
    | 0 => exact hc0
    | 1 => exact hc1
    | 2 => exact hc2
    | 3 => exact hc3
    | 4 => exact hc4
    | i + 5 => simp at hi

/-- **High-level Pent Split Combinator (`TreeOKGeo.splitPent`)**:
automatically proves the 11-way exhaustive coverage + `lpCondTrans1` / `lpCondTrans2`
for ANY pent split node `⟨.pent, [v0, v1, v2, v3, v4]⟩` (covers 50/865 M2.5 splits)! -/
theorem TreeOKGeo.splitPent
    {g : GraphData} {acc : LpGeoState → Prop}
    {v0 v1 v2 v3 v4 : ℕ} {cs : List LpCaseTree} (hlen : cs.length = 11)
    (hd0 : (v1, v2) ∈ listOfDarts g.faces) (h3_0 : 3 < (findFaceDarts g.faces (v1, v2)).length)
    (hd1 : (v2, v3) ∈ listOfDarts g.faces) (h3_1 : 3 < (findFaceDarts g.faces (v2, v3)).length)
    (hd2 : (v3, v4) ∈ listOfDarts g.faces) (h3_2 : 3 < (findFaceDarts g.faces (v3, v4)).length)
    (hd3 : (v4, v0) ∈ listOfDarts g.faces) (h3_3 : 3 < (findFaceDarts g.faces (v4, v0)).length)
    (hd4 : (v0, v1) ∈ listOfDarts g.faces) (h3_4 : 3 < (findFaceDarts g.faces (v0, v1)).length)
    (hd02 : (v3, v4) ∈ listOfDarts (u2splitFacesAt g.faces (v1, v2)))
    (h3_02 : 3 < (findFaceDarts (u2splitFacesAt g.faces (v1, v2)) (v3, v4)).length)
    (hd13 : (v4, v0) ∈ listOfDarts (u2splitFacesAt g.faces (v2, v3)))
    (h3_13 : 3 < (findFaceDarts (u2splitFacesAt g.faces (v2, v3)) (v4, v0)).length)
    (hd24 : (v0, v1) ∈ listOfDarts (u2splitFacesAt g.faces (v3, v4)))
    (h3_24 : 3 < (findFaceDarts (u2splitFacesAt g.faces (v3, v4)) (v0, v1)).length)
    (hd30 : (v1, v2) ∈ listOfDarts (u2splitFacesAt g.faces (v4, v0)))
    (h3_30 : 3 < (findFaceDarts (u2splitFacesAt g.faces (v4, v0)) (v1, v2)).length)
    (hd41 : (v2, v3) ∈ listOfDarts (u2splitFacesAt g.faces (v0, v1)))
    (h3_41 : 3 < (findFaceDarts (u2splitFacesAt g.faces (v0, v1)) (v2, v3)).length)
    (htau1 : ∀ (st : LpGeoState) (hgd : st.ctx.gdata = g), acc st →
      (let hL : st.ctx.L = g.faces := congrArg GraphData.faces hgd
       (st.ctx.P (.inl (.ye (v0, v2))) ≤ sqrt8 →
        sqrt8 ≤ st.ctx.P (.inl (.ye (v2, v4))) → sqrt8 ≤ st.ctx.P (.inl (.ye (v3, v0))) →
        LpTau _ _ (lpCondTrans1 st.ctx (hL ▸ hd0) (hL ▸ h3_0)).hfan) ∧
       (st.ctx.P (.inl (.ye (v1, v3))) ≤ sqrt8 →
        sqrt8 ≤ st.ctx.P (.inl (.ye (v3, v0))) → sqrt8 ≤ st.ctx.P (.inl (.ye (v4, v1))) →
        LpTau _ _ (lpCondTrans1 st.ctx (hL ▸ hd1) (hL ▸ h3_1)).hfan) ∧
       (st.ctx.P (.inl (.ye (v2, v4))) ≤ sqrt8 →
        sqrt8 ≤ st.ctx.P (.inl (.ye (v4, v1))) → sqrt8 ≤ st.ctx.P (.inl (.ye (v0, v2))) →
        LpTau _ _ (lpCondTrans1 st.ctx (hL ▸ hd2) (hL ▸ h3_2)).hfan) ∧
       (st.ctx.P (.inl (.ye (v3, v0))) ≤ sqrt8 →
        sqrt8 ≤ st.ctx.P (.inl (.ye (v0, v2))) → sqrt8 ≤ st.ctx.P (.inl (.ye (v1, v3))) →
        LpTau _ _ (lpCondTrans1 st.ctx (hL ▸ hd3) (hL ▸ h3_3)).hfan) ∧
       (st.ctx.P (.inl (.ye (v4, v1))) ≤ sqrt8 →
        sqrt8 ≤ st.ctx.P (.inl (.ye (v1, v3))) → sqrt8 ≤ st.ctx.P (.inl (.ye (v2, v4))) →
        LpTau _ _ (lpCondTrans1 st.ctx (hL ▸ hd4) (hL ▸ h3_4)).hfan)))
    (htau2 : ∀ (st : LpGeoState) (hgd : st.ctx.gdata = g), acc st →
      (let hL : st.ctx.L = g.faces := congrArg GraphData.faces hgd
       (st.ctx.P (.inl (.ye (v0, v2))) ≤ sqrt8 → st.ctx.P (.inl (.ye (v2, v4))) ≤ sqrt8 →
        LpTau _ _ (lpCondTrans2 st.ctx (hL ▸ hd0) (hL ▸ h3_0) (hL ▸ hd02) (hL ▸ h3_02)).hfan) ∧
       (st.ctx.P (.inl (.ye (v1, v3))) ≤ sqrt8 → st.ctx.P (.inl (.ye (v3, v0))) ≤ sqrt8 →
        LpTau _ _ (lpCondTrans2 st.ctx (hL ▸ hd1) (hL ▸ h3_1) (hL ▸ hd13) (hL ▸ h3_13)).hfan) ∧
       (st.ctx.P (.inl (.ye (v2, v4))) ≤ sqrt8 → st.ctx.P (.inl (.ye (v4, v1))) ≤ sqrt8 →
        LpTau _ _ (lpCondTrans2 st.ctx (hL ▸ hd2) (hL ▸ h3_2) (hL ▸ hd24) (hL ▸ h3_24)).hfan) ∧
       (st.ctx.P (.inl (.ye (v3, v0))) ≤ sqrt8 → st.ctx.P (.inl (.ye (v0, v2))) ≤ sqrt8 →
        LpTau _ _ (lpCondTrans2 st.ctx (hL ▸ hd3) (hL ▸ h3_3) (hL ▸ hd30) (hL ▸ h3_30)).hfan) ∧
       (st.ctx.P (.inl (.ye (v4, v1))) ≤ sqrt8 → st.ctx.P (.inl (.ye (v1, v3))) ≤ sqrt8 →
        LpTau _ _ (lpCondTrans2 st.ctx (hL ▸ hd4) (hL ▸ h3_4) (hL ▸ hd41) (hL ▸ h3_41)).hfan)))
    (hkids : ∀ (i : Nat) (h : i < cs.length),
      TreeOKGeo faceSplitStep cgU2 (cgU2 (pentSplitNode v0 v1 v2 v3 v4) i g)
        (fun st' => ∃ st, st.ctx.gdata = g ∧ acc st ∧ faceSplitStep (pentSplitNode v0 v1 v2 v3 v4) i
          st st')
        (cs.get ⟨i, h⟩)) :
    TreeOKGeo faceSplitStep cgU2 g acc (.split (pentSplitNode v0 v1 v2 v3 v4) cs) := by
  refine TreeOKGeo.split ?_ hkids
  intro st hgd hA
  have hL : st.ctx.L = g.faces := congrArg GraphData.faces hgd
  obtain ⟨t10, t11, t12, t13, t14⟩ := htau1 st hgd hA
  obtain ⟨t20, t21, t22, t23, t24⟩ := htau2 st hgd hA
  set a0 := st.ctx.P (.inl (.ye (v0, v2)))
  set a1 := st.ctx.P (.inl (.ye (v1, v3)))
  set a2 := st.ctx.P (.inl (.ye (v2, v4)))
  set a3 := st.ctx.P (.inl (.ye (v3, v0)))
  set a4 := st.ctx.P (.inl (.ye (v4, v1)))
  -- Helper for building double-step `LpGeoState`
  let mk2 := fun {da db : ℕ × ℕ} (hda : da ∈ listOfDarts st.ctx.L)
      (h3a : 3 < (findFaceDarts st.ctx.L da).length)
      (hdb : db ∈ listOfDarts (u2splitFacesAt st.ctx.L da))
      (h3b : 3 < (findFaceDarts (u2splitFacesAt st.ctx.L da) db).length)
      (ht : LpTau _ _ (lpCondTrans2 st.ctx hda h3a hdb h3b).hfan) =>
    ({ ctx := lpCondTrans2 st.ctx hda h3a hdb h3b
       std := false
       hlptau := ht
       hE_std := fun h => absurd h (by decide)
       hE_sub := lpCondTrans1_estd_sub _ hdb h3b (lpCondTrans1_estd_sub st.ctx hda h3a st.hE_sub)
       hc := st.hc
       hmain_sat := lpCondTrans2_mainSatX st.ctx hda h3a hdb h3b st.hmain_sat } : LpGeoState)
  rcases split5_cases a0 a1 a2 a3 a4 with
    ⟨h0, h1, h2, h3, h4⟩ |
    ⟨h0, h2, h3⟩ | ⟨h1, h3, h4⟩ | ⟨h2, h4, h0⟩ | ⟨h3, h0, h1⟩ | ⟨h4, h1, h2⟩ |
    ⟨h0, h2⟩ | ⟨h1, h3⟩ | ⟨h2, h4⟩ | ⟨h3, h0⟩ | ⟨h4, h1⟩
  · exact ⟨0, by omega, st, by rw [hgd]; rfl, ⟨h0, h1, h2, h3, h4, rfl⟩⟩
  · exact ⟨1, by omega, st.stepSplit (hL ▸ hd0) (hL ▸ h3_0) (t10 h0 h2 h3),
      by
        change u2splitAt st.ctx.gdata (v1, v2) = cgU2 (pentSplitNode v0 v1 v2 v3 v4) 1 g
        rw [hgd]
        rfl,
      ⟨h0, h2, h3, rfl, rfl, rfl⟩⟩
  · exact ⟨2, by omega, st.stepSplit (hL ▸ hd1) (hL ▸ h3_1) (t11 h1 h3 h4),
      by
        change u2splitAt st.ctx.gdata (v2, v3) = cgU2 (pentSplitNode v0 v1 v2 v3 v4) 2 g
        rw [hgd]
        rfl,
      ⟨h1, h3, h4, rfl, rfl, rfl⟩⟩
  · exact ⟨3, by omega, st.stepSplit (hL ▸ hd2) (hL ▸ h3_2) (t12 h2 h4 h0),
      by
        change u2splitAt st.ctx.gdata (v3, v4) = cgU2 (pentSplitNode v0 v1 v2 v3 v4) 3 g
        rw [hgd]
        rfl,
      ⟨h2, h4, h0, rfl, rfl, rfl⟩⟩
  · exact ⟨4, by omega, st.stepSplit (hL ▸ hd3) (hL ▸ h3_3) (t13 h3 h0 h1),
      by
        change u2splitAt st.ctx.gdata (v4, v0) = cgU2 (pentSplitNode v0 v1 v2 v3 v4) 4 g
        rw [hgd]
        rfl,
      ⟨h3, h0, h1, rfl, rfl, rfl⟩⟩
  · exact ⟨5, by omega, st.stepSplit (hL ▸ hd4) (hL ▸ h3_4) (t14 h4 h1 h2),
      by
        change u2splitAt st.ctx.gdata (v0, v1) = cgU2 (pentSplitNode v0 v1 v2 v3 v4) 5 g
        rw [hgd]
        rfl,
      ⟨h4, h1, h2, rfl, rfl, rfl⟩⟩
  · exact ⟨6, by omega, mk2 (hL ▸ hd0) (hL ▸ h3_0) (hL ▸ hd02) (hL ▸ h3_02) (t20 h0 h2),
      by change u2splitAt (u2splitAt st.ctx.gdata (v1, v2)) (v3, v4) = cgU2 (pentSplitNode v0 v1 v2
        v3 v4) 6 g; rw [hgd]; rfl,
      ⟨h0, h2, rfl, rfl, rfl⟩⟩
  · exact ⟨7, by omega, mk2 (hL ▸ hd1) (hL ▸ h3_1) (hL ▸ hd13) (hL ▸ h3_13) (t21 h1 h3),
      by change u2splitAt (u2splitAt st.ctx.gdata (v2, v3)) (v4, v0) = cgU2 (pentSplitNode v0 v1 v2
        v3 v4) 7 g; rw [hgd]; rfl,
      ⟨h1, h3, rfl, rfl, rfl⟩⟩
  · exact ⟨8, by omega, mk2 (hL ▸ hd2) (hL ▸ h3_2) (hL ▸ hd24) (hL ▸ h3_24) (t22 h2 h4),
      by change u2splitAt (u2splitAt st.ctx.gdata (v3, v4)) (v0, v1) = cgU2 (pentSplitNode v0 v1 v2
        v3 v4) 8 g; rw [hgd]; rfl,
      ⟨h2, h4, rfl, rfl, rfl⟩⟩
  · exact ⟨9, by omega, mk2 (hL ▸ hd3) (hL ▸ h3_3) (hL ▸ hd30) (hL ▸ h3_30) (t23 h3 h0),
      by change u2splitAt (u2splitAt st.ctx.gdata (v4, v0)) (v1, v2) = cgU2 (pentSplitNode v0 v1 v2
        v3 v4) 9 g; rw [hgd]; rfl,
      ⟨h3, h0, rfl, rfl, rfl⟩⟩
  · exact ⟨10, by omega, mk2 (hL ▸ hd4) (hL ▸ h3_4) (hL ▸ hd41) (hL ▸ h3_41) (t24 h4 h1),
      by change u2splitAt (u2splitAt st.ctx.gdata (v0, v1)) (v2, v3) = cgU2 (pentSplitNode v0 v1 v2
        v3 v4) 10 g; rw [hgd]; rfl,
      ⟨h4, h1, rfl, rfl, rfl⟩⟩

/-! ## §5 Global M4 Archive Bridge (ZERO DEF-FIX to `Kepler.Assembly.lpArchiveCertificatesDebt`!) -/

/-- **Unified Archive Certificate Predicate (`LpArchiveCertifiedGeo`)**:
every tame archive graph `L ∈ tameArchiveLists` has a `TreeOKGeo` refutation tree
starting from the root (`std = true`) state.  Subsumes M3 (single-terminal `TreeOKR2`),
M2.5 (462 face-only `quad`/`pent` split trees), and mixed-16 trees uniformly! -/
def LpArchiveCertifiedGeo (_hlpineq : LpIneqs) (_hmain : lp_main_estimate) : Prop :=
  ∀ L ∈ Kepler.Assembly.tameArchiveLists,
    ∃ (t : LpCaseTree)
      (step : LpSplitNode → Nat → LpGeoState → LpGeoState → Prop)
      (cg : LpSplitNode → Nat → GraphData → GraphData),
      TreeOKGeo step cg ⟨L⟩ (fun st => st.std = true) t

/-- **Per-graph refutation from `TreeOKGeo`**: proves `¬Contravening V` for a
single `GoodList` graph `L` with `GoodListNodesTl L hL'` directly from its `TreeOKGeo` tree! -/
theorem not_contravening_of_treeOKGeo (hmain : lp_main_estimate)
    {L : fgraph ℕ} (hL' : Kepler.Assembly.GoodList L) (hnodes : GoodListNodesTl L hL')
    {step cg t} (htree : TreeOKGeo step cg ⟨L⟩ (fun st => st.std = true) t) :
    ∀ (V : Set V3) (hfan : FAN 0 V (ESTD V)),
      Kepler.Assembly.FanHypermapIsoList V hfan L → ¬Kepler.Assembly.Contravening V := by
  intro V hfan hiso hc
  obtain ⟨st, hgd, hstd⟩ := LpGeoState.exists_of_root hmain hL' hnodes hiso hc
  exact treeWalkGeo step cg htree st hgd hstd

/-- **Unified M4 Global Cover Bridge (`lpCoverBridgeGeo`)**:
closes the EXACT frozen `Kepler.Assembly.lpArchiveCertificatesDebt` statement
byte-for-byte with ZERO DEF-FIX, consuming `LpArchiveCertifiedGeo` + `hnodesAll`! -/
theorem lpCoverBridgeGeo
    (hnodesAll : ∀ L ∈ Kepler.Assembly.tameArchiveLists,
      ∃ hL : Kepler.Assembly.GoodList L, GoodListNodesTl L hL)
    (hcert : ∀ (hlpineq : LpIneqs) (hmain : lp_main_estimate),
      LpArchiveCertifiedGeo hlpineq hmain)
    (hlpineq : LpIneqs) (hmain : lp_main_estimate) :
    ∀ (V : Set V3) (hfan : FAN 0 V (ESTD V)) (L : fgraph ℕ),
      L ∈ Kepler.Assembly.tameArchiveLists →
      Kepler.Assembly.FanHypermapIsoList V hfan L →
      ¬Kepler.Assembly.Contravening V := by
  intro V hfan L hL hiso hc
  obtain ⟨hL', hnodes⟩ := hnodesAll L hL
  obtain ⟨t, step, cg, htree⟩ := hcert hlpineq hmain L hL
  exact not_contravening_of_treeOKGeo hmain hL' hnodes htree V hfan hiso hc

/-- Direct 1-line M4 wiring alias matching `lpArchiveCertificates_of_coverR2G`. -/
theorem lpArchiveCertificates_of_coverGeo
    (hnodesAll : ∀ L ∈ Kepler.Assembly.tameArchiveLists,
      ∃ hL : Kepler.Assembly.GoodList L, GoodListNodesTl L hL)
    (hcert : ∀ (hlpineq : LpIneqs) (hmain : lp_main_estimate),
      LpArchiveCertifiedGeo hlpineq hmain)
    (hlpineq : LpIneqs) (hmain : lp_main_estimate) :
    ∀ (V : Set V3) (hfan : FAN 0 V (ESTD V)) (L : fgraph ℕ),
      L ∈ Kepler.Assembly.tameArchiveLists →
      Kepler.Assembly.FanHypermapIsoList V hfan L →
      ¬Kepler.Assembly.Contravening V :=
  lpCoverBridgeGeo hnodesAll hcert hlpineq hmain

/-- Upward compatibility: any M3 `LpArchiveCertifiedR2` feeds `LpArchiveCertifiedGeo`! -/
theorem lpArchiveCertifiedGeo_of_R2 (h : LpArchiveCertifiedR2)
    (hlpineq : LpIneqs) (hmain : lp_main_estimate) :
    LpArchiveCertifiedGeo hlpineq hmain := by
  intro L hL
  obtain ⟨t, bc, cgR2, htree⟩ := h L hL
  exact ⟨.terminal ⟨.p4, false, [], [], []⟩, faceSplitStep, cgU2,
    TreeOKGeo.ofTreeOKR2 hlpineq hmain htree faceSplitStep cgU2⟩

/-- Upward compatibility: any `LpArchiveCertifiedR2G` feeds `LpArchiveCertifiedGeo`! -/
theorem lpArchiveCertifiedGeo_of_R2G {hlpineq : LpIneqs} {hmain : lp_main_estimate}
    (h : LpArchiveCertifiedR2G hlpineq hmain) :
    LpArchiveCertifiedGeo hlpineq hmain :=
  lpArchiveCertifiedGeo_of_R2 h.toR2 hlpineq hmain


end Kepler.Text.LP.GeoCore.TreeOKR2F
