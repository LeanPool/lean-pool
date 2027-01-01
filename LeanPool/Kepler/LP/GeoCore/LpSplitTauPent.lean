/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
module

public import LeanPool.Kepler.LP.GeoCore.LpTreeOKR2F
public import LeanPool.Kepler.Text.Local.FullySurroundedSlice

/-!
# Lp Split Tau Pent

Kepler.Text.LP.GeoCore.LpSplitTauPent — General-`E` `JEJTVGB` face-tau wrappers
  (`ineq_tau4_pro_tauVEF_gen`, `ineq_tau4_diag3_tauVEF_gen`, `ineq_tau5_diags_tauVEF_gen`)
  + 100% unconditional pentagon `LpTau` transport
  (`lpTau_split5_one_diag_ctx`, `lpTau_split5_two_diags_ctx`, `TreeOKGeo.splitPentUncond`)
  + unconditional Pilot 3 (`pilot211486284142_treeOKGeo_uncond`),
  lane `hlp-h2b-m25-close-w1`, 2026-12-10 (PURE ADDITION).

  Closes the 50/50 pentagon splits across all 462 M2.5 face-only graphs so ALL
  865/865 split nodes (815 quad + 50 pent = 100.0%) are discharged unconditionally.

  Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/

@[expose] public section

namespace Kepler.Text.LP.GeoCore.SplitTauPent

open Kepler.Geom Kepler.Text Kepler.Text.Fan Kepler.Text.TameLp
open Kepler.Assembly (LpIneqs listOfDarts findFaceDarts prevEl fList)
open Kepler.Graphs (fgraph)
open Kepler.Text.LP Kepler.Text.LP.G5
open Kepler.Text.LP.GeoCore.Point
open Kepler.Text.LP.GeoCore.Bridge
open Kepler.Text.LP.GeoCore.Quad
open Kepler.Text.LP.GeoCore.SplitFan
open Kepler.Text.LP.GeoCore.SplitListComb
open Kepler.Text.LP.GeoCore.SplitTransport
open Kepler.Text.LP.GeoCore.SplitTau
open Kepler.Text.LP.GeoCore.TreeOKR2F

/-! ## §1 General-`E` local-fan `vPrime` / `ePrime` / `tauFun` bridges -/

/-- For any fan `(V, E)` and any dart `d ∈ dart1OfFan V E`,
`vPrime_p2 V (face d) = Prod.fst '' (face d)`. -/
theorem vPrime_eq_fst_image {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN 0 V E) {d : V3 × V3} (hd : d ∈ dart1OfFan V E) :
    vPrimeP2 V ((hypermapOfFanTl V E hfan).face d) =
      Prod.fst '' ((hypermapOfFanTl V E hfan).face d) := by
  ext v
  simp only [vPrimeP2, Set.mem_ofPred_eq, Set.mem_image]
  constructor
  · rintro ⟨_, w, hvw⟩
    exact ⟨(v, w), hvw, rfl⟩
  · rintro ⟨⟨a, b⟩, hab, rfl⟩
    have habD : (a, b) ∈ ((hypermapOfFanTl V E hfan).darts : Set (V3 × V3)) :=
      (hypermapOfFanTl V E hfan).face_subset_darts (mem_dartsTl hd) hab
    have hab1 : (a, b) ∈ dart1OfFan V E := by rwa [dartsTl_coe] at habD
    exact ⟨(FAN_in_setOfEdge 0 V E a b hfan hab1).1, b, hab⟩

/-- `Prod.fst` is injective on any face of a fully-surrounded fan (via `SRPRNPL` `Simple`). -/
theorem fst_injOn_face_gen {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN 0 V E) (hfs : FullySurrounded V E) {d : V3 × V3} (hd : d ∈ dart1OfFan V E) :
    Set.InjOn Prod.fst ((hypermapOfFanTl V E hfan).face d) := by
  have hconf : conformingFan 0 V E hfan := p6g_fullySurrounded_conforming V E hfan hfs
  have hsimp : @Hypermap.Simple (V3 × V3) (fun a b => instDecidableEqProd a b)
      (hypermapOfFan 0 V E hfan) := SRPRNPL hfan hconf
  have hsimpTl : (hypermapOfFanTl V E hfan).Simple :=
    (Simple_congr_inst (A := hypermapOfFan 0 V E hfan) (B := hypermapOfFanTl V E hfan)
      dartsTl_eq.symm edgeMapTl_eq.symm nodeMapTl_eq.symm faceMapTl_eq.symm).mp hsimp
  intro x hx y hy hxy
  have hxD : x ∈ (hypermapOfFanTl V E hfan).darts :=
    Finset.mem_coe.mp ((hypermapOfFanTl V E hfan).face_subset_darts (mem_dartsTl hd) hx)
  have hyD : y ∈ (hypermapOfFanTl V E hfan).darts :=
    Finset.mem_coe.mp ((hypermapOfFanTl V E hfan).face_subset_darts (mem_dartsTl hd) hy)
  have hx1 : x ∈ dart1OfFan V E := dartsTl_mem hxD
  have hy1 : y ∈ dart1OfFan V E := dartsTl_mem hyD
  have hfx : (hypermapOfFanTl V E hfan).face x = (hypermapOfFanTl V E hfan).face d :=
    (Hypermap.face_eq_of_mem _ hx).symm
  have hy_in_fx : y ∈ (hypermapOfFanTl V E hfan).face x := by rw [hfx]; exact hy
  have hy_in_nx : y ∈ (hypermapOfFanTl V E hfan).node x := by
    rw [nodeTl_eq_image hfan hx1]
    refine ⟨y.2, ?_, Prod.ext hxy rfl⟩
    have hy1' : (x.1, y.2) ∈ dart1OfFan V E := by rw [hxy]; exact hy1
    exact (properties_of_setOfEdge_fan 0 V E x.1 y.2 hfan).mp hy1'
  have hmem : y ∈ ({x} : Set (V3 × V3)) := hsimpTl x hxD ▸ ⟨hy_in_nx, hy_in_fx⟩
  exact (Set.mem_singleton_iff.mp hmem).symm

/-- General-`E` face vertex cardinality: `(vPrime_p2 V (face d)).ncard = (face d).ncard`. -/
theorem ncard_vPrime_eq_face_gen {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN 0 V E) (hfs : FullySurrounded V E) {d : V3 × V3} (hd : d ∈ dart1OfFan V E) :
    (vPrimeP2 V ((hypermapOfFanTl V E hfan).face d)).ncard =
      ((hypermapOfFanTl V E hfan).face d).ncard := by
  rw [vPrime_eq_fst_image hfan hd]
  exact Set.InjOn.ncard_image (fst_injOn_face_gen hfan hfs hd)

/-- General-`E` `tauFun` = `tauVEF_p2` on the localized slice `(vPrime_p2 V f, ePrime_p2 E f, f)`.
-/
theorem tauFun_ePrime_eq_tauVEF_gen {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN 0 V E) (hfs : FullySurrounded V E) (hsub : V ⊆ ballAnnulus)
    {d : V3 × V3} (hd : d ∈ dart1OfFan V E) :
    let f := (hypermapOfFanTl V E hfan).face d
    tauFun (vPrimeP2 V f) (ePrimeP2 E f) f = tauVEFP2 V E f := by
  intro f
  let H1 := hypermapToDart (hypermapOfFan 0 V E hfan)
  have hno0 : dartsOfHypP3 E V = dart1OfFan V E :=
    hno_of_no_isolated (fun v hv => p22a_fs_has_edge hfs v hv)
  have h1 : IsHypOnP10 0 V E H1 := p22dK_isHypOn_dart hfan hno0
  have hx : d ∈ dartsOfHypP3 E V := by rw [hno0]; exact hd
  have hFF : f = H1.face d := by
    change @Hypermap.face (V3 × V3) dartDecEq2 (hypermapOfFanTl V E hfan) d =
      @Hypermap.face (V3 × V3) dartDecEq3 H1 d
    rfl
  have hxH1 : d ∈ (↑H1.darts : Set (V3 × V3)) := h1.1.symm ▸ hx
  have hfan' : FAN 0 (vPrimeP3 V f) (ePrimeP3 E f) :=
    IMP_FAN_V_PRIME_E_PRIME hfan
      ⟨H1, h1.1, h1.2.1, h1.2.2.1, h1.2.2.2, d, hxH1, hFF⟩
  have hno2 : dartsOfHypP3 (ePrimeP3 E f) (vPrimeP3 V f)
      = dart1OfFan (vPrimeP3 V f) (ePrimeP3 E f) :=
    p22c2_noSlot_slice hfan h1 hx hFF hfs
  have h2 : IsHypOnP10 0 (vPrimeP3 V f) (ePrimeP3 E f)
      (hypermapToDart (hypermapOfFan 0 (vPrimeP3 V f) (ePrimeP3 E f) hfan')) :=
    p22dK_isHypOn_dart hfan' hno2
  obtain ⟨-, -, hazimEq, -, -⟩ :=
    p22c2_f_surr_localization_cond_full hfan h1 hx hFF h2 hfs
  have htauEq : tauFun (vPrimeP2 V f) (ePrimeP2 E f) f = tauFun V E f := by
    unfold tauFun
    congr 1
    refine wk_setSum_congr (fun y hy => ?_)
    have hyD : y ∈ ((hypermapOfFanTl V E hfan).darts : Set (V3 × V3)) :=
      (hypermapOfFanTl V E hfan).face_subset_darts (mem_dartsTl hd) hy
    have hy1 : y ∈ dart1OfFan V E := by rwa [dartsTl_coe] at hyD
    have hyE2 : ({y.1, y.2} : Set V3) ∈ ePrimeP3 E f := ⟨y.1, y.2, rfl, hy1, hy⟩
    have haz : azimInFan y (ePrimeP2 E f) = azimInFan y E := by
      calc azimInFan y (ePrimeP2 E f)
          = azimInFanP3 y (ePrimeP3 E f) := azimInFan_eq_azimInFan_p3 hfan' hyE2
        _ = azimDart (vPrimeP3 V f) (ePrimeP3 E f) y :=
            (p22c_azimDart_eq_azimInFan hfan' hyE2).symm
        _ = azimDart V E y := (hazimEq y hy).symm
        _ = azimInFan y E := (wk_azimInFan_eq_azimDart hfan hy1).symm
    rw [haz]
  rw [htauEq]
  exact wk_f_surr_tauFun_eq_tauVEF hfan hfs hsub (wk_face_mem_faceSet (mem_dartsTl hd))

/-! ## §2 General-`E` `JEJTVGB` face-tau wrappers (`quad_pro`, `quad_diag3`, `pent_diag`) -/

/-- **General-`E` `ineq_tau4_pro_tauVEF`** (HOL `ineq_tau4_pro_tauVEF_aux` at arbitrary `E`!):
A 4-face of ANY `LpFan V E` with one exceptional edge `{d.1, d.2} ∈ [2h0, √8]`,
all other edges of `ePrime_p2 E f` in `[2, 2h0]`, and all non-edges `≥ √8`,
satisfies `0.477 ≤ tauVEF_p2 V E f`! -/
theorem ineq_tau4_pro_tauVEF_gen {V : Set V3} {E : Set (Set V3)} (hlpfan : LpFan V E)
    (hineq : JEJTVGBQuadProConcl) {d : V3 × V3}
    (hd : d ∈ dartsK 4 (hypermapOfFanTl V E hlpfan.1))
    (hex : 2 * h0 ≤ y6Fan d ∧ y6Fan d ≤ Real.sqrt 8)
    (hstd : ∀ v w : V3,
      ({v, w} : Set V3) ∈ ePrimeP2 E ((hypermapOfFanTl V E hlpfan.1).face d) →
      ({v, w} : Set V3) ≠ ({d.1, d.2} : Set V3) →
      2 ≤ dist v w ∧ dist v w ≤ 2 * h0)
    (hnonedge : ∀ v w : V3, v ≠ w →
      v ∈ vPrimeP2 V ((hypermapOfFanTl V E hlpfan.1).face d) →
      w ∈ vPrimeP2 V ((hypermapOfFanTl V E hlpfan.1).face d) →
      {v, w} ∉ ePrimeP2 E ((hypermapOfFanTl V E hlpfan.1).face d) →
      Real.sqrt 8 ≤ dist v w) :
    (0.477 : ℝ) ≤ tauVEFP2 V E ((hypermapOfFanTl V E hlpfan.1).face d) := by
  have hfan := hlpfan.1
  have hfs := hlpfan.2.1
  have hsub := hlpfan.2.2.2.1
  have hpack := hlpfan.2.2.2.2
  have hd1 : d ∈ dart1OfFan V E := dartsTl_mem hd.1
  set f := (hypermapOfFanTl V E hfan).face d
  have hcl : ConvexLocalFan (vPrimeP2 V f) (ePrimeP2 E f) f :=
    p21_hL_of_fullySurrounded hfan hfs d hd.1
  have hsubV : vPrimeP2 V f ⊆ V := V_PRIME_SUBSET_V V f
  have hpack' : Packing (vPrimeP2 V f) :=
    fun u hu v hv hne => hpack u (hsubV hu) v (hsubV hv) hne
  have hsub' : vPrimeP2 V f ⊆ ballAnnulus := hsubV.trans hsub
  have hcard4 : (vPrimeP2 V f).ncard = 4 :=
    (ncard_vPrime_eq_face_gen hfan hfs hd1).trans hd.2
  have hmemE : ({d.1, d.2} : Set V3) ∈ ePrimeP2 E f :=
    ⟨d.1, d.2, rfl, hd1, Hypermap.mem_face_self _ _⟩
  have hexw : ∃ v0 w0 : V3,
      (∀ v w : V3, ({v, w} : Set V3) ∈ ePrimeP2 E f →
        ({v, w} : Set V3) ≠ ({v0, w0} : Set V3) →
        2 ≤ dist v w ∧ dist v w ≤ 2 * h0) ∧
      ({v0, w0} : Set V3) ∈ ePrimeP2 E f ∧
      2 * h0 ≤ dist v0 w0 ∧ dist v0 w0 ≤ Real.sqrt 8 :=
    ⟨d.1, d.2, hstd, hmemE, by simpa [y6Fan] using hex.1, by simpa [y6Fan] using hex.2⟩
  have hkey := hineq (vPrimeP2 V f) (ePrimeP2 E f) f hcl hpack' hsub' hcard4 hnonedge hexw
  rw [tauFun_ePrime_eq_tauVEF_gen hfan hfs hsub hd1] at hkey
  exact hkey

/-- **General-`E` `ineq_tau4_diag3_tauVEF`** (for `ineq118` on any split state!):
Any 4-face whose 4 edges lie in `[2, 2h0]` and both non-edges are `≥ 3` satisfies `0.467 ≤ tauVEF`.
-/
theorem ineq_tau4_diag3_tauVEF_gen {V : Set V3} {E : Set (Set V3)} (hlpfan : LpFan V E)
    (hineq : JEJTVGBQuadDiagConcl) {d : V3 × V3}
    (hd : d ∈ dartsK 4 (hypermapOfFanTl V E hlpfan.1))
    (hstd : ∀ v w : V3,
      ({v, w} : Set V3) ∈ ePrimeP2 E ((hypermapOfFanTl V E hlpfan.1).face d) →
      2 ≤ dist v w ∧ dist v w ≤ 2 * h0)
    (hnonedge : ∀ v w : V3, v ≠ w →
      v ∈ vPrimeP2 V ((hypermapOfFanTl V E hlpfan.1).face d) →
      w ∈ vPrimeP2 V ((hypermapOfFanTl V E hlpfan.1).face d) →
      {v, w} ∉ ePrimeP2 E ((hypermapOfFanTl V E hlpfan.1).face d) →
      (3 : ℝ) ≤ dist v w) :
    (0.467 : ℝ) ≤ tauVEFP2 V E ((hypermapOfFanTl V E hlpfan.1).face d) := by
  have hfan := hlpfan.1; have hfs := hlpfan.2.1
  have hsub := hlpfan.2.2.2.1; have hpack := hlpfan.2.2.2.2
  have hd1 : d ∈ dart1OfFan V E := dartsTl_mem hd.1
  set f := (hypermapOfFanTl V E hfan).face d
  have hcl := p21_hL_of_fullySurrounded hfan hfs d hd.1
  have hsubV : vPrimeP2 V f ⊆ V := V_PRIME_SUBSET_V V f
  have hpack' : Packing (vPrimeP2 V f) :=
    fun u hu v hv hne => hpack u (hsubV hu) v (hsubV hv) hne
  have hcard4 : (vPrimeP2 V f).ncard = 4 :=
    (ncard_vPrime_eq_face_gen hfan hfs hd1).trans hd.2
  have hkey := hineq (vPrimeP2 V f) (ePrimeP2 E f) f hcl hpack' (hsubV.trans hsub) hcard4 hnonedge
    hstd
  rw [tauFun_ePrime_eq_tauVEF_gen hfan hfs hsub hd1] at hkey
  exact hkey

/-- **General-`E` `ineq_tau5_diags_tauVEF`** (for `tau5h` on any split state!):
Any 5-face whose 5 edges lie in `[2, 2h0]` and all non-edges are `≥ √8` satisfies `0.616 ≤ tauVEF`.
-/
theorem ineq_tau5_diags_tauVEF_gen {V : Set V3} {E : Set (Set V3)} (hlpfan : LpFan V E)
    (hineq : JEJTVGBPentDiagConcl) {d : V3 × V3}
    (hd : d ∈ dartsK 5 (hypermapOfFanTl V E hlpfan.1))
    (hstd : ∀ v w : V3,
      ({v, w} : Set V3) ∈ ePrimeP2 E ((hypermapOfFanTl V E hlpfan.1).face d) →
      2 ≤ dist v w ∧ dist v w ≤ 2 * h0)
    (hnonedge : ∀ v w : V3, v ≠ w →
      v ∈ vPrimeP2 V ((hypermapOfFanTl V E hlpfan.1).face d) →
      w ∈ vPrimeP2 V ((hypermapOfFanTl V E hlpfan.1).face d) →
      {v, w} ∉ ePrimeP2 E ((hypermapOfFanTl V E hlpfan.1).face d) →
      Real.sqrt 8 ≤ dist v w) :
    (0.616 : ℝ) ≤ tauVEFP2 V E ((hypermapOfFanTl V E hlpfan.1).face d) := by
  have hfan := hlpfan.1; have hfs := hlpfan.2.1
  have hsub := hlpfan.2.2.2.1; have hpack := hlpfan.2.2.2.2
  have hd1 : d ∈ dart1OfFan V E := dartsTl_mem hd.1
  set f := (hypermapOfFanTl V E hfan).face d
  have hcl := p21_hL_of_fullySurrounded hfan hfs d hd.1
  have hsubV : vPrimeP2 V f ⊆ V := V_PRIME_SUBSET_V V f
  have hpack' : Packing (vPrimeP2 V f) :=
    fun u hu v hv hne => hpack u (hsubV hu) v (hsubV hv) hne
  have hcard5 : (vPrimeP2 V f).ncard = 5 :=
    (ncard_vPrime_eq_face_gen hfan hfs hd1).trans hd.2
  have hkey := hineq (vPrimeP2 V f) (ePrimeP2 E f) f hcl hpack' (hsubV.trans hsub) hcard5 hnonedge
    hstd
  rw [tauFun_ePrime_eq_tauVEF_gen hfan hfs hsub hd1] at hkey
  exact hkey

/-! ## §3 Unconditional Pentagon 1-Diagonal & 2-Diagonal `LpTau` Transport -/

private theorem two_mul_h0_eq : (2 : ℝ) * h0 = 2.52 := by unfold h0; norm_num

private theorem face_ncard_congr_E' {V : Set V3} {E₁ E₂ : Set (Set V3)} (hE : E₁ = E₂)
    (h1 : FAN 0 V E₁) (h2 : FAN 0 V E₂) (x : V3 × V3) :
    ((hypermapOfFanTl V E₁ h1).face x).ncard = ((hypermapOfFanTl V E₂ h2).face x).ncard := by
  subst hE; rfl

private theorem dist_le_252_of_estd (st : LpGeoState) {a b : ℕ}
    (h : ({st.ctx.h a, st.ctx.h b} : Set V3) ∈ ESTD st.ctx.V) :
    dist (st.ctx.h a) (st.ctx.h b) ≤ 2.52 := by
  have h1 := st.stdEdge_le_252 (p := (a, b)) h
  change dist (st.ctx.h a) (st.ctx.h b) ≤ 2.52
  simpa [LpGeoCtx.P, lpGeoPoint, lpyeFan, st.ctx.hgdec] using h1

/-- Helper: in any `LpFan V E`, a 4-face whose 4 darts `(v,w) → (w,u) → (u,w') → (w',v)`
have `{w,u}`, `{u,w'}`, `{w',v}` of length `≤ 2.52` satisfies the `hstd` premise of
`ineq_tau4_pro_tauVEF_gen` with exceptional edge `{v, w}`! -/
theorem ePrime_std_of_quad_edges {V : Set V3} {E : Set (Set V3)}
    (hlpfan : LpFan V E) {v w : V3} (hd : (v, w) ∈ dart1OfFan V E)
    (h4 : ((hypermapOfFanTl V E hlpfan.1).face (v, w)).ncard = 4)
    (hb_wu : dist w (inverse1SigmaFan 0 V E w v) ≤ 2.52)
    (hb_uw' : dist (inverse1SigmaFan 0 V E w v) (inverse1SigmaFan 0 V E (inverse1SigmaFan 0 V E w v)
      w) ≤ 2.52)
    (hb_w'v : dist (inverse1SigmaFan 0 V E (inverse1SigmaFan 0 V E w v) w) v ≤ 2.52) :
    ∀ a b : V3,
      ({a, b} : Set V3) ∈ ePrimeP2 E ((hypermapOfFanTl V E hlpfan.1).face (v, w)) →
      ({a, b} : Set V3) ≠ ({v, w} : Set V3) →
      2 ≤ dist a b ∧ dist a b ≤ 2 * h0 := by
  obtain ⟨hFace, -, -, -, -, -, -, -, -, -⟩ := fan4_cycle hlpfan.1 hd h4
  intro a b hab hne
  rcases hab with ⟨p, q, hpq, hpqE, hpqF⟩
  have hdist_eq : dist a b = dist p q := by
    rcases Set.pair_eq_pair_iff.mp hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact dist_comm _ _
  have hlo : 2 ≤ dist a b := by
    rw [hdist_eq]
    have hpV := (FAN_in_setOfEdge 0 V E p q hlpfan.1 hpqE).1
    have hqV := (FAN_in_setOfEdge 0 V E p q hlpfan.1 hpqE).2.1
    have hpq_ne : p ≠ q := edge_ne_of_fan hlpfan.1 hpqE
    by_contra hlt
    exact hpq_ne (hlpfan.2.2.2.2 p hpV q hqV (lt_of_not_ge hlt))
  refine ⟨hlo, ?_⟩
  rw [hFace] at hpqF
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at hpqF
  rw [hdist_eq, two_mul_h0_eq]
  rcases hpqF with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact absurd hpq hne
  · exact hb_wu
  · exact hb_uw'
  · exact hb_w'v

/-- Helper: on a 4-face `(v, w)` whose two diagonals `y4'(v, w)` and `y4'(f(v, w))`
are `≥ √8`, every non-edge in `vPrime_p2 V (face (v, w))` has `dist ≥ √8`! -/
theorem quad_nonedge_ge_sqrt8 {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN 0 V E) {v w : V3} (hd : (v, w) ∈ dart1OfFan V E)
    (h4 : ((hypermapOfFanTl V E hfan).face (v, w)).ncard = 4)
    (hd1 : Real.sqrt 8 ≤ y4pFan V E (v, w))
    (hd2 : Real.sqrt 8 ≤ y4pFan V E (fFanPairExt 0 V E (v, w))) :
    ∀ a b : V3, a ≠ b →
      a ∈ vPrimeP2 V ((hypermapOfFanTl V E hfan).face (v, w)) →
      b ∈ vPrimeP2 V ((hypermapOfFanTl V E hfan).face (v, w)) →
      {a, b} ∉ ePrimeP2 E ((hypermapOfFanTl V E hfan).face (v, w)) →
      Real.sqrt 8 ≤ dist a b := by
  obtain ⟨-, hwu1, -, -, hσvw, -, hx0, -, -, -⟩ := fan4_cycle hfan hd h4
  set u := inverse1SigmaFan 0 V E w v with hu
  set w' := inverse1SigmaFan 0 V E u w with hw'
  have hσwu : sigmaFan 0 V E w u = v := by
    have h := (INVERSE1_SIGMA_FAN hfan).2.1 v (by rw [Set.pair_comm]; exact hd)
    rwa [← hu] at h
  have hdw' : Real.sqrt 8 ≤ dist w w' := by
    have h := (ys_eq_alt hfan hd).2.2.2.1
    rw [hσvw] at h; linarith
  have huv : Real.sqrt 8 ≤ dist u v := by
    rw [hx0] at hd2
    have h := (ys_eq_alt hfan hwu1).2.2.2.1
    rw [hσwu] at h; linarith
  intro a b hab ha hb hne
  have hq := quad_diags_imp hfan hd h4 hab ha hb hne
  rw [← hu, ← hw'] at hq
  rcases hq with (h | h) | (h | h)
  · rcases Prod.mk.inj h with ⟨rfl, rfl⟩; exact hdw'
  · rcases Prod.mk.inj h with ⟨rfl, rfl⟩; rw [dist_comm]; exact hdw'
  · rcases Prod.mk.inj h with ⟨rfl, rfl⟩; rw [dist_comm]; exact huv
  · rcases Prod.mk.inj h with ⟨rfl, rfl⟩; exact huv

private theorem fFanPair_of_prevEl (ctx : LpGeoCtx) {d1 d2 : ℕ × ℕ}
    (hd1 : d1 ∈ listOfDarts ctx.L) (hd2 : d2 ∈ listOfDarts ctx.L)
    (hprev : prevEl (findFaceDarts ctx.L d2) d2 = d1) :
    fFanPair 0 ctx.V ctx.E (ctx.g d1) = ctx.g d2 := by
  have hc := (ctx.hcomm d1 (List.mem_toFinset.mpr hd1)).2.2
  rw [faceMapTl_apply (ctx.g_mem_dart1 hd1),
      faceMap_hypermapOfList ctx.L ctx.hL (List.mem_toFinset.mpr hd1)] at hc
  have hff : findFaceDarts ctx.L d1 = findFaceDarts ctx.L d2 := by
    have h1_in := prevEl_mem_of_mem ((Kepler.Text.TameLp.dart_in_face ctx.L d2).mpr hd2)
    rw [hprev] at h1_in
    exact Kepler.Text.TameLp.findFaceDarts_congr_of_mem ctx.hL.1 hd2 h1_in
  have hnod : (findFaceDarts ctx.L d2).Nodup := by
    obtain ⟨L₁, f, L₂, hLeq, -, -, hfind⟩ := split_at_first_face hd2
    rw [hfind]
    have hn := ctx.hL.1; rw [hLeq] at hn; unfold listOfDarts at hn
    simp only [List.map_append, List.map_cons, List.flatten_append, List.flatten_cons] at hn
    exact ((List.nodup_append.mp hn).2.1 |> List.nodup_append.mp).1
  have hnext : fList ctx.L d1 = d2 := by
    unfold fList; rw [hff, ← hprev]
    exact Kepler.Text.TameLp.nextEl_prevEl hnod ((Kepler.Text.TameLp.dart_in_face ctx.L d2).mpr hd2)
  rw [hnext] at hc
  exact hc

/-- **Unconditional Single-Cut Pentagon `LpTau` Transport (HOL `lp_tau_split5_one_diag`)**:
Given a pentagon `[v0, v1, v2, v3, v4]` in `st.ctx.L` with all 5 edges in `ESTD st.ctx.V`,
if `ye(v0, v2) ≤ √8`, `√8 ≤ ye(v2, v4)`, and `√8 ≤ ye(v3, v0)`, then splitting along
`d0 = (v1, v2)` preserves `LpTau` UNCONDITIONALLY (zero face-tau hypotheses)! -/
theorem lpTau_split5_one_diag_ctx (st : LpGeoState) (hlpineq : LpIneqs) (hmain : lpMainEstimate)
    {v0 v1 v2 v3 v4 : ℕ}
    (h01 : (v0, v1) ∈ listOfDarts st.ctx.L)
    (h12 : (v1, v2) ∈ listOfDarts st.ctx.L)
    (h23 : (v2, v3) ∈ listOfDarts st.ctx.L)
    (_h34 : (v3, v4) ∈ listOfDarts st.ctx.L)
    (_h40 : (v4, v0) ∈ listOfDarts st.ctx.L)
    (h5 : (findFaceDarts st.ctx.L (v1, v2)).length = 5)
    (hprev12 : prevEl (findFaceDarts st.ctx.L (v1, v2)) (v1, v2) = (v0, v1))
    (hprev01 : prevEl (findFaceDarts st.ctx.L (v0, v1)) (v0, v1) = (v4, v0))
    (_hprev40 : prevEl (findFaceDarts st.ctx.L (v4, v0)) (v4, v0) = (v3, v4))
    (_hprev34 : prevEl (findFaceDarts st.ctx.L (v3, v4)) (v3, v4) = (v2, v3))
    (hprev23 : prevEl (findFaceDarts st.ctx.L (v2, v3)) (v2, v3) = (v1, v2))
    (he01 : ({st.ctx.h v0, st.ctx.h v1} : Set V3) ∈ ESTD st.ctx.V)
    (he12 : ({st.ctx.h v1, st.ctx.h v2} : Set V3) ∈ ESTD st.ctx.V)
    (he23 : ({st.ctx.h v2, st.ctx.h v3} : Set V3) ∈ ESTD st.ctx.V)
    (he34 : ({st.ctx.h v3, st.ctx.h v4} : Set V3) ∈ ESTD st.ctx.V)
    (he40 : ({st.ctx.h v4, st.ctx.h v0} : Set V3) ∈ ESTD st.ctx.V)
    (ha0 : st.ctx.P (.inl (.ye (v0, v2))) ≤ sqrt8)
    (ha2 : sqrt8 ≤ st.ctx.P (.inl (.ye (v2, v4))))
    (ha3 : sqrt8 ≤ st.ctx.P (.inl (.ye (v3, v0)))) :
    let h3 : 3 < (findFaceDarts st.ctx.L (v1, v2)).length := by omega
    LpTau _ _ (lpCondTrans1 st.ctx h12 h3).hfan := by
  intro h3
  have hd5 : st.ctx.g (v1, v2) ∈ dartsK 5 (hypermapOfFanTl st.ctx.V st.ctx.E st.ctx.hfan) :=
    ⟨mem_dartsTl (st.ctx.g_mem_dart1 h12), by rw [ctx_face_ncard_eq st.ctx h12, h5]⟩
  have b01 := dist_le_252_of_estd st he01
  have b12 := dist_le_252_of_estd st he12
  have b23 := dist_le_252_of_estd st he23
  have b34 := dist_le_252_of_estd st he34
  have b40 := dist_le_252_of_estd st he40
  have hσ12 : sigmaFan 0 st.ctx.V st.ctx.E (st.ctx.h v1) (st.ctx.h v2) = st.ctx.h v0 := by
    have h := ctx_h_w1_eq_sigma st.ctx h12; rw [hprev12, st.ctx.hgdec] at h; exact h.symm
  have hσ01 : sigmaFan 0 st.ctx.V st.ctx.E (st.ctx.h v0) (st.ctx.h v1) = st.ctx.h v4 := by
    have h := ctx_h_w1_eq_sigma st.ctx h01; rw [hprev01, st.ctx.hgdec] at h; exact h.symm
  have hy5 : y5Fan st.ctx.V st.ctx.E (st.ctx.g (v1, v2)) ≤ 2.52 := by
    have h := (ys_eq_alt st.ctx.hfan (st.ctx.g_mem_dart1 h12)).2.2.2.2.1
    rw [st.ctx.hgdec] at h ⊢; rw [h, hσ12, dist_comm]; exact b01
  have hy6 : y6Fan (st.ctx.g (v1, v2)) ≤ 2.52 := by
    change dist (st.ctx.g (v1, v2)).1 (st.ctx.g (v1, v2)).2 ≤ 2.52
    rw [st.ctx.hgdec]; exact b12
  have hy4_eq : y4pFan st.ctx.V st.ctx.E (st.ctx.g (v1, v2)) = dist (st.ctx.h v0) (st.ctx.h v2) :=
    by
    have h := (ys_eq_alt st.ctx.hfan (st.ctx.g_mem_dart1 h12)).2.2.2.1
    rw [st.ctx.hgdec] at h ⊢; rw [h, hσ12, dist_comm]
  have hy4 : y4pFan st.ctx.V st.ctx.E (st.ctx.g (v1, v2)) ≤ sqrt8 := by
    rw [hy4_eq]; simpa [LpGeoCtx.P, lpGeoPoint, lpyeFan, st.ctx.hgdec] using ha0
  have hy4_lo : (2.52 : ℝ) ≤ dist (st.ctx.h v0) (st.ctx.h v2) := by
    rw [← hy4_eq]
    exact y4pFan_ge_252_of_lpFan st.ctx.hlpfan (st.ctx.g_mem_dart1 h12)
      (by rw [ctx_face_ncard_eq st.ctx h12, h5]; omega)
  refine lpTau_split5_one_diag_of_quad st.ctx.hlpfan st.hlptau hlpineq hd5
    (lpCondTrans1 st.ctx h12 h3).hfan hy5 hy6 hy4 ?_
  have hgw_eq : (sigmaFan 0 st.ctx.V st.ctx.E (st.ctx.g (v1, v2)).1 (st.ctx.g (v1, v2)).2,
      (st.ctx.g (v1, v2)).2) = (st.ctx.h v0, st.ctx.h v2) := by
    rw [st.ctx.hgdec (v1, v2), hσ12]
  rw [hgw_eq]
  have h12_1 : (st.ctx.h v1, st.ctx.h v2) ∈ dart1OfFan st.ctx.V st.ctx.E := by
    rw [← st.ctx.hgdec (v1, v2)]; exact st.ctx.g_mem_dart1 h12
  have h12_fan : (st.ctx.h v1, st.ctx.h v2) ∈ dartOfFan st.ctx.V st.ctx.E := Or.inr h12_1
  have h3_fan : 3 < ((hypermapOfFanTl st.ctx.V st.ctx.E st.ctx.hfan).face (st.ctx.h v1, st.ctx.h
    v2)).ncard := by
    rw [← st.ctx.hgdec (v1, v2), ctx_face_ncard_eq st.ctx h12, h5]; omega
  have hE'_eq : (lpCondTrans1 st.ctx h12 h3).E = splitFanEdge st.ctx.V st.ctx.E (st.ctx.h v1)
    (st.ctx.h v2) := by
    change addDiag st.ctx.V st.ctx.E (st.ctx.g (v1, v2)) = _
    rw [addDiag_of_mem (st.ctx.g_mem_dart1 h12), st.ctx.hgdec]; rfl
  have hsplit := fan_split_fan_face st.ctx.hfan st.ctx.hlpfan.2.1 h12_fan
  have hexpl := face_split_fan_face_explicit st.ctx.hfan st.ctx.hlpfan.2.1 h12_fan hsplit.1 h3_fan
  have hcard4 : ((hypermapOfFanTl st.ctx.V (lpCondTrans1 st.ctx h12 h3).E
      (lpCondTrans1 st.ctx h12 h3).hfan).face (st.ctx.h v0, st.ctx.h v2)).ncard = 4 := by
    have hc := hexpl.2.2.2.1
    have h5' : ((hypermapOfFanTl st.ctx.V st.ctx.E st.ctx.hfan).face (st.ctx.h v1, st.ctx.h
      v2)).ncard = 5 := by
      rw [← st.ctx.hgdec (v1, v2), ctx_face_ncard_eq st.ctx h12, h5]
    rw [h5'] at hc
    rw [← hσ12]
    exact (face_ncard_congr_E' hE'_eq (lpCondTrans1 st.ctx h12 h3).hfan hsplit.1 _).trans hc
  have hd02_1 : (st.ctx.h v0, st.ctx.h v2) ∈ dart1OfFan st.ctx.V (lpCondTrans1 st.ctx h12 h3).E :=
    by
    rw [hE'_eq]; change ({st.ctx.h v0, st.ctx.h v2} : Set V3) ∈ splitFanEdge st.ctx.V st.ctx.E
      (st.ctx.h v1) (st.ctx.h v2)
    rw [Set.pair_comm, ← hσ12]; exact Set.mem_insert _ _
  have hd02_4 : (st.ctx.h v0, st.ctx.h v2) ∈ dartsK 4 (hypermapOfFanTl st.ctx.V (lpCondTrans1 st.ctx
    h12 h3).E
      (lpCondTrans1 st.ctx h12 h3).hfan) := ⟨mem_dartsTl hd02_1, hcard4⟩
  have h23_1 : (st.ctx.h v2, st.ctx.h v3) ∈ dart1OfFan st.ctx.V (lpCondTrans1 st.ctx h12 h3).E := by
    rw [hE'_eq]
    exact dart1_subset_splitFanEdge (st.ctx.h v1) (st.ctx.h v2)
      (by rw [← st.ctx.hgdec (v2, v3)]; exact st.ctx.g_mem_dart1 h23)
  -- `fFanPairExt` at `(v0, v2)` in the split fan equals `(v2, v3)`!
  have hf_fan := f_split_fan_face st.ctx.hfan st.ctx.hlpfan.2.1 h12_fan h3_fan
  dsimp only at hf_fan
  have hf02 : fFanPairExt 0 st.ctx.V (lpCondTrans1 st.ctx h12 h3).E (st.ctx.h v0, st.ctx.h v2)
      = (st.ctx.h v2, st.ctx.h v3) := by
    unfold fFanPairExt; rw [ite_eq_left hd02_1, hE'_eq]
    have h := hf_fan.2.2.1
    rw [hσ12] at h
    have hf12_old := fFanPair_of_prevEl st.ctx h12 h23 hprev23
    rw [st.ctx.hgdec (v1, v2), st.ctx.hgdec (v2, v3)] at hf12_old
    exact h.trans hf12_old
  obtain ⟨-, -, -, -, hσ02', -, hf02_cyc, -, -, -⟩ :=
    fan4_cycle (lpCondTrans1 st.ctx h12 h3).hfan hd02_1 hcard4
  have hu_eq : inverse1SigmaFan 0 st.ctx.V (lpCondTrans1 st.ctx h12 h3).E (st.ctx.h v2) (st.ctx.h
    v0)
      = st.ctx.h v3 :=
    congrArg Prod.snd (hf02_cyc.symm.trans hf02)
  have hw'_eq : inverse1SigmaFan 0 st.ctx.V (lpCondTrans1 st.ctx h12 h3).E
      (inverse1SigmaFan 0 st.ctx.V (lpCondTrans1 st.ctx h12 h3).E (st.ctx.h v2) (st.ctx.h v0))
      (st.ctx.h v2) = st.ctx.h v4 := by
    have hσ02'' : sigmaFan 0 st.ctx.V (lpCondTrans1 st.ctx h12 h3).E (st.ctx.h v0) (st.ctx.h v2)
        = inverse1SigmaFan 0 st.ctx.V (lpCondTrans1 st.ctx h12 h3).E
            (inverse1SigmaFan 0 st.ctx.V (lpCondTrans1 st.ctx h12 h3).E (st.ctx.h v2) (st.ctx.h v0))
            (st.ctx.h v2) := hσ02'
    rw [← hσ02'', hE'_eq, ← hσ12]
    have h := sigmaFan_split_w1w st.ctx.hfan st.ctx.hlpfan.2.1 h12_1 h3_fan
    dsimp only at h
    rw [h, hσ12, hσ01]
  have hy4_hi_dist : dist (st.ctx.h v0) (st.ctx.h v2) ≤ Real.sqrt 8 := by
    rw [← hy4_eq]; exact hy4
  have hge := ineq_tau4_pro_tauVEF_gen (lpCondTrans1 st.ctx h12 h3).hlpfan hmain.2.2.2.2.1 hd02_4
    ⟨by rw [two_mul_h0_eq]; exact hy4_lo, by simpa [y6Fan] using hy4_hi_dist⟩
    (ePrime_std_of_quad_edges (lpCondTrans1 st.ctx h12 h3).hlpfan hd02_1 hcard4
      (by rw [lpCondTrans1_V, hu_eq]; exact b23)
      (by
        rw [lpCondTrans1_V]
        have h1 : dist (inverse1SigmaFan 0 st.ctx.V (lpCondTrans1 st.ctx h12 h3).E (st.ctx.h v2)
          (st.ctx.h v0))
            (inverse1SigmaFan 0 st.ctx.V (lpCondTrans1 st.ctx h12 h3).E
              (inverse1SigmaFan 0 st.ctx.V (lpCondTrans1 st.ctx h12 h3).E (st.ctx.h v2) (st.ctx.h
                v0))
              (st.ctx.h v2)) = dist (st.ctx.h v3) (st.ctx.h v4) := by rw [hw'_eq, hu_eq]
        rw [h1]; exact b34)
      (by rw [lpCondTrans1_V, hw'_eq]; exact b40))
    (quad_nonedge_ge_sqrt8 (lpCondTrans1 st.ctx h12 h3).hfan hd02_1 hcard4
      (by
        rw [lpCondTrans1_V]
        have h := (ys_eq_alt (lpCondTrans1 st.ctx h12 h3).hfan hd02_1).2.2.2.1
        rw [lpCondTrans1_V] at h
        rw [h]
        have hσ02'' : sigmaFan 0 st.ctx.V (lpCondTrans1 st.ctx h12 h3).E (st.ctx.h v0) (st.ctx.h v2)
          = st.ctx.h v4 :=
          hσ02'.trans hw'_eq
        rw [hσ02'']
        simpa [LpGeoCtx.P, lpGeoPoint, lpyeFan, st.ctx.hgdec, sqrt8] using ha2)
      (by
        rw [lpCondTrans1_V, hf02]
        have h := (ys_eq_alt (lpCondTrans1 st.ctx h12 h3).hfan h23_1).2.2.2.1
        rw [lpCondTrans1_V] at h
        have hσ23' : sigmaFan 0 st.ctx.V (lpCondTrans1 st.ctx h12 h3).E (st.ctx.h v2) (st.ctx.h v3)
          = st.ctx.h v0 := by
          have hinv := (INVERSE1_SIGMA_FAN (lpCondTrans1 st.ctx h12 h3).hfan).2.1 (st.ctx.h v0)
            (by
              rw [Set.pair_comm]
              exact hd02_1)
          rw [lpCondTrans1_V] at hinv
          rwa [hu_eq] at hinv
        rw [h, hσ23']
        simpa [LpGeoCtx.P, lpGeoPoint, lpyeFan, st.ctx.hgdec, sqrt8] using ha3))
  exact le_trans (by norm_num) hge

private theorem sigma_eq_of_previous (ctx : LpGeoCtx) {a b c : ℕ}
    (hd : (b, c) ∈ listOfDarts ctx.L)
    (hp : prevEl (findFaceDarts ctx.L (b, c)) (b, c) = (a, b)) :
    sigmaFan 0 ctx.V ctx.E (ctx.h b) (ctx.h c) = ctx.h a := by
  have h := ctx_h_w1_eq_sigma ctx hd
  rw [hp, ctx.hgdec] at h
  exact h.symm

private theorem diagonal_lower_of_long_face (ctx : LpGeoCtx) {a b c : ℕ}
    (hd : (b, c) ∈ listOfDarts ctx.L)
    (hsize : 3 < (findFaceDarts ctx.L (b, c)).length)
    (hsigma : sigmaFan 0 ctx.V ctx.E (ctx.h b) (ctx.h c) = ctx.h a) :
    (2.52 : ℝ) ≤ dist (ctx.h a) (ctx.h c) := by
  have hdart : (ctx.h b, ctx.h c) ∈ dart1OfFan ctx.V ctx.E := by
    rw [← ctx.hgdec (b, c)]
    exact ctx.g_mem_dart1 hd
  have bound := y4pFan_ge_252_of_lpFan ctx.hlpfan hdart
    (by rwa [← ctx.hgdec (b, c), ctx_face_ncard_eq ctx hd])
  rw [(ys_eq_alt ctx.hfan hdart).2.2.2.1, hsigma, dist_comm] at bound
  exact bound

/-- The faces of the first cut of the pentagon other than the face of `(v3, v4)` keep `0 ≤ τ`. -/
private theorem lpTau_split5_first_cut (st : LpGeoState) (hlpineq : LpIneqs) {v0 v1 v2 v3 v4 : ℕ}
    (h12 : (v1, v2) ∈ listOfDarts st.ctx.L)
    (h5 : (findFaceDarts st.ctx.L (v1, v2)).length = 5)
    (h3_1 : 3 < (findFaceDarts st.ctx.L (v1, v2)).length)
    (hprev12 : prevEl (findFaceDarts st.ctx.L (v1, v2)) (v1, v2) = (v0, v1))
    (hd34' : (v3, v4) ∈ listOfDarts (u2splitFacesAt st.ctx.L (v1, v2)))
    (hprev34' : prevEl (findFaceDarts (u2splitFacesAt st.ctx.L (v1, v2)) (v3, v4)) (v3, v4) = (v2,
      v3))
    (hprev23' : prevEl (findFaceDarts (u2splitFacesAt st.ctx.L (v1, v2)) (v2, v3)) (v2, v3) = (v0,
      v2))
    (h23_L1 : (v2, v3) ∈ listOfDarts (u2splitFacesAt st.ctx.L (v1, v2)))
    (hv0 : 2 ≤ ‖st.ctx.h v0‖ ∧ ‖st.ctx.h v0‖ ≤ 2.52)
    (hv1 : 2 ≤ ‖st.ctx.h v1‖ ∧ ‖st.ctx.h v1‖ ≤ 2.52)
    (hv2 : 2 ≤ ‖st.ctx.h v2‖ ∧ ‖st.ctx.h v2‖ ≤ 2.52)
    (hd02_lo : (2.52 : ℝ) ≤ dist (st.ctx.h v0) (st.ctx.h v2))
    (hd02_hi : dist (st.ctx.h v0) (st.ctx.h v2) ≤ sqrt8)
    (lo01 : 2 ≤ dist (st.ctx.h v0) (st.ctx.h v1)) (b01 : dist (st.ctx.h v0) (st.ctx.h v1) ≤ 2.52)
    (lo12 : 2 ≤ dist (st.ctx.h v1) (st.ctx.h v2)) (b12 : dist (st.ctx.h v1) (st.ctx.h v2) ≤ 2.52)
    {f : Set (V3 × V3)} :
    let ctx1 := lpCondTrans1 st.ctx h12 h3_1
    f ∈ (hypermapOfFanTl st.ctx.V ctx1.E ctx1.hfan).faceSet →
    f ≠ (hypermapOfFanTl st.ctx.V ctx1.E ctx1.hfan).face (st.ctx.g (v3, v4)) →
    0 ≤ tauVEFP2 st.ctx.V ctx1.E f := by
  intro ctx1 hf1 hf1_ne
  have hsub := st.ctx.hlpfan.2.2.2.1
  have hσ12 := sigma_eq_of_previous st.ctx h12 hprev12
  -- Now classify `f ∈ faceSet(ctx1)` via `faces_addDiag` for Cut 1!
  have hd12_1 : st.ctx.g (v1, v2) ∈ dart1OfFan st.ctx.V st.ctx.E := st.ctx.g_mem_dart1 h12
  have hd12_fan : st.ctx.g (v1, v2) ∈ dartOfFan st.ctx.V st.ctx.E := Or.inr hd12_1
  have hadd1 : ctx1.E = splitFanEdge st.ctx.V st.ctx.E (st.ctx.g (v1, v2)).1 (st.ctx.g (v1, v2)).2
    := by
    change addDiag st.ctx.V st.ctx.E (st.ctx.g (v1, v2)) = _
    rw [addDiag_of_mem hd12_1]; rfl
  have h3_fan1 : 3 < ((hypermapOfFanTl st.ctx.V st.ctx.E st.ctx.hfan).face (st.ctx.g (v1,
    v2))).ncard := by
    rw [ctx_face_ncard_eq st.ctx h12, h5]; omega
  have hfaces1 := faces_addDiag st.ctx.hfan st.ctx.hlpfan.2.1 hd12_fan ctx1.hfan
  dsimp only at hfaces1
  change f ∈ (hypermapOfFanTl st.ctx.V (addDiag st.ctx.V st.ctx.E (st.ctx.g (v1, v2)))
    ctx1.hfan).faceSet at hf1
  rw [hfaces1] at hf1
  have hsplit1 := fan_split_fan_face st.ctx.hfan st.ctx.hlpfan.2.1 hd12_fan
  have hexpl1 := face_split_fan_face_explicit st.ctx.hfan st.ctx.hlpfan.2.1 hd12_fan hsplit1.1
    h3_fan1
  have hσ12_g : sigmaFan 0 st.ctx.V st.ctx.E (st.ctx.g (v1, v2)).1 (st.ctx.g (v1, v2)).2 =
    st.ctx.h v0 := by
    rw [st.ctx.hgdec (v1, v2)]; exact hσ12
  rcases hf1 with rfl | rfl | ⟨hf0, hf0_ne⟩
  · -- Triangle 1 from Cut 1: `[v0, v1, v2]` at `g (v1, v2)` → `apex_flat`!
    have hcard : ((hypermapOfFanTl st.ctx.V ctx1.E ctx1.hfan).face (st.ctx.g (v1, v2))).ncard = 3
      :=
      (face_ncard_congr_E' hadd1 ctx1.hfan hsplit1.1 (st.ctx.g (v1, v2))).trans hexpl1.2.2.1
    have hd12_c1 : st.ctx.g (v1, v2) ∈ dart1OfFan st.ctx.V ctx1.E := by
      rw [hadd1]; exact dart1_subset_splitFanEdge _ _ hd12_1
    have htaum := dart3_tauVEF_eq_taum (V := st.ctx.V) (E := ctx1.E) ctx1.hfan ctx1.hlpfan.2.1
      hsub ⟨mem_dartsTl hd12_c1, hcard⟩
    change 0 ≤ tauVEFP2 st.ctx.V ctx1.E ((hypermapOfFanTl st.ctx.V ctx1.E ctx1.hfan).face
      (st.ctx.g (v1, v2)))
    rw [htaum]
    have hσ : sigmaFan 0 st.ctx.V ctx1.E (st.ctx.g (v1, v2)).1 (st.ctx.g (v1, v2)).2 = st.ctx.h v0
      := by
      rw [hadd1, sigmaFan_split_vw st.ctx.hfan st.ctx.hlpfan.2.1 hd12_1 h3_fan1, hσ12_g]
    obtain ⟨e1, e2, e3, e4, e5, e6⟩ := ys_eq_alt (V := st.ctx.V) (E := ctx1.E) ctx1.hfan hd12_c1
    rw [e1, e2, e3, e4, e5, e6, hσ, st.ctx.hgdec (v1, v2),
      dist_comm (st.ctx.h v2) (st.ctx.h v0), dist_comm (st.ctx.h v1) (st.ctx.h v0)]
    exact taum_nonneg_of_apex_flat hlpineq hv1 hv2 hv0
      ⟨hd02_lo, hd02_hi⟩ ⟨lo01, b01⟩ ⟨lo12, b12⟩
  · -- Impossible! `face_E1 (v0, v2) = face_E1 (v3, v4)`, contradicting `hf1_ne`!
    exfalso; apply hf1_ne
    have h02_mem : (sigmaFan 0 st.ctx.V st.ctx.E (st.ctx.g (v1, v2)).1 (st.ctx.g (v1, v2)).2,
        (st.ctx.g (v1, v2)).2) ∈ (hypermapOfFanTl st.ctx.V ctx1.E ctx1.hfan).face (st.ctx.g (v3,
          v4)) := by
      have hff1 : findFaceDarts ctx1.L (v2, v3) = findFaceDarts ctx1.L (v3, v4) := by
        have hm := prevEl_mem_of_mem ((Kepler.Text.TameLp.dart_in_face ctx1.L (v3, v4)).mpr hd34')
        change prevEl (findFaceDarts (u2splitFacesAt st.ctx.L (v1, v2)) (v3, v4)) (v3, v4) ∈ _
          at hm
        rw [hprev34'] at hm
        exact Kepler.Text.TameLp.findFaceDarts_congr_of_mem ctx1.hL.1 hd34' hm
      have h02_in : (v0, v2) ∈ findFaceDarts ctx1.L (v3, v4) := by
        rw [← hff1]
        have hm := prevEl_mem_of_mem ((Kepler.Text.TameLp.dart_in_face ctx1.L (v2, v3)).mpr
          h23_L1)
        change prevEl (findFaceDarts (u2splitFacesAt st.ctx.L (v1, v2)) (v2, v3)) (v2, v3) ∈ _
          at hm
        rwa [hprev23'] at hm
      change _ ∈ (hypermapOfFanTl ctx1.V ctx1.E ctx1.hfan).face (ctx1.g (v3, v4))
      rw [← ctx1.face_image_eq hd34', ctx1.list_face_eq_findFaceDarts hd34']
      refine ⟨(v0, v2), h02_in, ?_⟩
      change st.ctx.g (v0, v2) = _
      rw [hσ12_g, st.ctx.hgdec (v1, v2)]; exact st.ctx.hgdec (v0, v2)
    exact (Hypermap.face_eq_of_mem _ h02_mem).symm
  · -- Untouched face from `st.ctx`!
    rw [hadd1, tau_split_fan_face_eq st.ctx.hfan st.ctx.hlpfan.2.1 hd12_fan hf0 hf0_ne]
    exact st.hlptau f hf0

/-- **Unconditional Double-Cut Pentagon `LpTau` Transport (HOL `lp_tau_split5_two_diags`)**:
Given a pentagon `[v0, v1, v2, v3, v4]` in `st.ctx.L` with all 5 edges in `ESTD st.ctx.V`,
if `ye(v0, v2) ≤ √8` and `ye(v2, v4) ≤ √8`, then splitting sequentially at `(v1, v2)`
and `(v3, v4)` produces 3 triangles (`[v0,v1,v2]` via `apex_flat`, `[v2,v3,v4]` via `apex_flat`,
`[v0,v2,v4]` via `apex_A`) and preserves `LpTau` UNCONDITIONALLY! -/
theorem lpTau_split5_two_diags_ctx (st : LpGeoState) (hlpineq : LpIneqs)
    {v0 v1 v2 v3 v4 : ℕ}
    (h01 : (v0, v1) ∈ listOfDarts st.ctx.L)
    (h12 : (v1, v2) ∈ listOfDarts st.ctx.L)
    (h23 : (v2, v3) ∈ listOfDarts st.ctx.L)
    (h34 : (v3, v4) ∈ listOfDarts st.ctx.L)
    (h40 : (v4, v0) ∈ listOfDarts st.ctx.L)
    (h5 : (findFaceDarts st.ctx.L (v1, v2)).length = 5)
    (hprev12 : prevEl (findFaceDarts st.ctx.L (v1, v2)) (v1, v2) = (v0, v1))
    (_hprev01 : prevEl (findFaceDarts st.ctx.L (v0, v1)) (v0, v1) = (v4, v0))
    (_hprev40 : prevEl (findFaceDarts st.ctx.L (v4, v0)) (v4, v0) = (v3, v4))
    (_hprev34 : prevEl (findFaceDarts st.ctx.L (v3, v4)) (v3, v4) = (v2, v3))
    (_hprev23 : prevEl (findFaceDarts st.ctx.L (v2, v3)) (v2, v3) = (v1, v2))
    (hd34' : (v3, v4) ∈ listOfDarts (u2splitFacesAt st.ctx.L (v1, v2)))
    (h4_34' : (findFaceDarts (u2splitFacesAt st.ctx.L (v1, v2)) (v3, v4)).length = 4)
    (hprev34' : prevEl (findFaceDarts (u2splitFacesAt st.ctx.L (v1, v2)) (v3, v4)) (v3, v4) = (v2,
      v3))
    (hprev23' : prevEl (findFaceDarts (u2splitFacesAt st.ctx.L (v1, v2)) (v2, v3)) (v2, v3) = (v0,
      v2))
    (_hprev02' : prevEl (findFaceDarts (u2splitFacesAt st.ctx.L (v1, v2)) (v0, v2)) (v0, v2) = (v4,
      v0))
    (he01 : ({st.ctx.h v0, st.ctx.h v1} : Set V3) ∈ ESTD st.ctx.V)
    (he12 : ({st.ctx.h v1, st.ctx.h v2} : Set V3) ∈ ESTD st.ctx.V)
    (he23 : ({st.ctx.h v2, st.ctx.h v3} : Set V3) ∈ ESTD st.ctx.V)
    (he34 : ({st.ctx.h v3, st.ctx.h v4} : Set V3) ∈ ESTD st.ctx.V)
    (he40 : ({st.ctx.h v4, st.ctx.h v0} : Set V3) ∈ ESTD st.ctx.V)
    (ha0 : st.ctx.P (.inl (.ye (v0, v2))) ≤ sqrt8)
    (ha2 : st.ctx.P (.inl (.ye (v2, v4))) ≤ sqrt8) :
    let h3_1 : 3 < (findFaceDarts st.ctx.L (v1, v2)).length := by omega
    let h3_2 : 3 < (findFaceDarts (u2splitFacesAt st.ctx.L (v1, v2)) (v3, v4)).length := by omega
    LpTau _ _ (lpCondTrans2 st.ctx h12 h3_1 hd34' h3_2).hfan := by
  intro h3_1 h3_2
  let ctx1 := lpCondTrans1 st.ctx h12 h3_1
  let ctx2 := lpCondTrans1 ctx1 hd34' h3_2
  have hsub := st.ctx.hlpfan.2.2.2.1
  have hpack := st.ctx.hlpfan.2.2.2.2
  have b01 := dist_le_252_of_estd st he01
  have b12 := dist_le_252_of_estd st he12
  have b23 := dist_le_252_of_estd st he23
  have b34 := dist_le_252_of_estd st he34
  have b40 := dist_le_252_of_estd st he40
  have lo01 : 2 ≤ dist (st.ctx.h v0) (st.ctx.h v1) := by
    simpa [y6Fan, st.ctx.hgdec] using y6_lo st.ctx.hfan hpack (st.ctx.g_mem_dart1 h01)
  have lo12 : 2 ≤ dist (st.ctx.h v1) (st.ctx.h v2) := by
    simpa [y6Fan, st.ctx.hgdec] using y6_lo st.ctx.hfan hpack (st.ctx.g_mem_dart1 h12)
  have lo23 : 2 ≤ dist (st.ctx.h v2) (st.ctx.h v3) := by
    simpa [y6Fan, st.ctx.hgdec] using y6_lo st.ctx.hfan hpack (st.ctx.g_mem_dart1 h23)
  have lo34 : 2 ≤ dist (st.ctx.h v3) (st.ctx.h v4) := by
    simpa [y6Fan, st.ctx.hgdec] using y6_lo st.ctx.hfan hpack (st.ctx.g_mem_dart1 h34)
  have lo40 : 2 ≤ dist (st.ctx.h v4) (st.ctx.h v0) := by
    simpa [y6Fan, st.ctx.hgdec] using y6_lo st.ctx.hfan hpack (st.ctx.g_mem_dart1 h40)
  have nb : ∀ {a b : ℕ}, (a, b) ∈ listOfDarts st.ctx.L → 2 ≤ ‖st.ctx.h a‖ ∧ ‖st.ctx.h a‖ ≤ 2.52 :=
    by
    intro a b hab
    have hd1 := st.ctx.g_mem_dart1 hab; rw [st.ctx.hgdec] at hd1
    have h := yk_norm_v hsub (FAN_in_setOfEdge 0 st.ctx.V st.ctx.E (st.ctx.h a) (st.ctx.h b)
      st.ctx.hfan hd1).1
    exact ⟨h.1, h.2.trans_eq two_mul_h0_eq⟩
  have hv0 := nb h01; have hv1 := nb h12; have hv2 := nb h23; have hv3 := nb h34; have hv4 := nb h40
  have hσ12 := sigma_eq_of_previous st.ctx h12 hprev12
  have hσ34_1 := sigma_eq_of_previous ctx1 hd34' hprev34'
  have h23_L1 : (v2, v3) ∈ listOfDarts ctx1.L := by
    have hperm := u2splitFacesAt_darts_perm st.ctx.hL h12 h3_1
    change (v2, v3) ∈ listOfDarts (u2splitFacesAt st.ctx.L (v1, v2))
    rw [hperm.mem_iff]; right; right; exact h23
  have hσ23_1 := sigma_eq_of_previous ctx1 h23_L1 hprev23'
  have hd02_lo := diagonal_lower_of_long_face st.ctx h12 h3_1 hσ12
  have hd02_hi : dist (st.ctx.h v0) (st.ctx.h v2) ≤ sqrt8 := by
    simpa [LpGeoCtx.P, lpGeoPoint, lpyeFan, st.ctx.hgdec] using ha0
  have hd24_lo := diagonal_lower_of_long_face ctx1 hd34' h3_2 hσ34_1
  have hd24_hi : dist (st.ctx.h v2) (st.ctx.h v4) ≤ sqrt8 := by
    simpa [LpGeoCtx.P, lpGeoPoint, lpyeFan, st.ctx.hgdec] using ha2
  -- Classify every face `f` of `ctx2` via `faces_addDiag` twice!
  intro f hf
  have hd34_1 : st.ctx.g (v3, v4) ∈ dart1OfFan st.ctx.V ctx1.E := ctx1.g_mem_dart1 hd34'
  have hd34_fan1 : st.ctx.g (v3, v4) ∈ dartOfFan st.ctx.V ctx1.E := Or.inr hd34_1
  have hadd2 : ctx2.E = splitFanEdge st.ctx.V ctx1.E (st.ctx.g (v3, v4)).1 (st.ctx.g (v3, v4)).2 :=
    by
    change addDiag st.ctx.V ctx1.E (st.ctx.g (v3, v4)) = _
    rw [addDiag_of_mem hd34_1]; rfl
  have h3_fan2 : 3 < ((hypermapOfFanTl st.ctx.V ctx1.E ctx1.hfan).face (st.ctx.g (v3, v4))).ncard :=
    by
    have h := ctx_face_ncard_eq ctx1 hd34'
    change ((hypermapOfFanTl st.ctx.V ctx1.E ctx1.hfan).face (st.ctx.g (v3, v4))).ncard = _ at h
    rw [h]; exact h3_2
  have h4_fan2 : ((hypermapOfFanTl st.ctx.V ctx1.E ctx1.hfan).face (st.ctx.g (v3, v4))).ncard = 4 :=
    by
    have h := ctx_face_ncard_eq ctx1 hd34'
    change ((hypermapOfFanTl st.ctx.V ctx1.E ctx1.hfan).face (st.ctx.g (v3, v4))).ncard = _ at h
    rw [h]; exact h4_34'
  have hfaces2 := faces_addDiag (V := st.ctx.V) (E := ctx1.E) ctx1.hfan ctx1.hlpfan.2.1 hd34_fan1
    ctx2.hfan
  dsimp only at hfaces2
  change f ∈ (hypermapOfFanTl st.ctx.V (addDiag st.ctx.V ctx1.E (st.ctx.g (v3, v4)))
    ctx2.hfan).faceSet at hf
  rw [hfaces2] at hf
  have hsplit2 := fan_split_fan_face ctx1.hfan ctx1.hlpfan.2.1 hd34_fan1
  have hexpl2 := face_split_fan_face_explicit ctx1.hfan ctx1.hlpfan.2.1 hd34_fan1 hsplit2.1 h3_fan2
  have hσ34_g : sigmaFan 0 st.ctx.V ctx1.E (st.ctx.g (v3, v4)).1 (st.ctx.g (v3, v4)).2 = st.ctx.h v2
    := by
    rw [st.ctx.hgdec (v3, v4)]; exact hσ34_1
  rcases hf with rfl | rfl | ⟨hf1, hf1_ne⟩
  · -- Triangle 2 from Cut 2: `[v2, v3, v4]` at `g (v3, v4)` → `apex_flat`!
    have hcard : ((hypermapOfFanTl st.ctx.V ctx2.E ctx2.hfan).face (st.ctx.g (v3, v4))).ncard = 3 :=
      (face_ncard_congr_E' hadd2 ctx2.hfan hsplit2.1 (st.ctx.g (v3, v4))).trans hexpl2.2.2.1
    have hd34_2 : st.ctx.g (v3, v4) ∈ dart1OfFan st.ctx.V ctx2.E := by
      rw [hadd2]; exact dart1_subset_splitFanEdge _ _ hd34_1
    have htaum := dart3_tauVEF_eq_taum (V := st.ctx.V) (E := ctx2.E) ctx2.hfan ctx2.hlpfan.2.1 hsub
      ⟨mem_dartsTl hd34_2, hcard⟩
    change 0 ≤ tauVEFP2 st.ctx.V ctx2.E ((hypermapOfFanTl st.ctx.V ctx2.E ctx2.hfan).face (st.ctx.g
      (v3, v4)))
    rw [htaum]
    have hσ : sigmaFan 0 st.ctx.V ctx2.E (st.ctx.g (v3, v4)).1 (st.ctx.g (v3, v4)).2 = st.ctx.h v2
      := by
      have hs := sigmaFan_split_vw (V := st.ctx.V) (E := ctx1.E) ctx1.hfan ctx1.hlpfan.2.1 hd34_1
        h3_fan2
      rw [hadd2, hs, hσ34_g]
    obtain ⟨e1, e2, e3, e4, e5, e6⟩ := ys_eq_alt (V := st.ctx.V) (E := ctx2.E) ctx2.hfan hd34_2
    rw [e1, e2, e3, e4, e5, e6, hσ, st.ctx.hgdec (v3, v4),
      dist_comm (st.ctx.h v4) (st.ctx.h v2), dist_comm (st.ctx.h v3) (st.ctx.h v2)]
    exact taum_nonneg_of_apex_flat hlpineq hv3 hv4 hv2
      ⟨hd24_lo, hd24_hi⟩ ⟨lo23, b23⟩ ⟨lo34, b34⟩
  · -- Middle triangle from Cut 2: `[v0, v2, v4]` → `apex_A`!
    have hcard : ((hypermapOfFanTl st.ctx.V ctx2.E ctx2.hfan).face
        (sigmaFan 0 st.ctx.V ctx1.E (st.ctx.g (v3, v4)).1 (st.ctx.g (v3, v4)).2, (st.ctx.g (v3,
          v4)).2)).ncard = 3 := by
      have hc := hexpl2.2.2.2.1
      change ((hypermapOfFanTl st.ctx.V (splitFanEdge st.ctx.V ctx1.E (st.ctx.g (v3, v4)).1
        (st.ctx.g (v3, v4)).2) hsplit2.1).face
        (sigmaFan 0 st.ctx.V ctx1.E (st.ctx.g (v3, v4)).1 (st.ctx.g (v3, v4)).2, (st.ctx.g (v3,
          v4)).2)).ncard =
        ((hypermapOfFanTl st.ctx.V ctx1.E ctx1.hfan).face (st.ctx.g (v3, v4))).ncard - 1 at hc
      rw [h4_fan2] at hc
      exact (face_ncard_congr_E' hadd2 ctx2.hfan hsplit2.1 _).trans hc
    have hd24_2 : (sigmaFan 0 st.ctx.V ctx1.E (st.ctx.g (v3, v4)).1 (st.ctx.g (v3, v4)).2,
        (st.ctx.g (v3, v4)).2) ∈ dart1OfFan st.ctx.V ctx2.E := by
      rw [hadd2]; change ({_, _} : Set V3) ∈ splitFanEdge st.ctx.V ctx1.E _ _
      rw [Set.pair_comm]; exact Set.mem_insert _ _
    have htaum := dart3_tauVEF_eq_taum (V := st.ctx.V) (E := ctx2.E) ctx2.hfan ctx2.hlpfan.2.1 hsub
      ⟨mem_dartsTl hd24_2, hcard⟩
    change 0 ≤ tauVEFP2 st.ctx.V ctx2.E ((hypermapOfFanTl st.ctx.V ctx2.E ctx2.hfan).face
        (sigmaFan 0 st.ctx.V ctx1.E (st.ctx.g (v3, v4)).1 (st.ctx.g (v3, v4)).2, (st.ctx.g (v3,
          v4)).2))
    rw [htaum]
    have hσ : sigmaFan 0 st.ctx.V ctx2.E
        (sigmaFan 0 st.ctx.V ctx1.E (st.ctx.g (v3, v4)).1 (st.ctx.g (v3, v4)).2)
        (st.ctx.g (v3, v4)).2 = st.ctx.h v0 := by
      have hs := sigmaFan_split_w1w (V := st.ctx.V) (E := ctx1.E) ctx1.hfan ctx1.hlpfan.2.1 hd34_1
        h3_fan2
      rw [hadd2, hs, hσ34_g]
      change sigmaFan 0 st.ctx.V ctx1.E (st.ctx.h v2) (st.ctx.g (v3, v4)).1 = st.ctx.h v0
      rw [st.ctx.hgdec (v3, v4)]; exact hσ23_1
    obtain ⟨e1, e2, e3, e4, e5, e6⟩ := ys_eq_alt (V := st.ctx.V) (E := ctx2.E) ctx2.hfan hd24_2
    rw [e1, e2, e3, e4, e5, e6, hσ, hσ34_g, st.ctx.hgdec (v3, v4),
      dist_comm (st.ctx.h v2) (st.ctx.h v0)]
    exact taum_nonneg_of_apex_A hlpineq hv2 hv4 hv0
      ⟨lo40, b40⟩ ⟨hd02_lo, hd02_hi⟩ ⟨hd24_lo, hd24_hi⟩
  · -- Untouched face from `ctx1`: `tauVEF` preserved across Cut 2!
    change 0 ≤ tauVEFP2 st.ctx.V ctx2.E f
    have htau_eq := tau_split_fan_face_eq (V := st.ctx.V) (E := ctx1.E) ctx1.hfan ctx1.hlpfan.2.1
      hd34_fan1 hf1 hf1_ne
    rw [hadd2, htau_eq]
    exact lpTau_split5_first_cut st hlpineq h12 h5 h3_1 hprev12 hd34' hprev34' hprev23' h23_L1
      hv0 hv1 hv2 hd02_lo hd02_hi lo01 b01 lo12 b12 hf1 hf1_ne

/-! ## §4 100% Unconditional `TreeOKGeo.splitPentUncond` (closes ALL 50/50 pent splits!) -/

/-- **100% Unconditional Pent Split Combinator (`TreeOKGeo.splitPentUncond`)**:
Discharges ALL 11 children of ANY pentagon split node `⟨.pent, [v0, v1, v2, v3, v4]⟩`
with ZERO face-tau hypotheses (`PentTau1OK` & `PentTau2OK` eliminated completely)! -/
theorem TreeOKGeo.splitPentUncond (hlpineq : LpIneqs) (hmain : lpMainEstimate)
    {g : GraphData} {acc : LpGeoState → Prop}
    {v0 v1 v2 v3 v4 : ℕ} {cs : List LpCaseTree} (hlen : cs.length = 11)
    (h01 : (v0, v1) ∈ listOfDarts g.faces) (h12 : (v1, v2) ∈ listOfDarts g.faces)
    (h23 : (v2, v3) ∈ listOfDarts g.faces) (h34 : (v3, v4) ∈ listOfDarts g.faces)
    (h40 : (v4, v0) ∈ listOfDarts g.faces)
    (h5_0 : (findFaceDarts g.faces (v1, v2)).length = 5)
    (h5_1 : (findFaceDarts g.faces (v2, v3)).length = 5)
    (h5_2 : (findFaceDarts g.faces (v3, v4)).length = 5)
    (h5_3 : (findFaceDarts g.faces (v4, v0)).length = 5)
    (h5_4 : (findFaceDarts g.faces (v0, v1)).length = 5)
    (hp12 : prevEl (findFaceDarts g.faces (v1, v2)) (v1, v2) = (v0, v1))
    (hp01 : prevEl (findFaceDarts g.faces (v0, v1)) (v0, v1) = (v4, v0))
    (hp40 : prevEl (findFaceDarts g.faces (v4, v0)) (v4, v0) = (v3, v4))
    (hp34 : prevEl (findFaceDarts g.faces (v3, v4)) (v3, v4) = (v2, v3))
    (hp23 : prevEl (findFaceDarts g.faces (v2, v3)) (v2, v3) = (v1, v2))
    -- 5 double-cut intermediate 4-face darts & cycle checks (pure `by decide`!)
    (hd02 : (v3, v4) ∈ listOfDarts (u2splitFacesAt g.faces (v1, v2)))
    (h4_02 : (findFaceDarts (u2splitFacesAt g.faces (v1, v2)) (v3, v4)).length = 4)
    (hp02_a : prevEl (findFaceDarts (u2splitFacesAt g.faces (v1, v2)) (v3, v4)) (v3, v4) = (v2, v3))
    (hp02_b : prevEl (findFaceDarts (u2splitFacesAt g.faces (v1, v2)) (v2, v3)) (v2, v3) = (v0, v2))
    (hp02_c : prevEl (findFaceDarts (u2splitFacesAt g.faces (v1, v2)) (v0, v2)) (v0, v2) = (v4, v0))
    (hd13 : (v4, v0) ∈ listOfDarts (u2splitFacesAt g.faces (v2, v3)))
    (h4_13 : (findFaceDarts (u2splitFacesAt g.faces (v2, v3)) (v4, v0)).length = 4)
    (hp13_a : prevEl (findFaceDarts (u2splitFacesAt g.faces (v2, v3)) (v4, v0)) (v4, v0) = (v3, v4))
    (hp13_b : prevEl (findFaceDarts (u2splitFacesAt g.faces (v2, v3)) (v3, v4)) (v3, v4) = (v1, v3))
    (hp13_c : prevEl (findFaceDarts (u2splitFacesAt g.faces (v2, v3)) (v1, v3)) (v1, v3) = (v0, v1))
    (hd24 : (v0, v1) ∈ listOfDarts (u2splitFacesAt g.faces (v3, v4)))
    (h4_24 : (findFaceDarts (u2splitFacesAt g.faces (v3, v4)) (v0, v1)).length = 4)
    (hp24_a : prevEl (findFaceDarts (u2splitFacesAt g.faces (v3, v4)) (v0, v1)) (v0, v1) = (v4, v0))
    (hp24_b : prevEl (findFaceDarts (u2splitFacesAt g.faces (v3, v4)) (v4, v0)) (v4, v0) = (v2, v4))
    (hp24_c : prevEl (findFaceDarts (u2splitFacesAt g.faces (v3, v4)) (v2, v4)) (v2, v4) = (v1, v2))
    (hd30 : (v1, v2) ∈ listOfDarts (u2splitFacesAt g.faces (v4, v0)))
    (h4_30 : (findFaceDarts (u2splitFacesAt g.faces (v4, v0)) (v1, v2)).length = 4)
    (hp30_a : prevEl (findFaceDarts (u2splitFacesAt g.faces (v4, v0)) (v1, v2)) (v1, v2) = (v0, v1))
    (hp30_b : prevEl (findFaceDarts (u2splitFacesAt g.faces (v4, v0)) (v0, v1)) (v0, v1) = (v3, v0))
    (hp30_c : prevEl (findFaceDarts (u2splitFacesAt g.faces (v4, v0)) (v3, v0)) (v3, v0) = (v2, v3))
    (hd41 : (v2, v3) ∈ listOfDarts (u2splitFacesAt g.faces (v0, v1)))
    (h4_41 : (findFaceDarts (u2splitFacesAt g.faces (v0, v1)) (v2, v3)).length = 4)
    (hp41_a : prevEl (findFaceDarts (u2splitFacesAt g.faces (v0, v1)) (v2, v3)) (v2, v3) = (v1, v2))
    (hp41_b : prevEl (findFaceDarts (u2splitFacesAt g.faces (v0, v1)) (v1, v2)) (v1, v2) = (v4, v1))
    (hp41_c : prevEl (findFaceDarts (u2splitFacesAt g.faces (v0, v1)) (v4, v1)) (v4, v1) = (v3, v4))
    (hestd : ∀ st : LpGeoState, st.ctx.gdata = g → acc st →
      ({st.ctx.h v0, st.ctx.h v1} : Set V3) ∈ ESTD st.ctx.V ∧
      ({st.ctx.h v1, st.ctx.h v2} : Set V3) ∈ ESTD st.ctx.V ∧
      ({st.ctx.h v2, st.ctx.h v3} : Set V3) ∈ ESTD st.ctx.V ∧
      ({st.ctx.h v3, st.ctx.h v4} : Set V3) ∈ ESTD st.ctx.V ∧
      ({st.ctx.h v4, st.ctx.h v0} : Set V3) ∈ ESTD st.ctx.V)
    (hkids : ∀ (i : Nat) (h : i < cs.length),
      TreeOKGeo faceSplitStep cgU2 (cgU2 (pentSplitNode v0 v1 v2 v3 v4) i g)
        (fun st' => ∃ st, st.ctx.gdata = g ∧ acc st ∧ faceSplitStep (pentSplitNode v0 v1 v2 v3 v4) i
          st st')
        (cs.get ⟨i, h⟩)) :
    TreeOKGeo faceSplitStep cgU2 g acc (.split (pentSplitNode v0 v1 v2 v3 v4) cs) := by
  refine TreeOKGeo.splitPent hlen
    h12 (by omega) h23 (by omega) h34 (by omega) h40 (by omega) h01 (by omega)
    hd02 (by omega) hd13 (by omega) hd24 (by omega) hd30 (by omega) hd41 (by omega)
    ?_ ?_ hkids
  · intro st hgd hA
    have hL : st.ctx.L = g.faces := congrArg GraphData.faces hgd
    obtain ⟨e01, e12, e23, e34, e40⟩ := hestd st hgd hA
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro ha0 ha2 ha3
      exact lpTau_split5_one_diag_ctx st hlpineq hmain
        (hL ▸ h01) (hL ▸ h12) (hL ▸ h23) (hL ▸ h34) (hL ▸ h40) (hL ▸ h5_0)
        (hL ▸ hp12) (hL ▸ hp01) (hL ▸ hp40) (hL ▸ hp34) (hL ▸ hp23)
        e01 e12 e23 e34 e40 ha0 ha2 ha3
    · intro ha1 ha3 ha4
      exact lpTau_split5_one_diag_ctx st hlpineq hmain
        (hL ▸ h12) (hL ▸ h23) (hL ▸ h34) (hL ▸ h40) (hL ▸ h01) (hL ▸ h5_1)
        (hL ▸ hp23) (hL ▸ hp12) (hL ▸ hp01) (hL ▸ hp40) (hL ▸ hp34)
        e12 e23 e34 e40 e01 ha1 ha3 ha4
    · intro ha2 ha4 ha0
      exact lpTau_split5_one_diag_ctx st hlpineq hmain
        (hL ▸ h23) (hL ▸ h34) (hL ▸ h40) (hL ▸ h01) (hL ▸ h12) (hL ▸ h5_2)
        (hL ▸ hp34) (hL ▸ hp23) (hL ▸ hp12) (hL ▸ hp01) (hL ▸ hp40)
        e23 e34 e40 e01 e12 ha2 ha4 ha0
    · intro ha3 ha0 ha1
      exact lpTau_split5_one_diag_ctx st hlpineq hmain
        (hL ▸ h34) (hL ▸ h40) (hL ▸ h01) (hL ▸ h12) (hL ▸ h23) (hL ▸ h5_3)
        (hL ▸ hp40) (hL ▸ hp34) (hL ▸ hp23) (hL ▸ hp12) (hL ▸ hp01)
        e34 e40 e01 e12 e23 ha3 ha0 ha1
    · intro ha4 ha1 ha2
      exact lpTau_split5_one_diag_ctx st hlpineq hmain
        (hL ▸ h40) (hL ▸ h01) (hL ▸ h12) (hL ▸ h23) (hL ▸ h34) (hL ▸ h5_4)
        (hL ▸ hp01) (hL ▸ hp40) (hL ▸ hp34) (hL ▸ hp23) (hL ▸ hp12)
        e40 e01 e12 e23 e34 ha4 ha1 ha2
  · intro st hgd hA
    have hL : st.ctx.L = g.faces := congrArg GraphData.faces hgd
    obtain ⟨e01, e12, e23, e34, e40⟩ := hestd st hgd hA
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro ha0 ha2
      exact lpTau_split5_two_diags_ctx st hlpineq
        (hL ▸ h01) (hL ▸ h12) (hL ▸ h23) (hL ▸ h34) (hL ▸ h40) (hL ▸ h5_0)
        (hL ▸ hp12) (hL ▸ hp01) (hL ▸ hp40) (hL ▸ hp34) (hL ▸ hp23)
        (hL ▸ hd02) (hL ▸ h4_02) (hL ▸ hp02_a) (hL ▸ hp02_b) (hL ▸ hp02_c)
        e01 e12 e23 e34 e40 ha0 ha2
    · intro ha1 ha3
      exact lpTau_split5_two_diags_ctx st hlpineq
        (hL ▸ h12) (hL ▸ h23) (hL ▸ h34) (hL ▸ h40) (hL ▸ h01) (hL ▸ h5_1)
        (hL ▸ hp23) (hL ▸ hp12) (hL ▸ hp01) (hL ▸ hp40) (hL ▸ hp34)
        (hL ▸ hd13) (hL ▸ h4_13) (hL ▸ hp13_a) (hL ▸ hp13_b) (hL ▸ hp13_c)
        e12 e23 e34 e40 e01 ha1 ha3
    · intro ha2 ha4
      exact lpTau_split5_two_diags_ctx st hlpineq
        (hL ▸ h23) (hL ▸ h34) (hL ▸ h40) (hL ▸ h01) (hL ▸ h12) (hL ▸ h5_2)
        (hL ▸ hp34) (hL ▸ hp23) (hL ▸ hp12) (hL ▸ hp01) (hL ▸ hp40)
        (hL ▸ hd24) (hL ▸ h4_24) (hL ▸ hp24_a) (hL ▸ hp24_b) (hL ▸ hp24_c)
        e23 e34 e40 e01 e12 ha2 ha4
    · intro ha3 ha0
      exact lpTau_split5_two_diags_ctx st hlpineq
        (hL ▸ h34) (hL ▸ h40) (hL ▸ h01) (hL ▸ h12) (hL ▸ h23) (hL ▸ h5_3)
        (hL ▸ hp40) (hL ▸ hp34) (hL ▸ hp23) (hL ▸ hp12) (hL ▸ hp01)
        (hL ▸ hd30) (hL ▸ h4_30) (hL ▸ hp30_a) (hL ▸ hp30_b) (hL ▸ hp30_c)
        e34 e40 e01 e12 e23 ha3 ha0
    · intro ha4 ha1
      exact lpTau_split5_two_diags_ctx st hlpineq
        (hL ▸ h40) (hL ▸ h01) (hL ▸ h12) (hL ▸ h23) (hL ▸ h34) (hL ▸ h5_4)
        (hL ▸ hp01) (hL ▸ hp40) (hL ▸ hp34) (hL ▸ hp23) (hL ▸ hp12)
        (hL ▸ hd41) (hL ▸ h4_41) (hL ▸ hp41_a) (hL ▸ hp41_b) (hL ▸ hp41_c)
        e40 e01 e12 e23 e34 ha4 ha1

end Kepler.Text.LP.GeoCore.SplitTauPent
