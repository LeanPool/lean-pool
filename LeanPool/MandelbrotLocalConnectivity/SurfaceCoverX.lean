/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.SurfaceCoverW
public import LeanPool.MandelbrotLocalConnectivity.SurfaceCoverR
public import LeanPool.MandelbrotLocalConnectivity.SurfaceCoverS

/-! ## 40. The structure `Walks.Cover` for actual maps -/

@[expose] public section

open Set Filter Topology Function MeasureTheory
open scoped ENNReal Finset

noncomputable section
namespace MLC.SCov
open Funnel (S isOpen_S S_mono)
open Surf
open Walks (vis met hit mem_met met_mono hit_le hit_new hit_pos lt_of_lt_hit le_card_hit Trace)

variable {F : ℂ → ℂ} {x₀ : ℂ} {p : ℕ} {K : ZMod p → Set ℂ} [NeZero p]
  {R : Frame F x₀ K (8 * p)} (o : R.Sheet) {U : Set ℂ} {h : ZMod p → ℝ} {P : ZMod p → ℂ → ℂ}
  {lw : ZMod p → ℝ} {Cerr : ℝ} {D : Canon U K lw Cerr} {hn : ((8 * p : ℕ) : ZMod p) = 0}
  {E : D.Quads h P} {t₀ η t : ℝ} (T : Strips R U h P) (H : Fine R hn U h P t₀ η t)
  (hRU : ∀ i, R.W i ⊆ U) (Z : SegData R hn E t₀ η t) (Tu : Tuned E t₀ η)
  (hF : ContDiff ℝ (⊤ : ℕ∞) F) (hloc : ∀ z ≠ x₀, (fderiv ℝ F z).det ≠ 0)
  (hdet : ∀ w ∈ F^[8 * p] ⁻¹' U, 0 ≤ (fderiv ℝ F^[8 * p] w).det) {κ w Wout : ℝ}
  (hd : Height.DilLE F U (8 * p) κ) (hκ : 1 ≤ κ) (hκ' : κ ≤ 1.05) (hw : 0 < w)
  (h1 : ∀ i, lw i ≤ κ * w) (h2 : ∀ i, w / (2 * κ) ≤ lw i) (hv : ∑ a, D.XV a ≤ Wout)
  {pos : Fin (R.deg o) × (Z.L × ℝ) → R.Sg o} (hmp : Measurable pos)
  (hpos : ∀ ℓ, IsLifts o Z ℓ fun i y => pos (i, ℓ, y))

local notation "𝐁" => Bs T H Z Tu hF hdet hd hκ hκ' hw h1 h2 hv
local notation "𝐘" => geo o hn T H hRU
local notation "𝐍" => mid o hn T H hRU (SegData.toCovers Z)
local notation "𝐒" => sys T H hRU hpos
local notation "𝐅" => fol o T Z hmp hpos hF hloc hdet (hd _ le_rfl)

attribute [local instance] Frame.instMulActionSg Frame.instMulActionIsl

lemma piece_eq (ℓ : Z.L) {i : ℕ} (hi : i < Z.N ℓ) :
    (𝐁).piece ℓ i = Ioo (Z.c ℓ i) (Z.d ℓ i) :=
  ite_eq_left hi

/-- **`Walks.Cover` for an actual planar pair.** -/
def cover (hR : RectFact) {T₀ : ℕ → ℕ → ℕ → ℕ} (hT : CountFor T₀) (hP : PunctFact) :
    Walks.Cover (𝐁) (Tc T₀) where
  x₀ := o
  e := R.deg o
  e_eq := R.deg_eq o
  Isl := R.Isl o
  isl := R.isl o
  isl_eq := R.isl_eq o
  isl_surj := R.isl_surj o
  actIsl := R.instMulActionIsl o
  smul_isl := R.smul_isl o
  down := R.down o
  down_isl := R.down_isl o
  USeg := USeg (𝐘).arch
  actUSeg := (act o T H hRU).useg
  rev := USeg.rev
  smul_rev := (act o T H hRU).smul_rev
  uSrc := USeg.src
  uTgt := USeg.tgt
  sdown := (𝐍).sdown
  uSrc_down s := ((𝐍).sdown_fst s).symm
  uTgt_down := tgt_sdown o T H hRU Z
  lift_card_up := lift_card_up o T H hRU Z
  useg := useg T H hRU hpos
  useg_down ℓ _ hi := useg_down T H hRU hpos ℓ hi
  uchain ℓ _ hi := uchain T H hRU hpos ℓ hi
  borelLeaf := Z.meas_L.standardBorel
  Sg := R.Sg o
  actSg := R.instMulActionSg o
  smul_meas σ := (R.cont_smul o σ).measurable
  AS := R.AS o (volume.restrict U)
  Us := ℂ
  AU := volume.restrict U
  G := R.GS o
  G_meas := (R.cont_GS o).measurable
  G_smul := R.GS_smul o
  G_trans := R.GS_trans o
  area_eq := R.AS_eq o _
  uflow := (𝐅).flow (zero_le_one.trans hκ)
  udom := (𝐒).dom
  piece_udom ℓ i
    hi := by
    exact
      (piece_eq T H Z Tu hF hdet hd hκ hκ' hw h1 h2 hv ℓ.1 hi).trans_subset (piece_dom Z hi)
  uinj := (𝐅).inj
  utest
    α :=
    by
    obtain ⟨ρ, r1, r2, r3⟩ :=
      utest o T H Z hmp hpos hF hloc hdet (hd _ le_rfl) Tu (zero_le_one.trans hκ) α
    refine ⟨ρ, r1, r2, fun ℓ i hi e => ?_⟩
    exact
      (r3 ℓ i hi e).trans_eq
        (congrArg _ (piece_eq T H Z Tu hF hdet hd hκ hκ' hw h1 h2 hv ℓ.1 hi).symm)
  grad := (𝐅).grad
  grad_meas _ h := (𝐅).grad_meas h
  grad_energy _ h := (𝐅).grad_energy h
  coarea L L' hL hL'
    γ :=
    by
    refine
      le_trans (measure_mono ?_)
        ((𝐅).coarea (R.cont_smul o γ⁻¹) (fun x => R.GS_smul o γ⁻¹ x) hL hL')
    rintro z ⟨h3, h4, y, hy, y', hy', e⟩
    exact ⟨h3, h4, y, y', hy, hy', inv_smul_eq_iff.2 e⟩
  Cls := Set (Z.L × Fin (R.deg o))
  pcls := (𝐒).pcls (𝐘).rim
  lcls := (𝐒).lcls (𝐘).rim
  coord := (𝐒).coord (𝐘).rim
  coord_meas := coord_measurable T H hRU hmp hpos
  coord_inj m a ℓ ℓ' h3 h4 hm _ h5
    h6 :=
    (𝐒).coord_inj (long_hits T H hRU Tu hF hdet hd hκ hκ' hw h1 h2 hv hpos h3 hm)
      (long_hits T H hRU Tu hF hdet hd hκ hκ' hw h1 h2 hv hpos h4 hm) h5 h6
  meas_label m a I₀ h' c
    c' := meas_label T H hRU Tu hF hdet hd hκ hκ' hw h1 h2 hv hmp hpos hR I₀ h' c c'
  meas_term m a k h3 h4 := meas_term T H hRU Tu hF hdet hd hκ hκ' hw h1 h2 hv hmp hpos h3 h4
  topo m a I₀ h' Q V Ed Dg h3 h4 j h5
    h6 :=
    topo T H hRU Tu hF hdet hd hκ hκ' hw h1 h2 hv hpos hT hP I₀ h' Q V Ed Dg h3 h4 h5 h6
  crossing m a k γ f g₁ g₂ f' g₁' g₂' h3 h4 h5 _ h6 h7 c1 c2 c1' c2' h8
    h9 :=
    crossing T H hRU Tu hF hdet hd hκ hκ' hw h1 h2 hv hpos hR γ h3 h4 h5
      (fun g hg j a1 a2 => ((h6 g hg f rfl).2 j a1 a2).2)
      (fun g hg j a1 a2 => ((h7 g hg f' rfl).2 j a1 a2).2) c1 c2 c1' c2' h8 h9

/--
**All data of `Walks.Cover` exist for actual planar pairs** ([Jas26a, Sections 3.2–3.5]), with
bounds `Tc` that are fixed before the pair.

`hR`, `hA`, `hB`, `hP`: ACCEPTED, see their definitions; they are textbook topology of surfaces
and coverings, without dynamics. No NEW hypothesis. `hRU` and `hloc` are properties of the pair:
the disks
of the frame can be taken in `U` (`exists_frame`), and `F` has no critical point but `x₀`
(`Height.PlanarPair.loc`).
-/
theorem exists_cover_of (hR : RectFact) (hN : ∃ T₀ : ℕ → ℕ → ℕ → ℕ, CountFor T₀)
    (hP : PunctFact) :
    ∃ Tc : ℕ → ℕ → ℕ → ℕ,
      ∀ {F : ℂ → ℂ} {x₀ : ℂ} {p : ℕ} {K : ZMod p → Set ℂ} [NeZero p]
        {R : Frame F x₀ K (8 * p)} {U : Set ℂ} {h : ZMod p → ℝ} {P : ZMod p → ℂ → ℂ}
        {lw : ZMod p → ℝ} {Cerr : ℝ} {D : Canon U K lw Cerr}
        {hn : ((8 * p : ℕ) : ZMod p) = 0} {E : D.Quads h P} {t₀ η t : ℝ}
        (Z : SegData R hn E t₀ η t) (T : Strips R U h P) (H : Fine R hn U h P t₀ η t)
        (Tu : Tuned E t₀ η) (_ : ∀ i, R.W i ⊆ U) (hF : ContDiff ℝ (⊤ : ℕ∞) F)
        (_ : ∀ z ≠ x₀, (fderiv ℝ F z).det ≠ 0)
        (hdet : ∀ w ∈ F^[8 * p] ⁻¹' U, 0 ≤ (fderiv ℝ F^[8 * p] w).det) {κ w Wout : ℝ}
        (hd : Height.DilLE F U (8 * p) κ) (hκ : 1 ≤ κ) (hκ' : κ ≤ 1.05) (hw : 0 < w)
        (h1 : ∀ i, lw i ≤ κ * w) (h2 : ∀ i, w / (2 * κ) ≤ lw i) (hv : ∑ a, D.XV a ≤ Wout),
        Nonempty
          (Walks.Cover ((Z.trimmed T H Tu hF hdet).base hF hd hκ hκ' hw h1 h2 hv) Tc) :=
  by
  obtain ⟨T₀, hT⟩ := hN
  refine
    ⟨Tc T₀,
      fun {F x₀ p K} _ {R U h P lw Cerr D hn E t₀ η t} Z T H Tu hRU hF hloc hdet {κ w Wout}
        hd hκ hκ' hw h1 h2 hv =>
      ?_⟩
  obtain ⟨o, -⟩ := R.dk_surj (R.prim hn 0)
  obtain ⟨pos, hmp, hpos⟩ := exists_lifts o Z
  exact ⟨cover o T H hRU Z Tu hF hloc hdet hd hκ hκ' hw h1 h2 hv hmp hpos hR hT hP⟩

end MLC.SCov
