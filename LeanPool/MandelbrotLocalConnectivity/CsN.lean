/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.CsM
public import LeanPool.MandelbrotLocalConnectivity.CtO

/-!
# `Ct.Cover` for the escaping leaves

After section 40 of `MLC/SurfaceCoverX.lean`. **`coverOf`**: the structure `Ct.Cover` for the
instance `EscData.base`, with the bound `Tb N T₀` for the numbers of classes, which depends on `N`
only.
What it takes from the measure theory of the lifted leaves are the hypotheses `hlong`, `hut`,
`hco`, `hlab`, `hter`.
-/

@[expose] public section

open Set Filter Topology Function MeasureTheory
open scoped ENNReal Finset

noncomputable section
namespace MLC.Ct
open Funnel (S isOpen_S S_mono)
open MLC.Surf MLC.Tw MLC.SCov
open Walks (vis met hit)

variable {F : ℕ → ℂ → ℂ} {x₀ : ℕ → ℂ} {p : ℕ} {K : ℕ → ZMod p → Set ℂ} {n : ℕ} [NeZero p]
  {R : FrameS F x₀ K n} (o : R.Sheet) {U : Set ℂ} {h : ZMod p → ℝ} {P : ZMod p → ℂ → ℂ}
  {lw : ZMod p → ℝ} {Ce : ℝ} {D : Canon U (K 0) lw Ce} {E : D.Quads h P} {φ : ℂ → ℂ}
  {V : Set ℂ} {Γ : Lifts D φ V (K n)} {hn : (n : ZMod p) = 0} {t₀ η t : ℝ}
  (T : StripsS R U h P) (H : FineS R U h P t₀ η t) (hRU : ∀ i, R.W i ⊆ U)
  (hV : V = ft F 0 n ⁻¹' U) (Z : EscData R hn h P Γ t₀ η t) (Tu : Tuned E t₀ η) {N : ℕ}
  (hN : n = N * p) (hF : DifferentiableOn ℂ (ft F 0 n) V) {w Wout : ℝ} (hw : 0 < w)
  (h1 : ∀ i, lw i ≤ 1 * w) (hv : ∑ a, D.XV a ≤ Wout)
  {pos : Fin (R.mdeg o) × (Z.L × ℝ) → R.Sg o} (hmp : Measurable pos)
  (hpos : ∀ ℓ, LiftsS o Z ℓ fun i y => pos (i, ℓ, y))

local notation "𝐁" => Z.base T H Tu hN hV hF hw h1 hv
local notation "𝐘" => geo o T H hRU
local notation "𝐍" => mid o T H hRU Z.toCoversS
local notation "𝐒" => sys T H hRU hV hpos
local notation "𝐅" => folS o Z T.hU hV hF hmp hpos

attribute [local instance] FrameS.instMulActionSg FrameS.instMulActionIsl

/--
**`Ct.Cover` for the escaping leaves of a tower**, from the measurability and the test metrics.
-/
def coverOf {T₀ : ℕ → ℕ → ℕ → ℕ} (hT : CountFor T₀)
    (hlong :
      ∀ {m : ℕ} {a : ℕ → ℝ} {ℓ : Z.L × Fin (R.mdeg o)},
        ℓ.1 ∈ (𝐁).Long m a → ∀ j ≤ m, (𝐒).Hits ℓ j)
    (hut :
      ∀ α : Fin D.m × Bool,
        ∃ ρ : ℂ → ℝ≥0∞,
          Measurable ρ ∧
            ∫⁻ y in U, ρ y ^ 2 ≤ ENNReal.ofReal (D.XH α.1 + 3) ∧
              ∀ (ℓ : Z.L × Fin (R.mdeg o)) i,
                i < Z.N ℓ.1 →
                  Z.proj E t (Z.cls ℓ.1 i) = some α →
                    1 ≤ ((𝐅).flow zero_le_one).len (ρ ∘ R.GS o) ℓ (Z.piece ℓ.1 i))
    (hco : Measurable ((𝐒).coord (𝐘).rim))
    (hlab :
      ∀ (m : ℕ) (a : ℕ → ℝ) (I₀ : Option (R.Isl o)) (h' : Fin m → Option (R.Isl o))
        (c c' : Fin m → Set (Z.L × Fin (R.mdeg o))),
        MeasurableSet
          {ℓ : Z.L × Fin (R.mdeg o) |
            ℓ.1 ∈ (𝐁).Long m a ∧
              vv T H hRU hV hpos ℓ 0 = I₀ ∧
                ∀ j : Fin m,
                  vv T H hRU hV hpos ℓ (hit (vv T H hRU hV hpos ℓ) (j + 1)) = h' j ∧
                    (𝐒).pcls (𝐘).rim (j + 1) ℓ = c j ∧ (𝐒).lcls (𝐘).rim (j + 1) ℓ = c' j})
    (hter :
      ∀ (m : ℕ) (a : ℕ → ℝ) k,
        1 ≤ k →
          k ≤ m →
            MeasurableSet
              {z : (Z.L × Fin (R.mdeg o)) × ℝ |
                z.1.1 ∈ (𝐁).Long m a ∧
                  z.2 ∈ Z.piece z.1.1 (hit (vv T H hRU hV hpos z.1) k - 1)}) :
    Cover (𝐁) (Tb N T₀) where
  x₀ := o
  e := R.mdeg o
  e_eq := R.mdeg_eq o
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
  uTgt_down := tgt_sdown o T H hRU Z.toCoversS
  lift_card_up := lift_card_up o T H hRU Z.toCoversS E
  useg := useg T H hRU hV hpos
  useg_down ℓ _ hi := useg_down T H hRU hV hpos ℓ hi
  uchain ℓ _ hi := uchain T H hRU hV hpos ℓ hi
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
  uflow := (𝐅).flow zero_le_one
  udom := (𝐒).dom
  piece_udom := fun (ℓ : Z.L × Fin (R.mdeg o)) i hi =>
    by
    rw [show (𝐁).piece ℓ.1 i = Ioo (Z.c ℓ.1 i) (Z.d ℓ.1 i) from
        ite_eq_left (show i < Z.N ℓ.1 from hi)]
    exact Ioo_subset_Ico_self.trans (Z.piece_sub ℓ.1.property hi)
  uinj := (𝐅).inj
  utest := hut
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
  Cls := Set (Z.L × Fin (R.mdeg o))
  pcls := (𝐒).pcls (𝐘).rim
  lcls := (𝐒).lcls (𝐘).rim
  coord := (𝐒).coord (𝐘).rim
  coord_meas := hco
  coord_inj m a ℓ ℓ' h3 h4 hm _ h5 h6 := (𝐒).coord_inj (hlong h3 1 hm) (hlong h4 1 hm) h5 h6
  meas_label := hlab
  meas_term := hter
  topo m a I₀ h' Q Vs Ed Dg h3 h4 j h5
    h6 :=
    topo T H hRU hV hpos hT hN I₀ h' Q Vs Ed Dg h3
      (fun ℓ hℓ => ⟨hlong (h4 ℓ hℓ).1, (h4 ℓ hℓ).2⟩) h5 h6
  crossing m a k γ f g₁ g₂ f' g₁' g₂' h3 h4 h5 _ h6 h7 c1 c2 c1' c2' h8
    h9 :=
    crossing T H hRU hV hpos γ h3 h4 (fun g hg => hlong (h5 g hg) k h4)
      (fun g hg j a1 a2 => ((h6 g hg f rfl).2 j a1 a2).2)
      (fun g hg j a1 a2 => ((h7 g hg f' rfl).2 j a1 a2).2) c1 c2 c1' c2' h8 h9

end MLC.Ct
