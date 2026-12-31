/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.SurfaceTrimH

/-! ## 21. `Trimmed` for actual maps -/

@[expose] public section

open Set Filter Topology Complex Metric Function MeasureTheory ENNReal
open scoped Real

noncomputable section
namespace MLC.Surf
open Funnel (S isOpen_S S_mono)
open SegData (Pre)

section
variable {F : ℂ → ℂ} {x₀ : ℂ} {p : ℕ} {K : ZMod p → Set ℂ}
variable [NeZero p] {R : Frame F x₀ K (8 * p)} {U : Set ℂ} {h : ZMod p → ℝ}
  {P : ZMod p → ℂ → ℂ} {lw : ZMod p → ℝ} {Cerr : ℝ} {D : Canon U K lw Cerr}

lemma meas_dom_U {n : ℕ} (hU : IsOpen U) (R : Frame F x₀ K n) (D : Canon U K lw Cerr) :
    MeasurableSet
      {z : (Fin D.m × ℝ) × ℝ |
        z.1 ∈ Lv D.XH ∧ z.2 ∈ Ioo (0 : ℝ) 1 ∧ F^[n] (lp D.qh z) ∈ U} :=
  by
  have h1 : MeasurableSet (Lv D.XH ×ˢ Ioo (0 : ℝ) 1) := meas_Lv.prod measurableSet_Ioo
  have h2 :=
    (continuousOn_iff_continuous_domRestrict.1 (cont_lp (D := D))).measurable
      ((hU.preimage (R.dbl.cont.iterate n)).measurableSet)
  have h3 := h1.subtype_image h2
  convert h3 using 1
  ext z; constructor
  · rintro ⟨h4, h5, h6⟩; exact ⟨⟨z, h4, h5⟩, h6, rfl⟩
  · rintro ⟨⟨w, h4, h5⟩, h6, rfl⟩; exact ⟨h4, h5, h6⟩

/-- **`Trimmed` from the geometric data of the segments.** Every field is proved. -/
def SegData.trimmed {hn : ((8 * p : ℕ) : ZMod p) = 0} {E : D.Quads h P} {t₀ η t : ℝ}
    (Z : SegData R hn E t₀ η t) (T : Strips R U h P) (H : Fine R hn U h P t₀ η t)
    (Tu : Tuned E t₀ η) (hF : ContDiff ℝ (⊤ : ℕ∞) F)
    (hdet : ∀ w ∈ F^[8 * p] ⁻¹' U, 0 ≤ (fderiv ℝ F^[8 * p] w).det) : Trimmed R D
    where
  L := Z.L
  meas_L := Z.meas_L
  L_sub := Z.L_sub
  mass := Z.mass
  T := {z | z.1 ∈ Lv D.XH ∧ z.2 ∈ Ioo (0 : ℝ) 1 ∧ F^[8 * p] (lp D.qh z) ∈ U}
  meas_T := meas_dom_U T.hU R D
  T_sub := fun _ hz => hz
  Seg := R.Disk × Option (Set ℂ)
  sSrc := Prod.fst
  sTgt := Z.sTgt
  proj := Z.proj
  proj_src := fun _ _ h1 => Z.proj_src h1
  proj_tgt := fun _ _ h1 => Z.proj_tgt T H h1
  lift_card := Z.lift_card
  start := fun ℓ => D.hs ℓ.val.1
  slen := fun ℓ => Z.N ℓ
  slen_pos := fun ℓ => Z.N_pos ℓ ℓ.property
  seg := fun ℓ i => Z.cls ℓ i
  seg_start := fun ℓ => Z.src_zero ℓ.property
  chain := fun ℓ i hi => (Z.sTgt_cls T H ℓ.property (by omega)).trans (Z.tgt_src ℓ ℓ.property i hi)
  trim := fun ℓ i h1 hi j => Z.src_ne ℓ.property hi h1 j
  ends := fun ℓ Y h1 =>
    Z.tgt_last ℓ.property
      (by
        have := Z.N_pos ℓ ℓ.property
        rwa [Z.sTgt_cls T H ℓ.property (by omega)] at h1)
  piece := fun ℓ i => if i < Z.N ℓ then Ioo (Z.c ℓ i) (Z.d ℓ i) else ∅
  piece_meas := fun ℓ i => by split_ifs <;> measurability
  piece_sub := fun ℓ i => by
    split_ifs with hi
    · intro y hy
      have h1 := Z.le_c ℓ ℓ.property i hi
      have h2 := Z.d_le ℓ ℓ.property i hi
      have h3 := Z.trim ℓ ℓ.property
      have h4 : y ∈ Ioo 0 (Z.b ℓ) := ⟨by linarith [h3.a_pos, hy.1], by linarith [hy.2]⟩
      exact ⟨Z.L_sub ℓ.property, ⟨h4.1, h4.2.trans h3.b_lt⟩, h3.dom y h4⟩
    · exact empty_subset _
  piece_disj := by
    -- the segments are in order
    have key : ∀ ℓ ∈ Z.L, ∀ i j, i < j → j < Z.N ℓ → Z.d ℓ i ≤ Z.c ℓ j :=
      fun ℓ hℓ i j hij hj => by
      induction j, hij using Nat.le_induction with
      | base => exact Z.d_le_c ℓ hℓ i hj
      | succ j hij ih =>
        have h1 := ih (by omega)
        linarith [Z.c_lt_d ℓ hℓ j (by omega), Z.d_le_c ℓ hℓ j hj]
    intro ℓ i j hi hj hij
    simp only [hi, hj, ite_true]
    rcases lt_or_gt_of_ne hij with h1 | h1
    · exact disjoint_left.2 fun y hy hy' => by linarith [key ℓ ℓ.property i j h1 hj, hy.2, hy'.1]
    · exact disjoint_left.2 fun y hy hy' => by linarith [key ℓ ℓ.property j i h1 hi, hy.1, hy'.2]
  end_metric := fun Y A hA =>
    by
    obtain ⟨ρ, h1, h2, h3⟩ := Z.end_metric T H hF hdet Tu Y A hA
    refine ⟨ρ, h1, h2, fun ℓ i hi hY h4 => ?_⟩
    simp only [hi, ite_true]
    exact h3 ℓ ℓ.property i hi hY h4
  test_metric := fun s α hs =>
    by
    obtain ⟨ρ, h1, h2, h3⟩ := Z.test_metric T H hF hdet Tu hs
    refine ⟨ρ, h1, h2, fun ℓ i hi hY => ?_⟩
    simp only [hi, ite_true]
    exact h3 ℓ ℓ.property i hi hY

end

lemma iter_sub {F : ℂ → ℂ} {U : Set ℂ} (h1 : F ⁻¹' U ⊆ U) (n : ℕ) : F^[n] ⁻¹' U ⊆ U := by
  induction n with
  | zero => exact fun _ h => h
  | succ n ih => intro z hz; exact h1 (ih (by rwa [mem_preimage, iterate_succ_apply] at hz))

variable {p : ℕ} [NeZero p]

end MLC.Surf
