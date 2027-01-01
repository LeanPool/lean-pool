/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.CtR
public import LeanPool.MandelbrotLocalConnectivity.CtS

/-!
# Existence of `EscData`

**`exists_escData`**: the segments of the escaping lifts exist, for every frame with annular
covers and all lifts `Γ` into `V = (F 0 ∘ ⋯ ∘ F (n-1))⁻¹(U)`; no hypothesis on the leaves. `Γ.Esc`
minus the finitely many
leaves through critical values is kept. `a ℓ` is the last visit to a closed primary disk
(`exists_last`), measurable by `Lifts.meas_last`; the segments come from `exists_walkS`.
**`Plane.escData`**: the case of a tower: from the tower, its diagram and quadrilaterals, with the
escaping leaves equal to the leaves that are not `Full`.
-/

@[expose] public section

open Set Filter Topology Complex Metric Function MeasureTheory
open scoped Real

noncomputable section
namespace MLC.Ct
open MLC.Surf MLC.Tw
open Funnel (S isOpen_S S_mono)

section
variable {F : ℕ → ℂ → ℂ} {x₀ : ℕ → ℂ} {p : ℕ} {K : ℕ → ZMod p → Set ℂ} {n : ℕ} [NeZero p]
  {R : FrameS F x₀ K n} {U : Set ℂ} {h : ZMod p → ℝ} {P : ZMod p → ℂ → ℂ}
variable {lw : ZMod p → ℝ} {Ce : ℝ} {D : Canon U (K 0) lw Ce} {φ : ℂ → ℂ} {V : Set ℂ}

/-- the closed primary disks -/
def PRS (R : FrameS F x₀ K n) (hn : (n : ZMod p) = 0) (P : ZMod p → ℂ → ℂ) (t : ℝ) :
    Set ℂ :=
  ⋃ j, {z | InDiskS R P t (R.prim hn j) z}

variable (T : StripsS R U h P) (hn : (n : ZMod p) = 0) {t₀ η t : ℝ} (H : FineS R U h P t₀ η t)
include T H

lemma closed_PRS : IsClosed (PRS R hn P t) :=
  isClosed_iUnion_of_finite fun j =>
    StripsS.closed_part (R.prim hn j)
      (T.compact_Vc H.thin H.pos (by linarith [H.le_η, H.η_le, H.pos]) j)
      ((H.Vc_sub j).trans inter_subset_left)

/-- **The last visit of an escaping leaf to a primary disk.** -/
theorem exists_last (hV : V = ft F 0 n ⁻¹' U) (Γ : Lifts D φ V (K n)) {ℓ : Fin D.m × ℝ}
    (hℓ : ℓ ∈ Γ.Esc) : IsGreatest (Γ.Vs (PRS R hn P t) ℓ) (sSup (Γ.Vs (PRS R hn P t) ℓ)) :=
  by
  suffices h : ∃ m, IsGreatest (Γ.Vs (PRS R hn P t) ℓ) m by obtain ⟨m, hm⟩ := h; rwa [hm.csSup_eq]
  have hc :=
    Γ.cont_leaf
      hℓ.1
        -- the lift starts in the primary disk at its start
  set i := D.hs ℓ.1
  have hO : IsOpen ((R.prim hn i).val.2 ∩ ft F 0 n ⁻¹' Vt (K 0) P t i) :=
    (disk_open _).inter
      (((T.cov i).collar.nhd t H.pos
            (by linarith [H.thin.lt i, H.le_η, H.η_le, H.pos])).preimage
        (ft_cont' R.dbl 0 n))
  have hKO : K n i ⊆ (R.prim hn i).val.2 ∩ ft F 0 n ⁻¹' Vt (K 0) P t i := fun z hz =>
    ⟨R.prim_sub hn i hz, .inl (by have := R.cyc.maps_ft n hz; rwa [hn, add_zero] at this)⟩
  obtain ⟨y₀, h1, h2⟩ :=
    (((Γ.start ℓ hℓ.1).eventually_mem (hO.mem_nhdsSet.2 hKO)).and
        (Ioo_mem_nhdsGT (Γ.s_mem ℓ hℓ.1).1)).exists
  have h3 : Γ.γ (ℓ, y₀) ∈ PRS R hn P t :=
    mem_iUnion.2
      ⟨i, h1.1, Strips.Vt_sub_Vc i h1.2⟩
        -- no visits near the end
  have hA : IsCompact (⋃ j, Vc (K 0) P t j) :=
    isCompact_iUnion fun j =>
      T.compact_Vc H.thin H.pos (by linarith [H.le_η, H.η_le, H.pos]) j
  obtain ⟨b, hb, h4⟩ :=
    mem_nhdsLT_iff_exists_Ioo_subset.1
      (esc_push R.dbl hV Γ hℓ (iUnion_subset fun j => (H.Vc_sub j).trans inter_subset_right)
        hA)
  replace hb : b < Γ.s ℓ := hb
  have hs : Icc y₀ (max y₀ b) ⊆ Ioo 0 (Γ.s ℓ) := fun y hy =>
    ⟨h2.1.trans_le hy.1, hy.2.trans_lt (max_lt h2.2 hb)⟩
  have hE : IsCompact (Icc y₀ (max y₀ b) ∩ (fun y => Γ.γ (ℓ, y)) ⁻¹' PRS R hn P t) :=
    isCompact_Icc.of_isClosed_subset
      ((hc.mono hs).preimage_isClosed_of_isClosed isClosed_Icc (closed_PRS T hn H))
      inter_subset_left
  obtain ⟨m, hm, h5⟩ := Pn.last_visit hE ⟨y₀, ⟨le_rfl, le_max_left _ _⟩, h3⟩
  refine ⟨m, ⟨hs hm.1, hm.2⟩, fun y hy => le_of_not_gt fun h6 => ?_⟩
  rcases le_or_gt y (max y₀ b) with h7 | h7
  · exact h5 y h6 ⟨⟨hm.1.1.trans h6.le, h7⟩, hy.2⟩
  · obtain ⟨j, hj⟩ := mem_iUnion.1 hy.2
    exact h4 ⟨(le_max_right _ _).trans_lt h7, hy.1.2⟩ (mem_iUnion.2 ⟨j, hj.2⟩)

/-- **The segments of the escaping lifts exist.** -/
theorem exists_escData (hV : V = ft F 0 n ⁻¹' U) (Γ : Lifts D φ V (K n)) :
    Nonempty (EscData R hn h P Γ t₀ η t) :=
  by
  classical
  obtain ⟨C⟩ := T.covers H.thin
  have hVo : IsOpen V := hV ▸ T.hU.preimage (ft_cont' R.dbl 0 n)
  obtain ⟨bad, hbd⟩ :
    ∃ bad,
      bad = {ℓ | ℓ ∈ Lv D.XH ∧ ∃ y ∈ Ioo 0 (Γ.s ℓ), Γ.γ (ℓ, y) ∈ ft F 0 n ⁻¹' CVS F x₀ n} :=
    ⟨_, rfl⟩
  have hbad : bad.Finite := hbd ▸ Γ.finite_hit (ft_finite_pre R.dbl (finite_CVS F x₀ n) n)
  obtain ⟨L, hL⟩ : ∃ L, L = Γ.Esc \ bad := ⟨_, rfl⟩
  have hLm : MeasurableSet L := hL ▸ (Γ.meas_Esc hVo).diff hbad.measurableSet
  have hLE : L ⊆ Γ.Esc := hL ▸ sdiff_subset
  have hoff : ∀ ℓ ∈ L, ∀ y ∈ Ioo 0 (Γ.s ℓ), ft F 0 n (Γ.γ (ℓ, y)) ∉ CVS F x₀ n :=
    fun ℓ hℓ y hy h1 => by rw [hL] at hℓ; exact hℓ.2 (hbd ▸ ⟨hℓ.1.1, y, hy, h1⟩)
  have hnull : lm D.XH (Γ.Esc \ L) = 0 :=
    measure_mono_null (fun ℓ hℓ => by_contra fun h1 => hℓ.2 (hL ▸ ⟨hℓ.1, h1⟩))
      (lm_finite hbad)
  clear hL hbd
  obtain ⟨a, ha⟩ :
    ∃ a : Fin D.m × ℝ → ℝ, a = L.indicator fun ℓ => sSup (Γ.Vs (PRS R hn P t) ℓ) := ⟨_, rfl⟩
  have hma : Measurable a :=
    ha ▸
      Γ.meas_last (closed_PRS T hn H) hLm (hLE.trans fun _ h => h.1) fun ℓ hℓ =>
        (exists_last T hn H hV Γ (hLE hℓ)).nonempty
  have hag : ∀ ℓ ∈ L, IsGreatest (Γ.Vs (PRS R hn P t) ℓ) (a ℓ) := fun ℓ hℓ => by
    rw [ha, indicator_of_mem hℓ]; exact exists_last T hn H hV Γ (hLE hℓ)
  clear ha
  have hst : ∀ ℓ, ∃ j, ℓ ∈ L → InDiskS R P t (R.prim hn j) (Γ.γ (ℓ, a ℓ)) := fun ℓ =>
    by
    by_cases hℓ : ℓ ∈ L
    · obtain ⟨j, hj⟩ := mem_iUnion.1 (hag ℓ hℓ).1.2; exact ⟨j, fun _ => hj⟩
    · exact ⟨0, fun h => absurd h hℓ⟩
  choose st hst using hst
  have hE : ∀ ℓ ∈ L, EPath R hn U P t (fun y => Γ.γ (ℓ, y)) (st ℓ) (a ℓ) (Γ.s ℓ) :=
    fun ℓ hℓ =>
    { a_pos := (hag ℓ hℓ).1.1.1
      a_lt := (hag ℓ hℓ).1.1.2
      cont := Γ.cont_leaf (hLE hℓ).1
      inU := fun y hy => hV.subset (Γ.mem ℓ (hLE hℓ).1 y hy)
      esc := fun A hA hAc => esc_push R.dbl hV Γ (hLE hℓ) hA hAc
      start := hst ℓ hℓ
      avoid := fun y hy j hj =>
        absurd ((hag ℓ hℓ).2 ⟨⟨(hag ℓ hℓ).1.1.1.trans hy.1, hy.2⟩, mem_iUnion.2 ⟨j, hj⟩⟩)
          (not_le.2 hy.1) }
  have w :
    ∀ ℓ, ℓ ∈ L → WalkS R h P C η t (fun y => Γ.γ (ℓ, y)) (R.prim hn (st ℓ)) (a ℓ) (Γ.s ℓ) :=
    fun ℓ hℓ => (exists_walkS T H C (hE ℓ hℓ)).some
  exact
    ⟨{  toCoversS := C
        L := L
        meas_L := hLm
        L_sub := hLE
        null := hnull
        a := a
        a_mem := fun ℓ hℓ => (hag ℓ hℓ).1.1
        meas_a := hma
        start := st
        start_mem := hst
        avoid := fun ℓ hℓ => (hE ℓ hℓ).avoid
        off := fun ℓ hℓ y hy => hoff ℓ hℓ y ⟨(hE ℓ hℓ).a_pos.trans_le hy.1, hy.2⟩
        N := fun ℓ => if hℓ : ℓ ∈ L then (w ℓ hℓ).N else 0
        N_pos := fun ℓ hℓ => by simp only [dite_eq_left hℓ]; exact (w ℓ hℓ).N_pos
        c := fun ℓ => if hℓ : ℓ ∈ L then (w ℓ hℓ).c else 0
        d := fun ℓ => if hℓ : ℓ ∈ L then (w ℓ hℓ).d else 0
        c_zero := fun ℓ hℓ => by simp only [dite_eq_left hℓ]; exact (w ℓ hℓ).c_zero
        c_lt_d := fun ℓ hℓ => by simp only [dite_eq_left hℓ]; exact (w ℓ hℓ).c_lt_d
        d_le_c := fun ℓ hℓ => by simp only [dite_eq_left hℓ]; exact (w ℓ hℓ).d_le_c
        d_last := fun ℓ hℓ => by simp only [dite_eq_left hℓ]; exact (w ℓ hℓ).d_last
        src := fun ℓ => if hℓ : ℓ ∈ L then (w ℓ hℓ).src else fun _ => R.prim hn 0
        src_zero := fun ℓ hℓ => by simp only [dite_eq_left hℓ]; exact (w ℓ hℓ).src_zero
        src_mem := fun ℓ hℓ => by simp only [dite_eq_left hℓ]; exact (w ℓ hℓ).src_mem
        tgt_mem := fun ℓ hℓ => by simp only [dite_eq_left hℓ]; exact (w ℓ hℓ).tgt_mem
        free := fun ℓ hℓ => by simp only [dite_eq_left hℓ]; exact (w ℓ hℓ).free
        pass := fun ℓ hℓ => by simp only [dite_eq_left hℓ]; exact (w ℓ hℓ).pass
        triv := fun ℓ hℓ => by simp only [dite_eq_left hℓ]; exact (w ℓ hℓ).triv
        J := fun ℓ => if hℓ : ℓ ∈ L then (w ℓ hℓ).J else fun _ => ∅
        J_open := fun ℓ i => by
          by_cases hℓ : ℓ ∈ L
          · simp only [dite_eq_left hℓ]; exact (w ℓ hℓ).J_open i
          · simp only [dite_eq_right hℓ]; exact isOpen_empty
        J_sub := fun ℓ hℓ => by simp only [dite_eq_left hℓ]; exact (w ℓ hℓ).J_sub
        J_end := fun ℓ hℓ => by simp only [dite_eq_left hℓ]; exact (w ℓ hℓ).J_end
        lift := fun ℓ => if hℓ : ℓ ∈ L then (w ℓ hℓ).lift else fun _ _ => 0
        lift_on := fun ℓ hℓ => by simp only [dite_eq_left hℓ]; exact (w ℓ hℓ).lift_on
        lift_start := fun ℓ hℓ => by simp only [dite_eq_left hℓ]; exact (w ℓ hℓ).lift_start
        lift_end := fun ℓ hℓ => by simp only [dite_eq_left hℓ]; exact (w ℓ hℓ).lift_end
        lift_last := fun ℓ hℓ => by simp only [dite_eq_left hℓ]; exact (w ℓ hℓ).lift_last }⟩
end

end MLC.Ct
