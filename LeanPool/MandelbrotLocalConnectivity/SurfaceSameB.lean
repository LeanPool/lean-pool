/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.SurfaceSameA
public import LeanPool.MandelbrotLocalConnectivity.SurfaceTrimJ

/-! # Segments and passages of two leaves as squares

`Z.seg_sqr`: segments of two kept leaves with the same class bound a square in `U_N \ A` whose
ends move inside the two thin end disks. `Z.pass_sqr`: a passage through a disk can be pushed into
the
thin disk, in `U_N` with the hole of this disk filled. -/

@[expose] public section

open Set Filter Topology Complex Metric Function
open scoped Real

noncomputable section
namespace MLC.Surf
open Funnel (S isOpen_S S_mono)
open SegData (Pre)

variable {F : ℂ → ℂ} {x₀ : ℂ} {p : ℕ} {K : ZMod p → Set ℂ} {n : ℕ}
variable [NeZero p] {R : Frame F x₀ K n} {U : Set ℂ} {h : ZMod p → ℝ} {P : ZMod p → ℂ → ℂ}
  {lw : ZMod p → ℝ} {Cerr : ℝ} {D : Canon U K lw Cerr}

/-! ## 26. The thin disks of height `2 t` -/

/-- the open thin disk of height `r` in `Y` -/
def Od (R : Frame F x₀ K n) (P : ZMod p → ℂ → ℂ) (r : ℝ) (Y : R.Disk) : Set ℂ :=
  Y.val.2 ∩ F^[n] ⁻¹' Vt K P r Y.val.1

/-- the affine map from `[L, L + 1]` to `[c, d]` -/
def aff (L c d y : ℝ) : ℝ := c + (y - L) * (d - c)

lemma aff_cont {L c d : ℝ} : Continuous (aff L c d) := by unfold aff; fun_prop
@[simp] lemma aff_left {L c d : ℝ} : aff L c d L = c := by simp [aff]
@[simp] lemma aff_right {L c d : ℝ} : aff L c d (L + 1) = d := by simp [aff]
lemma aff_mem {L c d y : ℝ} (hcd : c ≤ d) (hy : y ∈ Icc L (L + 1)) : aff L c d y ∈ Icc c d := by
  unfold aff; constructor <;> nlinarith [hy.1, hy.2]

section Low
variable (T : Strips R U h P) {hn : (n : ZMod p) = 0} {t₀ η t : ℝ} (H : Fine R hn U h P t₀ η t)
include T H

omit [NeZero p] T in
lemma two_t : 0 < 2 * t ∧ 2 * t ≤ t₀ ∧ ∀ i, 2 * t < h i :=
  ⟨by linarith [H.pos], by linarith [H.le_η, H.η_le, H.pos], fun i => by
    linarith [H.le_η, H.η_le, H.pos, H.thin.lt i]⟩

omit [NeZero p] T in
lemma S2_sub (i : ZMod p) : S (2 * t) ⊆ S (h i) := S_mono ((two_t H).2.2 i).le

omit [NeZero p] in
lemma Od_cell (hDC : Pseudo.DiskChart) (Y : R.Disk) : Cell (Od R P (2 * t) Y) :=
  by
  obtain ⟨h1, h2, h3⟩ := two_t H
  have N := T.nb hDC H.thin h1 h2
  have hW : ∀ j, Vt K P (2 * t) j ⊆ R.W j := fun j =>
    ((Strips.Vt_mono h2 j).trans (H.thin.sub j)).trans inter_subset_left
  obtain ⟨⟨z₀, hz₀, hz₀'⟩, huniq⟩ := R.disk_indep N hW Y
  have : Od R P (2 * t) Y = connectedComponentIn (F^[n] ⁻¹' Vt K P (2 * t) Y.val.1) z₀ :=
    by
    ext y; constructor
    · rintro ⟨k1, k2⟩; rw [huniq z₀ hz₀ y k1 hz₀' k2]; exact mem_connectedComponentIn k2
    · intro k1
      refine ⟨?_, connectedComponentIn_subset _ _ k1⟩
      rw [disk_comp Y hz₀]; exact connectedComponentIn_mono _ (preimage_mono (hW _)) k1
  rw [this]; exact (level R.dbl R.cyc N Y.val.1 n z₀ hz₀').1

omit [NeZero p] T in
lemma Od_U (Y : R.Disk) : Od R P (2 * t) Y ⊆ F^[n] ⁻¹' U := fun _ hz =>
  (H.thin.sub _ (Strips.Vt_mono (two_t H).2.1 _ hz.2)).2

omit [NeZero p] T in
lemma inDisk_Od {Y : R.Disk} {z : ℂ} (hz : InDisk R P t Y z) : z ∈ Od R P (2 * t) Y :=
  ⟨hz.1, Strips.Vc_sub_Vt (by linarith [H.pos]) _ hz.2⟩

variable (C : Covers R h P t₀)

omit [NeZero p] H in
lemma Q_free (Y : R.Disk) {z : ℂ} (hz : z ∈ S (h Y.val.1)) : C.Q Y z ∈ F^[n] ⁻¹' U \ Tn F K n := by
  have h1 := T.maps _ hz
  rw [← C.g_Q Y z hz] at h1; exact h1

omit [NeZero p] T in
lemma Q_Od (Y : R.Disk) : C.Q Y '' S (2 * t) = Od R P (2 * t) Y \ Tn F K n :=
  C.low Y _ (two_t H).1 (two_t H).2.1

omit [NeZero p] T in
lemma Q_mem_Od {Y : R.Disk} {z : ℂ} (hz : z ∈ S (2 * t)) : C.Q Y z ∈ Od R P (2 * t) Y := by
  have h1 : C.Q Y z ∈ C.Q Y '' S (2 * t) := ⟨z, hz, rfl⟩
  rw [Q_Od H C] at h1; exact h1.1

omit [NeZero p] T H in
lemma Q_add (Y : R.Disk) {z : ℂ} (hz : z ∈ S (h Y.val.1)) (m : ℤ) :
    C.Q Y (z + ((C.k Y * m : ℤ) : ℂ)) = C.Q Y z := by have := C.period Y m z hz; push_cast; exact
        this

omit [NeZero p] in
/--
a path over the thin disks that starts in the thin disk `Y` outside the hole lifts to the low part
of the annular cover at `Y`
-/
lemma lift_low_path {β : ℝ → ℂ} (hβ : Continuous β)
    (h1 : ∀ s, F^[n] (β s) ∈ (U \ ⋃ j, K j) ∩ ⋃ j, Vt K P (2 * t) j) {Y : R.Disk}
    (h2 : β 0 ∈ Od R P (2 * t) Y) :
    ∃ w : ℝ → ℂ, Continuous w ∧ (∀ s, w s ∈ S (2 * t)) ∧ ∀ s, C.Q Y (w s) = β s :=
  by
  have h3 : β 0 ∈ C.Q Y '' S (2 * t) := by rw [Q_Od H C]; exact ⟨h2, (h1 0).1.2⟩
  obtain ⟨w₀, hw₀, h4⟩ := h3
  obtain ⟨w, hw, h5⟩ :=
    lift_Q T C (γ := β) convex_univ isOpen_univ hβ.continuousOn (fun s _ => (h1 s).1)
      (Y := Y) (mem_univ (0 : ℝ)) (S2_sub H _ hw₀) h4
  have h6 : ∀ s, w s ∈ Pre h K P t Y.val.1 := fun s => ⟨hw.mem s (mem_univ _), by
    have := (h1 s).2;
      rw [← hw.eq s (mem_univ _), C.g_Q Y _ (hw.mem s (mem_univ _))] at this;
      exact mem_iUnion.1 this⟩
  have h7 : range w ⊆ Cmp h K P t Y.val.1 w₀ :=
    by
    refine
      (isPreconnected_range (continuousOn_univ.1 hw.cont)).subset_connectedComponentIn
        ⟨0, h5⟩ ?_
    rintro _ ⟨s, rfl⟩; exact h6 s
  rw [Cmp_low T H hw₀] at h7
  exact
    ⟨w, continuousOn_univ.1 hw.cont, fun s => h7 ⟨s, rfl⟩, fun s => hw.eq s (mem_univ _)⟩

omit [NeZero p] in
/-- **The annular cover at `Y` goes to the hole of `Y` at its lower end.** -/
lemma Q_low {O : Set ℂ} (hO : IsOpen O) {Y : R.Disk} (hY : Y.val.2 ∩ Tn F K n ⊆ O) :
    ∃ ε > 0, ∀ z ∈ S (2 * t), z.im < ε → C.Q Y z ∈ O :=
  by
  classical
  have hg : Continuous F^[n] := R.dbl.cont.iterate n
  have ht := H.pos
  have hcV := T.compact_Vc H.thin ht (by linarith [(two_t H).2.1]) Y.val.1
  have hM : IsCompact ((Y.val.2 ∩ F^[n] ⁻¹' Vc K P t Y.val.1) \ O) :=
    ((R.dbl.proper_iter n).isCompact_preimage hcV).of_isClosed_subset
      ((Strips.closed_part Y hcV ((H.Vc_sub _).trans inter_subset_left)).sdiff hO)
      fun _ hz => hz.1.2
  obtain ⟨ε, hε, h1⟩ :=
    (T.cov Y.val.1).collar.low _ (hM.image hg).isClosed.isOpen_compl
      (by rintro x hx ⟨y, hy, rfl⟩; exact hy.2 (hY ⟨hy.1.1, mem_iUnion.2 ⟨_, hx⟩⟩))
  refine ⟨min ε t, lt_min hε ht, fun z hz hd => ?_⟩
  have h2 : z ∈ S t := ⟨hz.1, hd.trans_le (min_le_right _ _)⟩
  have h3 : C.Q Y z ∈ C.Q Y '' S t := ⟨z, h2, rfl⟩
  rw [C.low Y t ht (by linarith [(two_t H).2.1])] at h3
  by_contra h4
  have h5 :=
    h1 z (S_mono (by linarith [H.thin.lt Y.val.1, (two_t H).2.1]) hz)
      (hd.trans_le (min_le_left _ _))
  exact h5 ⟨_, ⟨⟨h3.1.1, Strips.Vt_sub_Vc _ h3.1.2⟩, h4⟩, C.g_Q Y z (S2_sub H _ hz)⟩

/-! ## 27. Passages -/

omit [NeZero p] in
/-- **A passage can be pushed into the thin disk**, in every set `X` that contains the thin disk
(with its hole) and `U_N \ A`. -/
theorem push_pass {γ : ℝ → ℂ} {u₀ v₀ : ℝ} (huv : u₀ ≤ v₀) (hγ : ContinuousOn γ (Icc u₀ v₀))
    {Y : R.Disk} {X : Set ℂ} (hX : Od R P (2 * t) Y ⊆ X) (hX' : F^[n] ⁻¹' U \ Tn F K n ⊆ X)
    (h0 : InDisk R P t Y (γ u₀)) (h1 : InDisk R P t Y (γ v₀)) (hY : ∀ y ∈ Icc u₀ v₀, ∀ Y',
        InDisk R P t Y' (γ y) → Y' = Y)
    (hgap : ∀ u v, u₀ ≤ u → u < v → v ≤ v₀ → InDisk R P t Y (γ u) → InDisk R P t Y (γ v)
        → (∀ y ∈ Ioo u v, ∀ Y', ¬ InDisk R P t Y' (γ y)) →
      ∃ ψ, LiftOn h C.Q Y γ (Icc u v) ψ ∧ (ψ u).im = t ∧ (ψ v).im = t) :
    ∃ γ₀ : ℝ → ℂ, ContinuousOn γ₀ (Icc u₀ v₀) ∧ (∀ y ∈ Icc u₀ v₀, γ₀ y ∈ Od R P (2 * t) Y)
        ∧ Sqr X u₀ v₀ γ γ₀ (fun _ => γ u₀) fun _ => γ v₀ := by
  classical
  let Pr : ℝ → Prop := fun v => ∃ γ₀ : ℝ → ℂ, ContinuousOn γ₀ (Icc u₀ v) ∧ (∀ y ∈ Icc u₀ v,
      γ₀ y ∈ Od R P (2 * t) Y) ∧ Sqr X u₀ v γ γ₀ (fun _ => γ u₀) fun _ => γ v
  -- how to continue
  have ext : ∀ u v γ', u₀ ≤ u → u ≤ v → Pr u → ContinuousOn γ' (Icc u v) → (∀ y ∈ Icc u v,
      γ' y ∈ Od R P (2 * t) Y) → Sqr X u v γ γ' (fun _ => γ u) (fun _ => γ v) → Pr v := by
    rintro u v γ' hu huv ⟨γ₀, k1, k2, k3⟩ k4 k5 k6
    have i1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
    have e1 : γ₀ u = γ' u := by
      obtain ⟨G, -, -, -, g1, -, g2⟩ := k3
      obtain ⟨G', -, -, -, g3, g4, -⟩ := k6
      rw [← g1 u ⟨hu, le_rfl⟩, g2 1 i1, ← g3 u ⟨le_rfl, huv⟩, g4 1 i1]
    refine ⟨Sqr.jn u γ₀ γ', Sqr.jn_cont k1 k4 e1, Sqr.jn_mem k2 k5, (k3.snoc k6 hu huv rfl
        e1).congr (fun y _ => ?_) (eqOn_refl _ _) (eqOn_refl _ _) (eqOn_refl _ _)⟩
    simp [Sqr.jn]
  have near : ∀ y ∈ Icc u₀ v₀, InDisk R P t Y (γ y) → ∃ ε > 0, ∀ z ∈ Icc u₀ v₀, |z - y| < ε → γ z
      ∈ Od R P (2 * t) Y := fun y hy h2 => by
    have ho : IsOpen (Od R P (2 * t) Y) :=
      (disk_open Y).inter (((T.cov _).collar.nhd _ (two_t H).1
        (by linarith [H.thin.lt Y.val.1, (two_t H).2.1])).preimage (R.dbl.cont.iterate n))
    obtain ⟨ε, h3, h4⟩ := Metric.mem_nhdsWithin_iff.1 ((hγ y hy).preimage_mem_nhdsWithin
        (ho.mem_nhds (inDisk_Od H h2)))
    exact ⟨ε, h3, fun z hz hd => h4 ⟨by rwa [mem_ball, Real.dist_eq], hz⟩⟩
  have direct : ∀ u v, u₀ ≤ u → u ≤ v → v ≤ v₀ → Pr u → (∀ y ∈ Icc u v, γ y ∈ Od R P (2 * t) Y)
      → Pr v := fun u v k1 k2 k3 k4 k5 =>
    ext u v γ k1 k2 k4 (hγ.mono (Icc_subset_Icc k1 k3)) k5 (Sqr.refl (hγ.mono (Icc_subset_Icc k1
        k3)) fun y hy => hX (k5 y hy))
  -- the heights in the disk
  have hEc : IsClosed (Icc u₀ v₀ ∩ γ ⁻¹' (Y.val.2 ∩ F^[n] ⁻¹' Vc K P t Y.val.1)) :=
      hγ.preimage_isClosed_of_isClosed isClosed_Icc
    (Strips.closed_part Y (T.compact_Vc H.thin H.pos (by linarith [(two_t H).2.1, H.pos]) _)
        ((H.Vc_sub _).trans inter_subset_left))
  let A : Set ℝ := {y | y ∈ Icc u₀ v₀ ∧ InDisk R P t Y (γ y) ∧ Pr y}
  have hA0 : u₀ ∈ A := by
    refine ⟨⟨le_rfl, huv⟩, h0, γ, hγ.mono (Icc_subset_Icc le_rfl huv), fun y hy => ?_,
        Sqr.refl (hγ.mono (Icc_subset_Icc le_rfl huv)) fun y hy => ?_⟩ <;>
      obtain rfl := le_antisymm hy.2 hy.1
    · exact inDisk_Od H h0
    · exact hX (inDisk_Od H h0)
  have hAb : BddAbove A := ⟨v₀, fun y hy => hy.1.2⟩
  set s := sSup A with hs
  have hs0 : u₀ ≤ s := le_csSup hAb hA0
  have hs1 : s ≤ v₀ := csSup_le ⟨_, hA0⟩ fun y hy => hy.1.2
  have hsE : InDisk R P t Y (γ s) := by
    have h3 : A ⊆ Icc u₀ v₀ ∩ γ ⁻¹' (Y.val.2 ∩ F^[n] ⁻¹' Vc K P t Y.val.1) := fun y hy => ⟨hy.1,
        hy.2.1⟩
    have h2 : s ∈ closure (Icc u₀ v₀ ∩ γ ⁻¹' (Y.val.2 ∩ F^[n] ⁻¹' Vc K P t Y.val.1)) :=
        closure_mono h3 (csSup_mem_closure ⟨_, hA0⟩ hAb)
    exact (hEc.closure_subset h2).2
  obtain ⟨ε, hε, h2⟩ := near s ⟨hs0, hs1⟩ hsE
  have hsA : Pr s := by
    obtain ⟨y, hy, h3⟩ := exists_lt_of_lt_csSup ⟨_, hA0⟩ (show s - ε < sSup A by linarith)
    have h4 : y ≤ s := le_csSup hAb hy
    exact direct y s hy.1.1 h4 hs1 hy.2.2 fun z hz => h2 z ⟨hy.1.1.trans hz.1, hz.2.trans hs1⟩
        (by rw [abs_lt]; constructor <;> linarith [hz.1, hz.2])
  rcases hs1.eq_or_lt with h3 | h3
  · rw [← h3]; exact hsA
  exfalso
  -- the next height in the disk
  have hBc : IsClosed (Icc (s + ε / 2) v₀ ∩ (Icc u₀ v₀ ∩ γ ⁻¹' (Y.val.2 ∩ F^[n] ⁻¹' Vc K P t
      Y.val.1))) := isClosed_Icc.inter hEc
  by_cases h4 : ∃ y, s < y ∧ y < s + ε ∧ y ≤ v₀ ∧ InDisk R P t Y (γ y)
  · obtain ⟨y, k1, k2, k3, k4⟩ := h4
    have h5 : y ∈ A := ⟨⟨hs0.trans k1.le, k3⟩, k4, direct s y hs0 k1.le k3 hsA fun z hz => h2 z
        ⟨hs0.trans hz.1, hz.2.trans k3⟩ (by rw [abs_lt]; constructor <;> linarith [hz.1, hz.2])⟩
    linarith [le_csSup hAb h5]
  have h4' : ∀ y, s < y → y < s + ε → y ≤ v₀ → ¬ InDisk R P t Y (γ y) := fun y k1 k2 k3 k4 => h4
      ⟨y, k1, k2, k3, k4⟩
  have h5 : s + ε ≤ v₀ := le_of_not_gt fun h5 => h4' v₀ h3 h5 le_rfl h1
  obtain ⟨v, ⟨hv1, hv2, hv3⟩, hv4⟩ := (isCompact_Icc.of_isClosed_subset hBc
      inter_subset_left).exists_isLeast ⟨v₀, ⟨by linarith, le_rfl⟩, ⟨huv, le_rfl⟩, h1⟩
  have hsv : s < v := by linarith [hv1.1]
  have hfree : ∀ y ∈ Ioo s v, ∀ Y', ¬ InDisk R P t Y' (γ y) := fun y hy Y' hY' => by
    have k1 : y ∈ Icc u₀ v₀ := ⟨hs0.trans hy.1.le, hy.2.le.trans hv2.2⟩
    obtain rfl := hY y k1 Y' hY'
    rcases lt_or_ge y (s + ε) with k2 | k2
    · exact h4' y hy.1 k2 k1.2 hY'
    · exact absurd (hv4 ⟨⟨by linarith, k1.2⟩, k1, hY'⟩) (not_le.2 hy.2)
  obtain ⟨ψ, k1, k2, k3⟩ := hgap s v hs0 hsv hv2.2 hsE hv3 hfree
  -- push the excursion to the line between its ends
  have ht : t < 2 * t := by linarith [H.pos]
  have hne : v - s ≠ 0 := by linarith
  let lam : ℝ → ℝ := fun y => (y - s) / (v - s)
  have hlam : ∀ y ∈ Icc s v, lam y ∈ Icc (0 : ℝ) 1 := fun y hy => ⟨div_nonneg (by linarith [hy.1])
      (by linarith), (div_le_one (by linarith)).2 (by linarith [hy.2])⟩
  let ln : ℝ → ℂ := fun y => (1 - lam y : ℝ) • ψ s + (lam y : ℝ) • ψ v
  have hln : Continuous ln := by unfold ln lam; fun_prop
  have hs2 : ψ s ∈ S (2 * t) := ⟨by rw [k2]; exact H.pos, by rw [k2]; exact ht⟩
  have hv2' : ψ v ∈ S (2 * t) := ⟨by rw [k3]; exact H.pos, by rw [k3]; exact ht⟩
  have hlnS : ∀ y ∈ Icc s v, ln y ∈ S (2 * t) := fun y hy => (Strips.convex_S _) hs2 hv2' (by
      linarith [(hlam y hy).2]) (hlam y hy).1 (by ring)
  have el : ln s = ψ s := by simp [ln, lam]
  have er : ln v = ψ v := by
    have : lam v = 1 := div_self hne
    simp [ln, this]
  have is : s ∈ Icc s v := ⟨le_rfl, hsv.le⟩
  have iv : v ∈ Icc s v := ⟨hsv.le, le_rfl⟩
  have hsq := (fills_S (h Y.val.1) s v ψ ln (fun _ => ψ s) (fun _ => ψ v) hsv k1.cont
      hln.continuousOn continuousOn_const continuousOn_const k1.mem (fun y hy => S2_sub H _
      (hlnS y hy))
    (fun _ _ => k1.mem s is) (fun _ _ => k1.mem v iv) rfl el.symm rfl er.symm).map (X := X)
        (C.cont Y) fun z hz => hX' (Q_free T C Y hz)
  have h6 : v ∈ A := ⟨hv2, hv3, ext s v (fun y => C.Q Y (ln y)) hs0 hsv.le hsA (((C.cont Y).mono
      (S2_sub H _)).comp hln.continuousOn hlnS) (fun y hy => Q_mem_Od H C (hlnS y hy))
    (hsq.congr (fun y hy => k1.eq y hy) (eqOn_refl _ _) (fun _ _ => k1.eq s is) fun _ _ => k1.eq v
        iv)⟩
  linarith [le_csSup hAb h6]

end Low

namespace SegData
variable {hn : (n : ZMod p) = 0} {E : D.Quads h P} {t₀ η t : ℝ} (Z : SegData R hn E t₀ η t)
variable (T : Strips R U h P) (H : Fine R hn U h P t₀ η t)
include T H

omit T H in
lemma leaf_cont {ℓ : Fin D.m × ℝ} (hℓ : ℓ ∈ Z.L) :
    ContinuousOn (fun y => lp D.qh (ℓ, y)) (Icc (Z.a ℓ) (Z.b ℓ)) := fun _ hy =>
  (leaf_diff (Z.L_sub hℓ)
      ⟨(Z.trim ℓ hℓ).a_pos.trans_le hy.1,
        hy.2.trans_lt (Z.trim ℓ hℓ).b_lt⟩).continuousAt.continuousWithinAt

/-- **Passages through a disk whose hole is filled can be pushed into the thin disk.** -/
theorem pass_push {ℓ : Fin D.m × ℝ} (hℓ : ℓ ∈ Z.L) {i : ℕ} (hi : i + 1 < Z.N ℓ) {X : Set ℂ}
    (hX : Od R P (2 * t) (Z.src ℓ (i + 1)) ⊆ X) (hX' : F^[n] ⁻¹' U \ Tn F K n ⊆ X) :
    ∃ γ₀ : ℝ → ℂ,
      ContinuousOn γ₀ (Icc (Z.d ℓ i) (Z.c ℓ (i + 1))) ∧
        (∀ y ∈ Icc (Z.d ℓ i) (Z.c ℓ (i + 1)), γ₀ y ∈ Od R P (2 * t) (Z.src ℓ (i + 1))) ∧
          Sqr X (Z.d ℓ i) (Z.c ℓ (i + 1)) (fun y => lp D.qh (ℓ, y)) γ₀
            (fun _ => lp D.qh (ℓ, Z.d ℓ i)) fun _ => lp D.qh (ℓ, Z.c ℓ (i + 1)) :=
  by
  have hi0 : i < Z.N ℓ := by omega
  have k1 : Z.a ℓ ≤ Z.d ℓ i := (Z.le_c ℓ hℓ i hi0).trans (Z.c_lt_d ℓ hℓ i hi0).le
  have k2 : Z.c ℓ (i + 1) ≤ Z.b ℓ := (Z.c_lt_d ℓ hℓ _ hi).le.trans (Z.d_le ℓ hℓ _ hi)
  refine
    push_pass T H Z.toCovers (Z.d_le_c ℓ hℓ i hi)
      ((Z.leaf_cont hℓ).mono (Icc_subset_Icc k1 k2)) hX hX'
      (Z.tgt_mem ℓ hℓ i hi0 _ (Z.tgt_src ℓ hℓ i hi)) (Z.src_mem ℓ hℓ _ hi)
      (Z.pass ℓ hℓ i hi) fun u v e1 e2 e3 e4 e5 e6 =>
      Z.triv ℓ hℓ i hi0 u v _ e1 e2 (by rw [ite_eq_left hi]; exact e3) e4 e5 e6

/-! ## 28. Segments with the same class -/

/-- the motion of an end inside the annulus of the thin disk `Y`, from `x` to `x'` -/
def Mot (r : ℝ) (Y : R.Disk) (σ : ℝ → ℂ) : Prop :=
  ∃ z : ℝ → ℂ,
    ContinuousOn z (Icc 0 1) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, z s ∈ S r) ∧ ∀ s ∈ Icc (0 : ℝ) 1, Z.Q Y (z s) = σ s

/-- **Segments of the same class bound a square** in `U_N \ A`, whose ends move inside the annuli
of the thin disks at the ends of the segments. -/
theorem seg_sqr {ℓ ℓ' : Fin D.m × ℝ} (hℓ : ℓ ∈ Z.L) (hℓ' : ℓ' ∈ Z.L) {i i' : ℕ} (hi : i < Z.N ℓ)
    (hi' : i' < Z.N ℓ') (he : Z.cls ℓ' i' = Z.cls ℓ i) {Y₂ : R.Disk} (hY₂ : Z.tgt ℓ i = some Y₂)
    (L : ℝ) :
    ∃ σ τ, Z.Mot (2 * t) (Z.src ℓ i) σ ∧ Z.Mot (2 * t) Y₂ τ ∧ Sqr (F^[n] ⁻¹' U \ Tn F K n)
        L (L + 1) (fun y => lp D.qh (ℓ, aff L (Z.c ℓ i) (Z.d ℓ i) y))
      (fun y => lp D.qh (ℓ', aff L (Z.c ℓ' i') (Z.d ℓ' i') y)) σ τ := by
  have hY : Z.src ℓ' i' = Z.src ℓ i := congrArg Prod.fst he
  have ht' : Z.tgt ℓ' i' = some Y₂ := by rw [← Z.sTgt_cls T H hℓ' hi', he, Z.sTgt_cls T H hℓ hi,
      hY₂]
  have s1 : (Z.tgt ℓ i).isSome := by rw [hY₂]; rfl
  have s1' : (Z.tgt ℓ' i').isSome := by rw [ht']; rfl
  have l1 := Z.lift_on ℓ hℓ i hi
  have l1' := Z.lift_on ℓ' hℓ' i' hi'
  have l2 := Z.lift_start ℓ hℓ i hi
  have l2' := Z.lift_start ℓ' hℓ' i' hi'
  have l3 := Z.end_Pre H hℓ hi s1
  have l3' := Z.end_Pre H hℓ' hi' s1'
  have h1 : (some (orb (Z.k (Z.src ℓ' i')) (Cmp h K P t (Z.src ℓ' i').val.1 (Z.lift ℓ' i' (Z.d ℓ'
      i')))) : Option (Set ℂ)) = some (orb (Z.k (Z.src ℓ i)) (Cmp h K P t (Z.src ℓ i).val.1 (Z.lift
      ℓ i (Z.d ℓ i)))) := by
    have := congrArg Prod.snd he
    unfold cls at this
    simp only [ht', hY₂, Option.map_some] at this
    exact this
  rw [hY] at l1' l3' h1
  have hJ : Icc (Z.c ℓ i) (Z.d ℓ i) ⊆ Z.J ℓ i := fun y hy => by
    rcases hy.2.lt_or_eq with h | h
    · exact (Z.J_sub ℓ hℓ i hi).1 ⟨hy.1, h⟩
    · rw [h]; exact Z.J_end ℓ hℓ i hi s1
  have hJ' : Icc (Z.c ℓ' i') (Z.d ℓ' i') ⊆ Z.J ℓ' i' := fun y hy => by
    rcases hy.2.lt_or_eq with h | h
    · exact (Z.J_sub ℓ' hℓ' i' hi').1 ⟨hy.1, h⟩
    · rw [h]; exact Z.J_end ℓ' hℓ' i' hi' s1'
  have cd := (Z.c_lt_d ℓ hℓ i hi).le
  have cd' := (Z.c_lt_d ℓ' hℓ' i' hi').le
  generalize Z.src ℓ i = Y at *
  -- the two lifts, moved so that they end in the same component
  obtain ⟨m, hm⟩ : Z.lift ℓ i (Z.d ℓ i) ∈ orb (Z.k Y) (Cmp h K P t Y.val.1 (Z.lift ℓ' i' (Z.d ℓ'
      i'))) := by
    rw [Option.some.inj h1]; exact ⟨0, by simpa using mem_connectedComponentIn l3⟩
  have hk : ((Z.k Y : ℂ)) * (m : ℂ) = ((Z.k Y * m : ℤ) : ℂ) := by push_cast; rfl
  rw [hk] at hm
  set M : ℤ := Z.k Y * m with hM
  have ho : IsOpen (Cmp h K P t Y.val.1 (Z.lift ℓ' i' (Z.d ℓ' i'))) := (isOpen_Pre T H
      _).connectedComponentIn
  have hpc : IsPathConnected (Cmp h K P t Y.val.1 (Z.lift ℓ' i' (Z.d ℓ' i'))) :=
      (ho.isConnected_iff_isPathConnected).1 ⟨⟨_, hm⟩, isPreconnected_connectedComponentIn⟩
  have hj := hpc.joinedIn _ hm _ (mem_connectedComponentIn l3')
  let κ : ℝ → ℂ := hj.somePath.extend
  have hκc : Continuous κ := hj.somePath.continuous_extend
  have hκm : ∀ s, κ s ∈ Pre h K P t Y.val.1 := fun s => connectedComponentIn_subset _ _ (by
    have : κ s ∈ range hj.somePath := by rw [← hj.somePath.extend_range]; exact mem_range_self s
    obtain ⟨u, hu⟩ := this; rw [← hu]; exact hj.somePath_mem u)
  have hκ0 : κ 0 = Z.lift ℓ i (Z.d ℓ i) + (M : ℂ) := hj.somePath.extend_zero
  have hκ1 : κ 1 = Z.lift ℓ' i' (Z.d ℓ' i') := hj.somePath.extend_one
  -- its image in the disk at the end
  have hend : Z.Q Y (κ 0) = lp D.qh (ℓ, Z.d ℓ i) := by
    rw [hκ0, Q_add Z.toCovers Y (l1.mem _ (hJ ⟨cd, le_rfl⟩)), l1.eq _ (hJ ⟨cd, le_rfl⟩)]
  obtain ⟨w, w1, w2, w3⟩ := lift_low_path T H Z.toCovers (β := fun s => Z.Q Y (κ s))
      (continuousOn_univ.1 ((Z.cont Y).comp hκc.continuousOn fun s _ => (hκm s).1))
    (fun s => ⟨Q_free T Z.toCovers Y (hκm s).1,
      by rw [Z.g_Q Y _ (hκm s).1]; exact mem_iUnion.2 (hκm s).2⟩) (Y := Y₂) (by
      show Z.Q Y (κ 0) ∈ _; rw [hend]; exact inDisk_Od H (Z.tgt_mem ℓ hℓ i hi _ hY₂))
  let z : ℝ → ℂ := fun s => (1 - s : ℝ) • (Z.lift ℓ i (Z.c ℓ i) + (M : ℂ)) + (s : ℝ)
      • Z.lift ℓ' i' (Z.c ℓ' i')
  have hz : Continuous z := by unfold z; fun_prop
  have ht2 : t < 2 * t := by linarith [H.pos]
  have hzS : ∀ s ∈ Icc (0 : ℝ) 1, z s ∈ S (2 * t) := fun s hs => (Strips.convex_S _)
      (add_S (by exact ⟨by rw [l2]; exact H.pos, by rw [l2]; exact ht2⟩) M)
    (show Z.lift ℓ' i' (Z.c ℓ' i') ∈ S (2 * t) from ⟨by rw [l2']; exact H.pos, by rw [l2']; exact
        ht2⟩) (by linarith [hs.2]) hs.1 (by ring)
  have hL : L < L + 1 := by linarith
  have c1 : ContinuousOn (fun y => Z.lift ℓ i (aff L (Z.c ℓ i) (Z.d ℓ i) y) + (M : ℂ))
      (Icc L (L + 1)) :=
    ((l1.cont.mono hJ).comp aff_cont.continuousOn fun y hy => aff_mem cd hy).add continuousOn_const
  have c2 : ContinuousOn (fun y => Z.lift ℓ' i' (aff L (Z.c ℓ' i') (Z.d ℓ' i') y)) (Icc L (L + 1))
      := (l1'.cont.mono hJ').comp aff_cont.continuousOn fun y hy => aff_mem cd' hy
  have hsq := (fills_S (h Y.val.1) L (L + 1) _ _ z κ hL c1 c2 hz.continuousOn hκc.continuousOn (fun
      y hy => add_S (l1.mem _ (hJ (aff_mem cd hy))) M) (fun y hy => l1'.mem _ (hJ' (aff_mem cd'
      hy)))
    (fun s hs => S2_sub H _ (hzS s hs)) (fun s _ => (hκm s).1) (by simp [z]) (by simp [z])
        (by simp [hκ0]) (by simp [hκ1])).map (Z.cont Y) fun x hx => Q_free T Z.toCovers Y hx
  refine ⟨fun s => Z.Q Y (z s), fun s => Z.Q Y (κ s), ⟨z, hz.continuousOn, hzS, fun _ _ => rfl⟩,
      ⟨w, w1.continuousOn, fun s _ => w2 s, fun s _ => w3 s⟩, hsq.congr (fun y hy => ?_)
      (fun y hy => ?_)
    (eqOn_refl _ _) (eqOn_refl _ _)⟩
  · change Z.Q Y (_ + (M : ℂ)) = _
    rw [Q_add Z.toCovers Y (l1.mem _ (hJ (aff_mem cd hy))), l1.eq _ (hJ (aff_mem cd hy))]
  · exact l1'.eq _ (hJ' (aff_mem cd' hy))

end SegData
end MLC.Surf
