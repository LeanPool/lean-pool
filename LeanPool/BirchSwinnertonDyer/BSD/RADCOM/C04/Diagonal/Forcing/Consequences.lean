/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.Diagonal.Panel
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.Diagonal.Contacts
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.Tensor.Cross
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C03.Coh.Saturation
import Mathlib.Tactic.LinearCombination
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.Diagonal.Forcing
import all LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.Diagonal.Forcing
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.Diagonal.Accounts
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.Diagonal.Bridge
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.Diagonal.PanelProof
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.Diagonal.Contacts.Consequences

/-! # Consequences of `PanelTheory` -/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C04.Diagonal.Duo

open Sheet OAI.NumberTheory.HeckeWeil.AR Filter Topology

variable {W : Coh} [W.Zonal] {E : Curve}

variable {D : Duo W E}

namespace Panel
variable (I : D.Panel)

/-- Moving block miss estimate, given anchors with enough rates. -/
private theorem moving_gap
    {ι : Type} [Fintype ι] (R : ι → E.Point KB)
    (hr : Function.Injective R) (hmem : ∀ i, R i ∈ E.labels)
    (J : ι → D.Panel) (z δ : ι → ℝ)
    (hd : ∀ i, 0 < δ i) (hs : D.L < ∑ i, δ i)
    {e : ℝ} (he : 0 < e) (he' : e < D.c) (hz : ∀ i, e + δ i ≤ z i)
    (ht : ∀ i, I.t + I.margin + δ i ≤ (J i).t)
    {X} (hx : W.Reg D.amb X) (ha : ∀ i, X ≤ (J i).block (R i) (z i))
    (m : Move E) :
    Tendsto (fun n => gap X (I.block (m.point n) e)) highFilter (𝓝 0) := by
  simp_rw [I.block_eq (m.mem _)]
  apply gap_small I.stair.nonempty X (fun r n => D.rect r.1 (m.point n) r.2 e)
  intro r hrow
  have hv := I.good.times r hrow
  refine anchor_gap (m := m) hx D.Ps R hr δ hd hs
    (fun n => D.reg_rect hv (m.mem n) ..) ?_ ?_
  · obtain ⟨q,hq⟩ := I.rounded r hrow
    rw [hq]
    exact (D.light r.1 hv q m).tensor (D.h.light m he he')
      (fun n => (D.v.reg_age hv).sup (D.v.reg (m.mem n) _))
      (fun _ => D.h.reg ..) (fun n => D.reg_rect hv (m.mem n) ..)
  intro i n F hm hr p hp s l hl heq
  exact PanelTheory.anchor (J i) (m.mem n) (hmem i) hv he (hd i) (hz i)
    ((add_le_add (I.bound _ hrow) le_rfl).trans (ht i))
    hx (ha i) hp s hm hr hl heq

private theorem force {X} (hx : W.Reg D.amb X)
    {e : ℝ} (he : 0 < e)
    (hg : ∀ m : Move E,
      Tendsto (fun n => gap X (I.block (m.point n) e)) highFilter (𝓝 0))
    {R} (hr : R ∈ E.labels) {h y z} (hh : h ∈ D.region) (hy : 0 ≤ y)
    (ht : D.B.nuLo * (h+y) + z < I.t) :
    X ≤ D.rect h R y z := by
  rcases le_or_gt z 0 with hz | hz
  · rw [rect, D.small_horizontal _ hz, D.cross_full' ((D.v.reg_age hh).sup (D.v.reg hr y)).le]
    exact hx.le
  let d := I.t - D.B.nuLo * (h+y)
  have hd : z < d := lt_sub_iff_add_lt'.mpr ht
  obtain ⟨k,hk⟩ := exists_nat_gt (d/e)
  refine cloud_forces hx (D.reg_rect hh hr y z) D.Ps k hr
    (sub_pos.mpr hd) (sub_le_self _ hz.le)
    (fun P => I.block P e) (fun _ h => I.reg_block h e) hg ?_
  intro P hP p hp F s l hr' hP' hl hc
  have hh' := PanelTheory.cloud I hr hP hh hy hz hd ((div_lt_iff₀ he).mp hk) he
    (by dsimp only [d]; linarith only)
    hp s hr' hP' hl hc
  exact hh'

end Panel

public instance provideForcing : ForceTheory where
  forces {W} _ {E} D := by
    intro T s d hd hs
    have Lpos : 0 < D.L := add_pos (mul_pos D.B.nuHi_pos D.v.apos) D.h.pos
    have hne : s.Nonempty := by
      by_contra h
      exact not_le_of_gt (show 0 < ∑ i ∈ s, d i from Lpos.trans hs)
        (by rw [Finset.not_nonempty_iff_eq_empty.mp h, Finset.sum_empty])
    let R (i : s) := i.val.val
    have hr : Function.Injective R :=
      Subtype.val_injective.comp Subtype.val_injective
    have hmem (i : E.dyadic) := E.dyadic_labels i.property
    have hs' : D.L < ∑ i : s, d i := by simpa [Finset.sum_attach] using hs
    obtain ⟨e,he,he',hd',hs''⟩ := slack _ (fun i : s => hd i i.property) hs' D.h.pos
    obtain ⟨I,hi,hie⟩ := exists_panel D (T+e) he
    choose J hj hje using fun i => exists_panel D (T+d i-e) he
    let K i := (J i).block i.val (d i)
    have hk i : W.Reg D.amb (K i) := (J i).reg_block (hmem i) _
    refine ⟨K,fun i _ => ⟨by rw [D.flag_zero]; exact (hk i).le, ?_⟩, ?_⟩
    · simpa only [hj i, hje i, sub_add_cancel] using (J i).barrier (hmem i) (d i)
    let X := s.inf' hne K
    have hx : W.Reg D.amb X := reg_inf' _ (fun i _ => hk i)
    have hgap := I.moving_gap R hr (fun i => hmem i) (fun i => J i)
      (fun i => d i) (fun i => d i - 3*e) hd' hs'' he he'
      (fun i => by linear_combination 2*he)
      (fun i => by rw [hi,hie,hj]; exact le_of_eq (by ring))
      hx (fun i => Finset.inf'_le _ i.property)
    intro Y hY i y z h hy hz hh ht
    rw [D.rect_eq]
    exact (Finset.le_inf' _ _ hY).trans (I.force hx he hgap (hmem i) hh hy
      (ht.trans_lt (by rw [hi]; exact lt_add_of_pos_right _ he)))

end OAI.NumberTheory.BSD.RADCOM.C04.Diagonal.Duo
