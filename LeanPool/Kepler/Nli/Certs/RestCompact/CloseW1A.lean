/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
module

public import LeanPool.Kepler.Nli.Certs.RestCompact.CombinatorsW0
public import LeanPool.Kepler.Nli.Certs.RestCompact.ConcavAA1Sound
public import LeanPool.Kepler.Nli.Certs.RestCompact.ConcavCerts0
public import LeanPool.Kepler.Nli.Certs.RestCompact.ConcavCerts3
public import LeanPool.Kepler.Nli.Certs.RestCompact.ConcavCerts5
public import LeanPool.Kepler.Nli.Engines.RestCompact.Analytic56Bridge

/-!
# Close W1A

Kepler.Nli.RestCompact.CloseW1A — Unconditional True-Standard-Three Closure
of W1 Group A (`nliTskRIBCYXUsym`, `nliTskIYOUOBFsym` via batched 6D->0D `ConcavAA1`,
plus `dX_box_pos_tsk`, `tBox_del_of_tsk`, `v4_fermat_cascade_5_gen`).

Trust: True Standard Three (`[propext, Classical.choice, Quot.sound]`), 0 `sorryAx`.
-/

@[expose] public section

namespace Kepler.Nli.RestCompact.CloseW1A

open Kepler.Text
open Kepler.Nli.Engines.OxCompact (CBox6 vec6 tBox qrToQ cOxIdx1 cOxIdx2 cOxIdx3 deltaXY)
open Kepler.Nli.Engines.RestCompact
open Kepler.NliBanks17 (nb17_two_hminus_bounds)
open Kepler.Nli.RestCompact.SharedW0
open Kepler.Nli.RestCompact.CombinatorsW0


private def deltaXInt (a1 a2 a3 a4 a5 a6 : Int) : Int :=
  a1 * a4 * (-a1 + a2 + a3 - a4 + a5 + a6) +
    a2 * a5 * (a1 - a2 + a3 + a4 - a5 + a6) +
    a3 * a6 * (a1 + a2 - a3 + a4 + a5 - a6) -
    a2 * a3 * a4 - a1 * a3 * a5 - a1 * a2 * a6 - a4 * a5 * a6

private theorem deltaX_div_scale {D : Nat} (hD : 0 < D) (a1 a2 a3 a4 a5 a6 : Int) :
    deltaX ((a1 : ℝ) / D) ((a2 : ℝ) / D) ((a3 : ℝ) / D) ((a4 : ℝ) / D) ((a5 : ℝ) / D) ((a6 : ℝ) / D)
      =
      ((deltaXInt a1 a2 a3 a4 a5 a6 : Int) : ℝ) / (D : ℝ) ^ 3 := by
  have hD0 : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hD.ne'
  unfold deltaX deltaXInt; push_cast; field_simp [hD0]

private def checkDeltaXCorners (l1 u1 l2 u2 l3 u3 l4 u4 l5 u5 l6 u6 : Int) : Bool :=
  [l1, u1].all fun a1 => [l2, u2].all fun a2 => [l3, u3].all fun a3 =>
  [l4, u4].all fun a4 => [l5, u5].all fun a5 => [l6, u6].all fun a6 =>
    decide (0 < deltaXInt a1 a2 a3 a4 a5 a6)

private theorem checkDeltaXCorners_sound {D : Nat} (hD : 0 < D) {l1 u1 l2 u2 l3 u3 l4 u4 l5 u5 l6 u6
  : Int}
    (hc : checkDeltaXCorners l1 u1 l2 u2 l3 u3 l4 u4 l5 u5 l6 u6 = true) :
    ∀ a1 a2 a3 a4 a5 a6 : ℝ,
      (a1 = (l1 : ℝ) / D ∨ a1 = (u1 : ℝ) / D) → (a2 = (l2 : ℝ) / D ∨ a2 = (u2 : ℝ) / D) →
      (a3 = (l3 : ℝ) / D ∨ a3 = (u3 : ℝ) / D) → (a4 = (l4 : ℝ) / D ∨ a4 = (u4 : ℝ) / D) →
      (a5 = (l5 : ℝ) / D ∨ a5 = (u5 : ℝ) / D) → (a6 = (l6 : ℝ) / D ∨ a6 = (u6 : ℝ) / D) →
      0 < deltaX a1 a2 a3 a4 a5 a6 := by
  simp only [checkDeltaXCorners, List.all_eq_true, List.mem_cons, List.not_mem_nil, or_false] at hc
  intro a1 a2 a3 a4 a5 a6 h1 h2 h3 h4 h5 h6
  have pick : ∀ {x : ℝ} {l u : Int}, (x = (l : ℝ) / D ∨ x = (u : ℝ) / D) → ∃ k : Int, (k = l ∨ k =
    u) ∧ x = (k : ℝ) / D :=
    fun {x} {l} {u} h => h.elim (fun e => ⟨l, Or.inl rfl, e⟩) (fun e => ⟨u, Or.inr rfl, e⟩)
  obtain ⟨k1, hk1, rfl⟩ := pick h1; obtain ⟨k2, hk2, rfl⟩ := pick h2; obtain ⟨k3, hk3, rfl⟩ := pick
    h3
  obtain ⟨k4, hk4, rfl⟩ := pick h4; obtain ⟨k5, hk5, rfl⟩ := pick h5; obtain ⟨k6, hk6, rfl⟩ := pick
    h6
  rw [deltaX_div_scale hD]
  have hpos : 0 < deltaXInt k1 k2 k3 k4 k5 k6 := of_decide_eq_true (hc k1 hk1 k2 hk2 k3 hk3 k4 hk4
    k5 hk5 k6 hk6)
  exact div_pos (by exact_mod_cast hpos) (by positivity)

/-! ## 0. Decidable Box Checkers & Concave-Corner `deltaXY > 0` for `Tsk` Boxes -/

private def qrLeRat (q : OxI.QR) (num : Int) (den : Nat) : Bool := decide (q.n * den ≤ num * (q.d +
  1))
private def ratLeQr (num : Int) (den : Nat) (q : OxI.QR) : Bool := decide (num * (q.d + 1) ≤ q.n *
  den)

private theorem qrLeRat_sound {q : OxI.QR} {num : Int} {den : Nat} (hd : 0 < den)
    (h : qrLeRat q num den = true) : (qrToQ q : ℝ) ≤ (num : ℝ) / den := by
  have h1 : q.n * den ≤ num * (q.d + 1) := of_decide_eq_true h
  rw [qrToQ_toR, div_le_div_iff₀ (by positivity) (by positivity)]
  exact_mod_cast h1

private theorem ratLeQr_sound {q : OxI.QR} {num : Int} {den : Nat} (hd : 0 < den)
    (h : ratLeQr num den q = true) : (num : ℝ) / den ≤ (qrToQ q : ℝ) := by
  have h1 : num * (q.d + 1) ≤ q.n * den := of_decide_eq_true h
  rw [qrToQ_toR, div_le_div_iff₀ (by positivity) (by positivity)]
  exact_mod_cast h1

private def checkBoxTsk (b : CBox6) (lo0N : Int) (lo0D : Nat) (hi0N : Int) (hi0D : Nat) : Bool :=
  ratLeQr lo0N lo0D (b.lo 0) && qrLeRat (b.hi 0) hi0N hi0D &&
  (List.finRange 6).all fun i => ratLeQr 2 1 (b.lo i) && (if i == 0 then true else qrLeRat (b.hi i)
    15397 6250)

private theorem checkBoxTsk_sound {b : CBox6} {lo0N hi0N : Int} {lo0D hi0D : Nat}
    (hloD : 0 < lo0D) (hhiD : 0 < hi0D) (h : checkBoxTsk b lo0N lo0D hi0N hi0D = true) :
    (lo0N : ℝ) / lo0D ≤ (qrToQ (b.lo 0) : ℝ) ∧ (qrToQ (b.hi 0) : ℝ) ≤ (hi0N : ℝ) / hi0D ∧
    (∀ i : Fin 6, (2 : ℝ) ≤ (qrToQ (b.lo i) : ℝ)) ∧
    (∀ i : Fin 6, i ≠ 0 → (qrToQ (b.hi i) : ℝ) ≤ 15397 / 6250) := by
  simp only [checkBoxTsk, Bool.and_eq_true, List.all_eq_true] at h
  refine ⟨ratLeQr_sound hloD h.1.1, qrLeRat_sound hhiD h.1.2, ?_, ?_⟩
  · intro i
    have hi := ratLeQr_sound (by norm_num) (h.2 i (List.mem_finRange i)).1
    norm_num at hi
    linarith
  · intro i hi
    have hc := (h.2 i (List.mem_finRange i)).2
    have hne : (i == 0) = false := beq_false_of_ne hi
    simp only [hne, Bool.false_eq_true, ↓reduceIte] at hc
    exact qrLeRat_sound (by norm_num) hc

private def checkBoxLm (lm : Fin 6 → Bool) (b : CBox6) : Bool :=
  (List.finRange 6).all fun i => if lm i then qrLeRat (b.hi i) 63 25 else ratLeQr 63 25 (b.lo i)

private theorem checkBoxLm_sound {cfg : RestFormulaCfg} {b : CBox6} (h : checkBoxLm cfg.lmMask b =
  true) :
    ∀ x : Fin 6 → ℝ, (tBox b).mem x → ∀ i : Fin 6, if cfg.lmMask i then x i ≤ 2 * h0 else 2 * h0 ≤ x
      i := fun x hx i => by
  simp only [checkBoxLm, List.all_eq_true] at h
  have hi := h i (List.mem_finRange i)
  have hxi := hx i; simp only [tBox] at hxi
  cases hm : cfg.lmMask i <;> simp only [hm, Bool.false_eq_true, ↓reduceIte] at hi ⊢
  · have h1 := ratLeQr_sound (by norm_num) hi; norm_num at h1; linarith [two_h0_rat]
  · have h1 := qrLeRat_sound (by norm_num) hi; norm_num at h1; linarith [two_h0_rat]

private def checkSubBox (b : CBox6) (loN : Fin 6 → Int) (loD : Fin 6 → Nat)
    (hiN : Fin 6 → Int) (hiD : Fin 6 → Nat) : Bool :=
  (List.finRange 6).all fun i =>
    decide (0 < loD i ∧ 0 < hiD i) && qrLeRat (b.lo i) (loN i) (loD i) && ratLeQr (hiN i) (hiD i)
      (b.hi i)

private theorem tBox_mem_of_check {b : CBox6} {loN hiN : Fin 6 → Int} {loD hiD : Fin 6 → Nat}
    (h : checkSubBox b loN loD hiN hiD = true)
    {x : Fin 6 → ℝ} (hx : ∀ i, (loN i : ℝ) / loD i ≤ x i ∧ x i ≤ (hiN i : ℝ) / hiD i) : (tBox b).mem
      x := by
  simp only [checkSubBox, List.all_eq_true, Bool.and_eq_true] at h
  intro i
  have hi := h i (List.mem_finRange i)
  obtain ⟨hD1, hD2⟩ := of_decide_eq_true hi.1.1
  exact ⟨le_trans (qrLeRat_sound hD1 hi.1.2) (hx i).1,
         le_trans (hx i).2 (ratLeQr_sound hD2 hi.2)⟩

private def checkPinWings (S : Finset (Fin 6)) (b : CBox6) : Bool :=
  (List.finRange 6).all fun i => if (i == 1 || i == 2 || i == 4 || i == 5) && !(i ∈ S) then qrLeRat
    (b.hi i) 2 1 else true

private theorem checkPinWings_sound {S : Finset (Fin 6)} {b : CBox6} (h : checkPinWings S b = true)
  :
    ∀ i : Fin 6, (i = 1 ∨ i = 2 ∨ i = 4 ∨ i = 5) → i ∉ S → (qrToQ (b.hi i) : ℝ) ≤ 2 := fun i hi hni
      => by
  simp only [checkPinWings, List.all_eq_true] at h
  have hc := h i (List.mem_finRange i)
  have hb : ((i == 1 || i == 2 || i == 4 || i == 5) && !decide (i ∈ S)) = true := by
    rcases hi with rfl | rfl | rfl | rfl <;> simp [hni]
  simp only [hb, ↓reduceIte] at hc; have := qrLeRat_sound (by norm_num) hc; norm_num at this;
    linarith

private theorem deltaX_concave_1 (x2 x3 x4 x5 x6 a b x : ℝ)
    (hx4 : 0 ≤ x4) (hax : a ≤ x) (hxb : x ≤ b) (hab : a < b) :
    min (deltaX a x2 x3 x4 x5 x6) (deltaX b x2 x3 x4 x5 x6) ≤ deltaX x x2 x3 x4 x5 x6 := by
  have hid : (b - a) * deltaX x x2 x3 x4 x5 x6 - (b - x) * deltaX a x2 x3 x4 x5 x6 -
      (x - a) * deltaX b x2 x3 x4 x5 x6 = x4 * (b - a) * (x - a) * (b - x) := by unfold deltaX; ring
  have hnn : 0 ≤ x4 * (b - a) * (x - a) * (b - x) := by
    have : 0 ≤ b - a := sub_nonneg.mpr hab.le; have : 0 ≤ x - a := sub_nonneg.mpr hax
    have : 0 ≤ b - x := sub_nonneg.mpr hxb; positivity
  nlinarith [min_le_left (deltaX a x2 x3 x4 x5 x6) (deltaX b x2 x3 x4 x5 x6),
             min_le_right (deltaX a x2 x3 x4 x5 x6) (deltaX b x2 x3 x4 x5 x6)]

private theorem deltaX_pos_box_4_8001_607 (x1 x2 x3 x4 x5 x6 : ℝ)
    (h1l : 4 ≤ x1) (h1h : x1 ≤ 8.001)
    (h2l : 4 ≤ x2) (h2h : x2 ≤ 6.07) (h3l : 4 ≤ x3) (h3h : x3 ≤ 6.07)
    (h4l : 4 ≤ x4) (h4h : x4 ≤ 6.07) (h5l : 4 ≤ x5) (h5h : x5 ≤ 6.07)
    (h6l : 4 ≤ x6) (h6h : x6 ≤ 6.07) : 0 < deltaX x1 x2 x3 x4 x5 x6 := by
  have hs2 : ∀ a1 a2 a3 a4 a5 a6 : ℝ, deltaX a1 a2 a3 a4 a5 a6 = deltaX a2 a3 a1 a5 a6 a4 := by
    intros; unfold deltaX; ring
  have hs3 : ∀ a1 a2 a3 a4 a5 a6 : ℝ, deltaX a1 a2 a3 a4 a5 a6 = deltaX a3 a1 a2 a6 a4 a5 := by
    intros; unfold deltaX; ring
  have hs4 : ∀ a1 a2 a3 a4 a5 a6 : ℝ, deltaX a1 a2 a3 a4 a5 a6 = deltaX a4 a3 a5 a1 a6 a2 := by
    intros; unfold deltaX; ring
  have hs5 : ∀ a1 a2 a3 a4 a5 a6 : ℝ, deltaX a1 a2 a3 a4 a5 a6 = deltaX a5 a1 a6 a2 a4 a3 := by
    intros; unfold deltaX; ring
  have hs6 : ∀ a1 a2 a3 a4 a5 a6 : ℝ, deltaX a1 a2 a3 a4 a5 a6 = deltaX a6 a2 a4 a3 a5 a1 := by
    intros; unfold deltaX; ring
  have step : ∀ a1 a2 a3 a4 a5 a6 : ℝ, (a1 = 4 ∨ a1 = 8.001) → (a2 = 4 ∨ a2 = 6.07) → (a3 = 4 ∨ a3 =
    6.07) →
      (a4 = 4 ∨ a4 = 6.07) → (a5 = 4 ∨ a5 = 6.07) → (a6 = 4 ∨ a6 = 6.07) → deltaX a1 a2 a3 a4 a5 a6
        > 0 := by
    have hc := checkDeltaXCorners_sound (D := 1000) (by norm_num)
      (by decide : checkDeltaXCorners 4000 8001 4000 6070 4000 6070 4000 6070 4000 6070 4000 6070 =
        true)
    intro a1 a2 a3 a4 a5 a6 h1 h2 h3 h4 h5 h6
    have hn4 : (4 : ℝ) = (4000 : Int) / (1000 : Nat) := by norm_num
    have hn8 : (8.001 : ℝ) = (8001 : Int) / (1000 : Nat) := by norm_num
    have hn6 : (6.07 : ℝ) = (6070 : Int) / (1000 : Nat) := by norm_num
    simp only [hn4, hn8, hn6] at h1 h2 h3 h4 h5 h6
    exact hc a1 a2 a3 a4 a5 a6 h1 h2 h3 h4 h5 h6
  have c6 : ∀ a1 a2 a3 a4 a5, (a1 = 4 ∨ a1 = 8.001) → (a2 = 4 ∨ a2 = 6.07) → (a3 = 4 ∨ a3 = 6.07) →
      (a4 = 4 ∨ a4 = 6.07) → (a5 = 4 ∨ a5 = 6.07) → deltaX a1 a2 a3 a4 a5 x6 > 0 := fun a1 a2 a3 a4
        a5 h1 h2 h3 h4 h5 => by
    rw [hs6]
    refine lt_of_lt_of_le (lt_min ?_ ?_)
      (deltaX_concave_1 _ _ _ _ _ 4 6.07 x6 (by rcases h3 with rfl | rfl <;> norm_num) h6l h6h
        (by norm_num))
    · rw [← hs6]
      exact step a1 a2 a3 a4 a5 4 h1 h2 h3 h4 h5 (Or.inl rfl)
    · rw [← hs6]
      exact step a1 a2 a3 a4 a5 6.07 h1 h2 h3 h4 h5 (Or.inr rfl)
  have c5 : ∀ a1 a2 a3 a4, (a1 = 4 ∨ a1 = 8.001) → (a2 = 4 ∨ a2 = 6.07) → (a3 = 4 ∨ a3 = 6.07) →
      (a4 = 4 ∨ a4 = 6.07) → deltaX a1 a2 a3 a4 x5 x6 > 0 := fun a1 a2 a3 a4 h1 h2 h3 h4 => by
    rw [hs5]
    refine lt_of_lt_of_le (lt_min ?_ ?_)
      (deltaX_concave_1 _ _ _ _ _ 4 6.07 x5 (by rcases h2 with rfl | rfl <;> norm_num) h5l h5h
        (by norm_num))
    · rw [← hs5]
      exact c6 a1 a2 a3 a4 4 h1 h2 h3 h4 (Or.inl rfl)
    · rw [← hs5]
      exact c6 a1 a2 a3 a4 6.07 h1 h2 h3 h4 (Or.inr rfl)
  have c4 : ∀ a1 a2 a3, (a1 = 4 ∨ a1 = 8.001) → (a2 = 4 ∨ a2 = 6.07) → (a3 = 4 ∨ a3 = 6.07) →
      deltaX a1 a2 a3 x4 x5 x6 > 0 := fun a1 a2 a3 h1 h2 h3 => by
    rw [hs4]; exact lt_of_lt_of_le (lt_min (by rw [← hs4]; exact c5 a1 a2 a3 4 h1 h2 h3 (Or.inl
      rfl))
      (by rw [← hs4]; exact c5 a1 a2 a3 6.07 h1 h2 h3 (Or.inr rfl)))
      (deltaX_concave_1 _ _ _ _ _ 4 6.07 x4 (by rcases h1 with rfl | rfl <;> norm_num) h4l h4h (by
        norm_num))
  have c3 : ∀ a1 a2, (a1 = 4 ∨ a1 = 8.001) → (a2 = 4 ∨ a2 = 6.07) → deltaX a1 a2 x3 x4 x5 x6 > 0 :=
    fun a1 a2 h1 h2 => by
    rw [hs3]; exact lt_of_lt_of_le (lt_min (by rw [← hs3]; exact c4 a1 a2 4 h1 h2 (Or.inl rfl))
      (by rw [← hs3]; exact c4 a1 a2 6.07 h1 h2 (Or.inr rfl)))
      (deltaX_concave_1 _ _ _ _ _ 4 6.07 x3 (by linarith) h3l h3h (by norm_num))
  have c2 : ∀ a1, (a1 = 4 ∨ a1 = 8.001) → deltaX a1 x2 x3 x4 x5 x6 > 0 := fun a1 h1 => by
    rw [hs2]; exact lt_of_lt_of_le (lt_min (by rw [← hs2]; exact c3 a1 4 h1 (Or.inl rfl))
      (by rw [← hs2]; exact c3 a1 6.07 h1 (Or.inr rfl)))
      (deltaX_concave_1 _ _ _ _ _ 4 6.07 x2 (by linarith) h2l h2h (by norm_num))
  exact lt_of_lt_of_le (lt_min (c2 4 (Or.inl rfl)) (c2 8.001 (Or.inr rfl)))
    (deltaX_concave_1 x2 x3 x4 x5 x6 4 8.001 x1 (by linarith) h1l h1h (by norm_num))

theorem dX_box_pos_tsk {x : Fin 6 → ℝ}
    (h0l : (2 : ℝ) ≤ x 0) (h0h : x 0 ≤ 22627417 / 8000000)
    (hw : ∀ i : Fin 6, i ≠ 0 → (2 : ℝ) ≤ x i ∧ x i ≤ 15397 / 6250) :
    0 < deltaXY x := by
  unfold deltaXY
  have hwsq : ∀ i : Fin 6, i ≠ 0 → 4 ≤ x i * x i ∧ x i * x i ≤ 6.07 := fun i hi => by
    have h := hw i hi; exact ⟨by nlinarith only [h.1], by nlinarith only [h.1, h.2]⟩
  exact deltaX_pos_box_4_8001_607 (x 0 * x 0) (x 1 * x 1) (x 2 * x 2) (x 3 * x 3) (x 4 * x 4) (x 5 *
    x 5)
    (by nlinarith only [h0l]) (by nlinarith only [h0l, h0h]) (hwsq 1 (by decide)).1 (hwsq 1 (by
      decide)).2 (hwsq 2 (by decide)).1 (hwsq 2 (by decide)).2
    (hwsq 3 (by decide)).1 (hwsq 3 (by decide)).2 (hwsq 4 (by decide)).1 (hwsq 4 (by decide)).2
    (hwsq 5 (by decide)).1 (hwsq 5 (by decide)).2

theorem tBox_del_of_tsk {b : CBox6}
    (h0l : (2 : ℝ) ≤ (qrToQ (b.lo 0) : ℝ)) (h0h : (qrToQ (b.hi 0) : ℝ) ≤ 22627417 / 8000000)
    (hlo : ∀ i : Fin 6, i ≠ 0 → (2 : ℝ) ≤ (qrToQ (b.lo i) : ℝ))
    (hhi : ∀ i : Fin 6, i ≠ 0 → (qrToQ (b.hi i) : ℝ) ≤ 15397 / 6250) :
    ∀ x : Fin 6 → ℝ, (tBox b).mem x → 0 < deltaXY x := fun _ hx =>
  dX_box_pos_tsk (le_trans h0l (hx 0).1) (le_trans (hx 0).2 h0h)
    (fun i hi => ⟨le_trans (hlo i hi) (hx i).1, le_trans (hx i).2 (hhi i hi)⟩)

private theorem v4_fermat_run (cfg : RestFormulaCfg) (y1 lo4 hiw : ℝ)
    (hlo4 : 2 ≤ lo4) (hhiw2 : 2 ≤ hiw) (hlo4_hiw : lo4 ≤ hiw) (hhiw_hm : hiw ≤ 2 * hminus)
    (h1l : 2 ≤ y1) (h1h : y1 ≤ 22627417 / 8000000)
    (hlm0 : if cfg.lmMask 0 then y1 ≤ 2 * h0 else 2 * h0 ≤ y1)
    (hlm_w : cfg.lmMask 1 = true ∧ cfg.lmMask 2 = true ∧ cfg.lmMask 3 = true ∧
      cfg.lmMask 4 = true ∧ cfg.lmMask 5 = true) :
    let loA : Fin 6 → ℝ := fun i => if i = 0 then y1 else if i = 3 then lo4 else 2
    ∀ (S : Finset (Fin 6)), 0 ∉ S →
      (∀ k ∈ S, ∀ a2 a3 a4 a5 a6,
        (if (1 : Fin 6) ∈ S then 2 ≤ a2 ∧ a2 ≤ hiw else a2 = 2) →
        (if (2 : Fin 6) ∈ S then 2 ≤ a3 ∧ a3 ≤ hiw else a3 = 2) →
        (if (3 : Fin 6) ∈ S then lo4 ≤ a4 ∧ a4 ≤ hiw else a4 = lo4) →
        (if (4 : Fin 6) ∈ S then 2 ≤ a5 ∧ a5 ≤ hiw else a5 = 2) →
        (if (5 : Fin 6) ∈ S then 2 ≤ a6 ∧ a6 ≤ hiw else a6 = 2) →
        vec6 y1 a2 a3 a4 a5 a6 k = loA k → 0 < restGamma4F cfg (vec6 y1 a2 a3 a4 a5 a6)) →
      (∀ a2 a3 a4 a5 a6,
        (if (1 : Fin 6) ∈ S then 2 < a2 ∧ a2 ≤ hiw else a2 = 2) →
        (if (2 : Fin 6) ∈ S then 2 < a3 ∧ a3 ≤ hiw else a3 = 2) →
        (if (3 : Fin 6) ∈ S then lo4 < a4 ∧ a4 ≤ hiw else a4 = lo4) →
        (if (4 : Fin 6) ∈ S then 2 < a5 ∧ a5 ≤ hiw else a5 = 2) →
        (if (5 : Fin 6) ∈ S then 2 < a6 ∧ a6 ≤ hiw else a6 = 2) →
        0 < restGamma4F cfg (vec6 y1 a2 a3 a4 a5 a6) ∨ (∃ k ∈ S, 0 < restDerivTarget k cfg (vec6 y1
          a2 a3 a4 a5 a6))) →
      ∀ a2 a3 a4 a5 a6,
        (if (1 : Fin 6) ∈ S then 2 ≤ a2 ∧ a2 ≤ hiw else a2 = 2) →
        (if (2 : Fin 6) ∈ S then 2 ≤ a3 ∧ a3 ≤ hiw else a3 = 2) →
        (if (3 : Fin 6) ∈ S then lo4 ≤ a4 ∧ a4 ≤ hiw else a4 = lo4) →
        (if (4 : Fin 6) ∈ S then 2 ≤ a5 ∧ a5 ≤ hiw else a5 = 2) →
        (if (5 : Fin 6) ∈ S then 2 ≤ a6 ∧ a6 ≤ hiw else a6 = 2) →
        0 < restGamma4F cfg (vec6 y1 a2 a3 a4 a5 a6) := by
  intro loA
  have hvec (z : Fin 6 → ℝ) : z = vec6 (z 0) (z 1) (z 2) (z 3) (z 4) (z 5) := by
    funext i
    fin_cases i <;> rfl
  intro S h0S hfaces hbulk a2 a3 a4 a5 a6 ha2 ha3 ha4 ha5 ha6
  let hi : Fin 6 → ℝ := fun i => if i = 0 then y1 else if i ∈ S then hiw else loA i
  have hdel_z : ∀ z : Fin 6 → ℝ, (∀ i, loA i ≤ z i ∧ z i ≤ hi i) → 0 < deltaXY z := fun z hz => by
    have hz0 : z 0 = y1 := le_antisymm (by simpa [hi] using (hz 0).2) (by simpa [loA] using (hz
      0).1)
    exact dX_box_pos_tsk (by linarith) (by linarith) fun i hi0 => by
      have hzi := hz i; by_cases hi0' : i = 0
      · exact absurd hi0' hi0
      · simp only [loA, hi, ite_eq_right hi0'] at hzi
        exact ⟨by split_ifs at hzi <;> linarith, by split_ifs at hzi <;> linarith
          [two_hminus_hi_rat]⟩
  have hpos_z : ∀ z : Fin 6 → ℝ, (∀ i, loA i ≤ z i ∧ z i ≤ hi i) → ∀ i, 0 < z i := fun z hz i =>
    by
    have hzi := (hz i).1; rcases fin6_cases i with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only
      [loA, Fin.reduceEq, ↓reduceIte] at hzi <;> linarith
  have hlm_z : ∀ z : Fin 6 → ℝ, (∀ i, loA i ≤ z i ∧ z i ≤ hi i) → ∀ i, if cfg.lmMask i then z i ≤
    2 * h0 else 2 * h0 ≤ z i := fun z hz i => by
    have hz0 : z 0 = y1 := le_antisymm (by simpa [hi] using (hz 0).2) (by simpa [loA] using (hz
      0).1)
    have hzi := (hz i).2
    by_cases hi0 : i = 0
    · subst hi0; rwa [hz0]
    · have hi_w : cfg.lmMask i = true := by
        fin_cases i
        · exact absurd rfl hi0
        · exact hlm_w.1
        · exact hlm_w.2.1
        · exact hlm_w.2.2.1
        · exact hlm_w.2.2.2.1
        · exact hlm_w.2.2.2.2
      simp only [loA, hi, ite_eq_right hi0] at hzi
      simp only [hi_w, ↓reduceIte]
      split_ifs at hzi <;> linarith [two_hminus_lt_two_h0]
  have hcoord : ∀ {z : Fin 6 → ℝ} (hz : ∀ i, loA i ≤ z i ∧ z i ≤ hi i) (i : Fin 6), i ≠ 0 →
      if i ∈ S then loA i ≤ z i ∧ z i ≤ hiw else z i = loA i := fun hz i hi0 => by
    have hzi := hz i; by_cases hS : i ∈ S <;> simp only [hi, hi0, hS, ↓reduceIte] at hzi ⊢
    · exact hzi
    · exact le_antisymm hzi.2 hzi.1
  have hcoord_gt : ∀ {z : Fin 6 → ℝ} (hz : ∀ i, loA i ≤ z i ∧ z i ≤ hi i) (hgt : ∀ k ∈ S, loA k <
    z k) (i : Fin 6), i ≠ 0 →
      if i ∈ S then loA i < z i ∧ z i ≤ hiw else z i = loA i := fun hz hgt i hi0 => by
    have hzi := hz i; by_cases hS : i ∈ S <;> simp only [hi, hi0, hS, ↓reduceIte] at hzi ⊢
    · exact ⟨hgt i hS, hzi.2⟩
    · exact le_antisymm hzi.2 hzi.1
  have hres := pos_of_downward_fermat_left (S := S) (a := loA) (b := hi) (G := fun _ => False)
    (restGamma4F_continuousOn cfg (fun z hz i => hpos_z z (fun j => hz j (Set.mem_univ j)) i)
      (fun z hz => hdel_z z (fun j => hz j (Set.mem_univ j))))
    (fun _ _ _ _ _ h => False.elim h)
    (fun k hkS z hz hzk => by
      have hz0 : z 0 = y1 := le_antisymm (by simpa [hi] using (hz 0).2) (by simpa [loA] using (hz
        0).1)
      have hzeq : z = vec6 y1 (z 1) (z 2) (z 3) (z 4) (z 5) := by rw [← hz0]; exact hvec z
      rw [hzeq] at hzk ⊢
      exact Or.inl (hfaces k hkS (z 1) (z 2) (z 3) (z 4) (z 5)
        (by simpa [loA] using hcoord hz 1 (by decide)) (by simpa [loA] using hcoord hz 2 (by
          decide))
        (by simpa [loA] using hcoord hz 3 (by decide)) (by simpa [loA] using hcoord hz 4 (by
          decide))
        (by simpa [loA] using hcoord hz 5 (by decide)) hzk))
    (fun z hz hgt => by
      have hz0 : z 0 = y1 := le_antisymm (by simpa [hi] using (hz 0).2) (by simpa [loA] using (hz
        0).1)
      have hzeq : z = vec6 y1 (z 1) (z 2) (z 3) (z 4) (z 5) := by rw [← hz0]; exact hvec z
      rcases hbulk (z 1) (z 2) (z 3) (z 4) (z 5)
        (by simpa [loA] using hcoord_gt hz hgt 1 (by decide))
        (by simpa [loA] using hcoord_gt hz hgt 2 (by decide))
        (by simpa [loA] using hcoord_gt hz hgt 3 (by decide))
        (by simpa [loA] using hcoord_gt hz hgt 4 (by decide))
        (by simpa [loA] using hcoord_gt hz hgt 5 (by decide)) with hF | ⟨k, hkS, hD⟩
      · exact Or.inl (by rwa [hzeq])
      · have hlmk : cfg.lmMask k = true := by
          rcases fin6_cases k with rfl | rfl | rfl | rfl | rfl | rfl
          · exact absurd hkS h0S
          · exact hlm_w.1
          · exact hlm_w.2.1
          · exact hlm_w.2.2.1
          · exact hlm_w.2.2.2.1
          · exact hlm_w.2.2.2.2
        exact Or.inr (Or.inr ⟨k, hkS, restDerivTarget k cfg z / Real.sqrt (deltaXY z),
          restGamma4F_hasDerivWithinAt_axis k cfg z (hpos_z z hz) (hdel_z z hz) (hlm_z z hz) (fun
            h => by rw [hlmk] at h; cases h),
          div_pos (by rwa [hzeq]) (Real.sqrt_pos.mpr (hdel_z z hz))⟩))
    (vec6 y1 a2 a3 a4 a5 a6) (fun i => by
      rcases fin6_cases i with rfl | rfl | rfl | rfl | rfl | rfl
      · simp [loA, hi, vec6]
      · by_cases hS : (1 : Fin 6) ∈ S <;> simp [loA, hi, vec6, hS] at ha2 ⊢ <;> simp [ha2]
      · by_cases hS : (2 : Fin 6) ∈ S <;> simp [loA, hi, vec6, hS] at ha3 ⊢ <;> simp [ha3]
      · by_cases hS : (3 : Fin 6) ∈ S <;> simp [loA, hi, vec6, hS] at ha4 ⊢ <;> simp [ha4]
      · by_cases hS : (4 : Fin 6) ∈ S <;> simp [loA, hi, vec6, hS] at ha5 ⊢ <;> simp [ha5]
      · by_cases hS : (5 : Fin 6) ∈ S <;> simp [loA, hi, vec6, hS] at ha6 ⊢ <;> simp [ha6])
  exact hres.resolve_right False.elim
-- y4 = lo4 layer (4-wing cascade)

private theorem v4_fermat_lower_face (cfg : RestFormulaCfg) (y1 lo4 hiw : ℝ)
    (hlo4 : 2 ≤ lo4) (hhiw2 : 2 ≤ hiw) (hlo4_hiw : lo4 ≤ hiw) (hhiw_hm : hiw ≤ 2 * hminus)
    (h1l : 2 ≤ y1) (h1h : y1 ≤ 22627417 / 8000000)
    (hlm0 : if cfg.lmMask 0 then y1 ≤ 2 * h0 else 2 * h0 ≤ y1)
    (hlm_w : cfg.lmMask 1 = true ∧ cfg.lmMask 2 = true ∧ cfg.lmMask 3 = true ∧
      cfg.lmMask 4 = true ∧ cfg.lmMask 5 = true)
    (hfbase : 0 < restGamma4F cfg (vec6 y1 2 2 lo4 2 2))
    (hf6 : ∀ y6, 2 < y6 → y6 ≤ hiw →
      0 < restGamma4F cfg (vec6 y1 2 2 lo4 2 y6) ∨ 0 < restDerivTarget 5 cfg (vec6 y1 2 2 lo4 2 y6))
    (hf56 : ∀ y5 y6, 2 < y5 → y5 ≤ hiw → 2 < y6 → y6 ≤ hiw →
      0 < restGamma4F cfg (vec6 y1 2 2 lo4 y5 y6) ∨ (∃ k ∈ ({4, 5} : Finset (Fin 6)), 0 <
        restDerivTarget k cfg (vec6 y1 2 2 lo4 y5 y6)))
    (hf36 : ∀ y3 y6, 2 < y3 → y3 ≤ hiw → 2 < y6 → y6 ≤ hiw →
      0 < restGamma4F cfg (vec6 y1 2 y3 lo4 2 y6) ∨ (∃ k ∈ ({2, 5} : Finset (Fin 6)), 0 <
        restDerivTarget k cfg (vec6 y1 2 y3 lo4 2 y6)))
    (hf35 : ∀ y3 y5, 2 < y3 → y3 ≤ hiw → 2 < y5 → y5 ≤ hiw →
      0 < restGamma4F cfg (vec6 y1 2 y3 lo4 y5 2) ∨ (∃ k ∈ ({2, 4} : Finset (Fin 6)), 0 <
        restDerivTarget k cfg (vec6 y1 2 y3 lo4 y5 2)))
    (hf356 : ∀ y3 y5 y6, 2 < y3 → y3 ≤ hiw → 2 < y5 → y5 ≤ hiw → 2 < y6 → y6 ≤ hiw →
      0 < restGamma4F cfg (vec6 y1 2 y3 lo4 y5 y6) ∨ (∃ k ∈ ({2, 4, 5} : Finset (Fin 6)), 0 <
        restDerivTarget k cfg (vec6 y1 2 y3 lo4 y5 y6)))
    (hf2356 : ∀ y2 y3 y5 y6, 2 < y2 → y2 ≤ hiw → 2 < y3 → y3 ≤ hiw → 2 < y5 → y5 ≤ hiw → 2 < y6 → y6
      ≤ hiw →
      0 < restGamma4F cfg (vec6 y1 y2 y3 lo4 y5 y6) ∨ (∃ k ∈ ({1, 2, 4, 5} : Finset (Fin 6)), 0 <
        restDerivTarget k cfg (vec6 y1 y2 y3 lo4 y5 y6))) :
    (∀ y6, 2 ≤ y6 → y6 ≤ hiw → 0 < restGamma4F cfg (vec6 y1 2 2 lo4 2 y6)) ∧
    (∀ y5 y6, 2 ≤ y5 → y5 ≤ hiw →
      2 ≤ y6 → y6 ≤ hiw →
      0 < restGamma4F cfg (vec6 y1 2 2 lo4 y5 y6)) ∧
    (∀ y3 y6, 2 ≤ y3 → y3 ≤ hiw →
      2 ≤ y6 → y6 ≤ hiw →
      0 < restGamma4F cfg (vec6 y1 2 y3 lo4 2 y6)) ∧
    (∀ y3 y5, 2 ≤ y3 → y3 ≤ hiw → 2 ≤ y5 → y5 ≤ hiw →
      0 < restGamma4F cfg (vec6 y1 2 y3 lo4 y5 2)) ∧
    (∀ y3 y5 y6, 2 ≤ y3 → y3 ≤ hiw → 2 ≤ y5 → y5 ≤ hiw →
      2 ≤ y6 → y6 ≤ hiw →
      0 < restGamma4F cfg (vec6 y1 2 y3 lo4 y5 y6)) ∧
    (∀ y2 y3 y5 y6, 2 ≤ y2 → y2 ≤ hiw → 2 ≤ y3 → y3 ≤ hiw → 2 ≤ y5 → y5 ≤ hiw →
      2 ≤ y6 → y6 ≤ hiw →
      0 < restGamma4F cfg (vec6 y1 y2 y3 lo4 y5 y6)) := by
  have hP_v4 : ∀ p, (p = cOxIdx1 ∨ p = cOxIdx2 ∨ p = cOxIdx3) → ∀ x, 0 < restGamma4F cfg (permAct p
    x) → 0 < restGamma4F cfg x :=
    fun p hp x h => by rwa [restGamma4F_perm_V4 cfg p hp x] at h
  have hrun := v4_fermat_run cfg y1 lo4 hiw hlo4 hhiw2 hlo4_hiw hhiw_hm h1l h1h hlm0 hlm_w
  have c5 : ∀ y6, 2 ≤ y6 → y6 ≤ hiw → 0 < restGamma4F cfg (vec6 y1 2 2 lo4 2 y6) := fun y6 h6l h6h
    =>
    hrun {5} (by decide)
      (fun k hk _ _ _ _ _ h1 h2 h3 h4 _ hzk => by
        simp only [Finset.mem_singleton] at hk
        subst k
        dsimp only [vec6] at hzk
        rw [h1, h2, h3, h4, hzk]
        exact hfbase)
      (fun _ _ _ _ a6 h1 h2 h3 h4 h5 => by
        simp only [Fin.isValue, Finset.mem_singleton] at h1 h2 h3 h4 h5
        rw [h1, h2, h3, h4]; exact (hf6 a6 h5.1 h5.2).imp id fun hD => ⟨5,
          by simp, hD⟩)
      2 2 lo4 2 y6 (by simp) (by simp) (by simp) (by simp) (by simpa using ⟨h6l, h6h⟩)
  have c4 : ∀ y5, 2 ≤ y5 → y5 ≤ hiw → 0 < restGamma4F cfg (vec6 y1 2 2 lo4 y5 2) := fun y5 h5l h5h
    =>
    hP_v4 cOxIdx1 (Or.inl rfl) _ (by rw [permAct_cOxIdx1_vec6]; exact c5 y5 h5l h5h)
  have c2 : ∀ y3, 2 ≤ y3 → y3 ≤ hiw → 0 < restGamma4F cfg (vec6 y1 2 y3 lo4 2 2) := fun y3 h3l h3h
    =>
    hP_v4 cOxIdx2 (Or.inr (Or.inl rfl)) _ (by rw [permAct_cOxIdx2_vec6]; exact c5 y3 h3l h3h)
  have c45 : ∀ y5 y6, 2 ≤ y5 → y5 ≤ hiw → 2 ≤ y6 → y6 ≤ hiw → 0 < restGamma4F cfg (vec6 y1 2 2 lo4
    y5 y6) := fun y5 y6 h5l h5h h6l h6h =>
    hrun {4, 5} (by decide)
      (fun k hk _ _ _ a5 a6 h1 h2 h3 h4 h5 hzk => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hk
        simp only [Fin.isValue, Finset.mem_insert, Finset.mem_singleton] at h1 h2 h3 h4 h5
        rw [h1, h2, h3]
        rcases hk with rfl | rfl <;> dsimp only [vec6] at hzk <;> rw [hzk]
        · exact c5 a6 h5.1 h5.2
        · exact c4 a5 h4.1 h4.2)
      (fun _ _ _ a5 a6 h1 h2 h3 h4 h5 => by
        simp only [Fin.isValue, Finset.mem_insert, Finset.mem_singleton] at h1 h2 h3 h4 h5
        rw [h1, h2, h3]
        exact hf56 a5
          a6 h4.1 h4.2 h5.1 h5.2)
      2 2 lo4 y5 y6 (by simp) (by simp) (by simp) (by simpa using ⟨h5l, h5h⟩) (by simpa using ⟨h6l,
        h6h⟩)
  have c25 : ∀ y3 y6, 2 ≤ y3 → y3 ≤ hiw → 2 ≤ y6 → y6 ≤ hiw → 0 < restGamma4F cfg (vec6 y1 2 y3 lo4
    2 y6) := fun y3 y6 h3l h3h h6l h6h =>
    hrun {2, 5} (by decide)
      (fun k hk _ a3 _ _ a6 h1 h2 h3 h4 h5 hzk => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hk
        simp only [Fin.isValue, Finset.mem_insert, Finset.mem_singleton] at h1 h2 h3 h4 h5
        rw [h1, h3, h4]
        rcases hk with rfl | rfl <;> dsimp only [vec6] at hzk <;> rw [hzk]
        · exact c5 a6 h5.1 h5.2
        · exact c2 a3 h2.1 h2.2)
      (fun _ a3 _ _ a6 h1 h2 h3 h4 h5 => by
        simp only [Fin.isValue, Finset.mem_insert, Finset.mem_singleton] at h1 h2 h3 h4 h5
        rw [h1, h3, h4]
        exact hf36 a3
          a6 h2.1 h2.2 h5.1 h5.2)
      2 y3 lo4 2 y6 (by simp) (by simpa using ⟨h3l, h3h⟩) (by simp) (by simp) (by simpa using ⟨h6l,
        h6h⟩)
  have c24 : ∀ y3 y5, 2 ≤ y3 → y3 ≤ hiw → 2 ≤ y5 → y5 ≤ hiw → 0 < restGamma4F cfg (vec6 y1 2 y3 lo4
    y5 2) := fun y3 y5 h3l h3h h5l h5h =>
    hrun {2, 4} (by decide)
      (fun k hk _ a3 _ a5 _ h1 h2 h3 h4 h5 hzk => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hk
        simp only [Fin.isValue, Finset.mem_insert, Finset.mem_singleton] at h1 h2 h3 h4 h5
        rw [h1, h3, h5]
        rcases hk with rfl | rfl <;> dsimp only [vec6] at hzk <;> rw [hzk]
        · exact c4 a5 h4.1 h4.2
        · exact c2 a3 h2.1 h2.2)
      (fun _ a3 _ a5 _ h1 h2 h3 h4 h5 => by
        simp only [Fin.isValue, Finset.mem_insert, Finset.mem_singleton] at h1 h2 h3 h4 h5
        rw [h1, h3, h5]
        exact hf35 a3
          a5 h2.1 h2.2 h4.1 h4.2)
      2 y3 lo4 y5 2 (by simp) (by simpa using ⟨h3l, h3h⟩) (by simp) (by simpa using ⟨h5l, h5h⟩) (by
        simp)
  have c245 : ∀ y3 y5 y6, 2 ≤ y3 → y3 ≤ hiw → 2 ≤ y5 → y5 ≤ hiw → 2 ≤ y6 → y6 ≤ hiw → 0 <
    restGamma4F cfg (vec6 y1 2 y3 lo4 y5 y6) :=
    fun y3 y5 y6 h3l h3h h5l h5h h6l h6h =>
    hrun {2, 4, 5} (by decide)
      (fun k hk _ a3 _ a5 a6 h1 h2 h3 h4 h5 hzk => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hk
        simp only [Fin.isValue, Finset.mem_insert, Finset.mem_singleton] at h1 h2 h3 h4 h5
        rw [h1, h3]
        rcases hk with rfl | rfl | rfl <;> dsimp only [vec6] at hzk <;> rw [hzk]
        · exact c45 a5 a6 h4.1 h4.2 h5.1 h5.2
        · exact c25 a3 a6 h2.1 h2.2 h5.1 h5.2
        · exact c24 a3 a5 h2.1 h2.2 h4.1 h4.2)
      (fun _ a3 _ a5 a6 h1 h2 h3 h4 h5 => by
        simp only [Fin.isValue, Finset.mem_insert, Finset.mem_singleton] at h1 h2 h3 h4 h5
        rw [h1, h3]
        exact hf356 a3 a5
          a6 h2.1 h2.2 h4.1 h4.2 h5.1 h5.2)
      2 y3 lo4 y5 y6 (by simp) (by simpa using ⟨h3l, h3h⟩) (by simp) (by simpa using ⟨h5l, h5h⟩) (by
        simpa using ⟨h6l, h6h⟩)
  have hy4eq : ∀ y2 y3 y5 y6, 2 ≤ y2 → y2 ≤ hiw → 2 ≤ y3 → y3 ≤ hiw → 2 ≤ y5 → y5 ≤ hiw → 2 ≤ y6 →
    y6 ≤ hiw →
      0 < restGamma4F cfg (vec6 y1 y2 y3 lo4 y5 y6) := fun y2 y3 y5 y6 h2l h2h h3l h3h h5l h5h h6l
        h6h =>
    hrun {1, 2, 4, 5} (by decide)
      (fun k hk a2 a3 _ a5 a6 h1 h2 h3 h4 h5 hzk => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hk
        simp only [Fin.isValue, Finset.mem_insert, Finset.mem_singleton] at h1 h2 h3 h4 h5
        rw [h3]
        rcases hk with rfl | rfl | rfl | rfl <;> dsimp only [vec6] at hzk <;> rw [hzk]
        · exact c245 a3 a5 a6 h2.1 h2.2 h4.1 h4.2 h5.1 h5.2
        · exact hP_v4 cOxIdx1 (Or.inl rfl) _ (by
            rw [permAct_cOxIdx1_vec6]
            exact c245 a2 a6 a5 h1.1 h1.2 h5.1 h5.2 h4.1 h4.2)
        · exact hP_v4 cOxIdx2 (Or.inr (Or.inl rfl)) _ (by
            rw [permAct_cOxIdx2_vec6]
            exact c245 a6 a2 a3 h5.1 h5.2 h1.1 h1.2 h2.1 h2.2)
        · exact hP_v4 cOxIdx3 (Or.inr (Or.inr rfl)) _ (by
            rw [permAct_cOxIdx3_vec6]
            exact c245 a5 a3 a2 h4.1 h4.2 h2.1 h2.2 h1.1 h1.2))
      (fun a2 a3 _ a5 a6 h1 h2 h3 h4 h5 => by
        simp only [Fin.isValue, Finset.mem_insert, Finset.mem_singleton] at h1 h2 h3 h4 h5
        rw [h3]
        exact hf2356 a2 a3 a5
          a6 h1.1 h1.2 h2.1 h2.2 h4.1 h4.2 h5.1 h5.2)
      y2 y3 lo4 y5 y6 (by simpa using ⟨h2l, h2h⟩) (by simpa using ⟨h3l, h3h⟩) (by simp) (by simpa
        using ⟨h5l, h5h⟩) (by simpa using ⟨h6l, h6h⟩)
  exact ⟨c5, c45, c25, c24, c245, hy4eq⟩

/-- General 5-wing `{1,2,3,4,5}` `V4` downward-Fermat cascade with arbitrary lower bound `lo4 ≥ 2`
on `y4` and arbitrary upper bound `hiw ≤ 2*hminus` on all 5 wings. -/
theorem v4_fermat_cascade_5_gen (cfg : RestFormulaCfg) (y1 lo4 hiw : ℝ)
    (hlo4 : 2 ≤ lo4) (hhiw2 : 2 ≤ hiw) (hlo4_hiw : lo4 ≤ hiw) (hhiw_hm : hiw ≤ 2 * hminus)
    (h1l : 2 ≤ y1) (h1h : y1 ≤ 22627417 / 8000000)
    (hlm0 : if cfg.lmMask 0 then y1 ≤ 2 * h0 else 2 * h0 ≤ y1)
    (hlm_w : cfg.lmMask 1 = true ∧ cfg.lmMask 2 = true ∧ cfg.lmMask 3 = true ∧
      cfg.lmMask 4 = true ∧ cfg.lmMask 5 = true)
    (hfbase : 0 < restGamma4F cfg (vec6 y1 2 2 lo4 2 2))
    (hf6 : ∀ y6, 2 < y6 → y6 ≤ hiw →
      0 < restGamma4F cfg (vec6 y1 2 2 lo4 2 y6) ∨ 0 < restDerivTarget 5 cfg (vec6 y1 2 2 lo4 2 y6))
    (hf56 : ∀ y5 y6, 2 < y5 → y5 ≤ hiw → 2 < y6 → y6 ≤ hiw →
      0 < restGamma4F cfg (vec6 y1 2 2 lo4 y5 y6) ∨ (∃ k ∈ ({4, 5} : Finset (Fin 6)), 0 <
        restDerivTarget k cfg (vec6 y1 2 2 lo4 y5 y6)))
    (hf36 : ∀ y3 y6, 2 < y3 → y3 ≤ hiw → 2 < y6 → y6 ≤ hiw →
      0 < restGamma4F cfg (vec6 y1 2 y3 lo4 2 y6) ∨ (∃ k ∈ ({2, 5} : Finset (Fin 6)), 0 <
        restDerivTarget k cfg (vec6 y1 2 y3 lo4 2 y6)))
    (hf35 : ∀ y3 y5, 2 < y3 → y3 ≤ hiw → 2 < y5 → y5 ≤ hiw →
      0 < restGamma4F cfg (vec6 y1 2 y3 lo4 y5 2) ∨ (∃ k ∈ ({2, 4} : Finset (Fin 6)), 0 <
        restDerivTarget k cfg (vec6 y1 2 y3 lo4 y5 2)))
    (hf356 : ∀ y3 y5 y6, 2 < y3 → y3 ≤ hiw → 2 < y5 → y5 ≤ hiw → 2 < y6 → y6 ≤ hiw →
      0 < restGamma4F cfg (vec6 y1 2 y3 lo4 y5 y6) ∨ (∃ k ∈ ({2, 4, 5} : Finset (Fin 6)), 0 <
        restDerivTarget k cfg (vec6 y1 2 y3 lo4 y5 y6)))
    (hf2356 : ∀ y2 y3 y5 y6, 2 < y2 → y2 ≤ hiw → 2 < y3 → y3 ≤ hiw → 2 < y5 → y5 ≤ hiw → 2 < y6 → y6
      ≤ hiw →
      0 < restGamma4F cfg (vec6 y1 y2 y3 lo4 y5 y6) ∨ (∃ k ∈ ({1, 2, 4, 5} : Finset (Fin 6)), 0 <
        restDerivTarget k cfg (vec6 y1 y2 y3 lo4 y5 y6)))
    (hf4 : ∀ y4, lo4 < y4 → y4 ≤ hiw →
      0 < restGamma4F cfg (vec6 y1 2 2 y4 2 2) ∨ 0 < restDerivTarget 3 cfg (vec6 y1 2 2 y4 2 2))
    (hf46 : ∀ y4 y6, lo4 < y4 → y4 ≤ hiw → 2 < y6 → y6 ≤ hiw →
      0 < restGamma4F cfg (vec6 y1 2 2 y4 2 y6) ∨ (∃ k ∈ ({3, 5} : Finset (Fin 6)), 0 <
        restDerivTarget k cfg (vec6 y1 2 2 y4 2 y6)))
    (hf456 : ∀ y4 y5 y6, lo4 < y4 → y4 ≤ hiw → 2 < y5 → y5 ≤ hiw → 2 < y6 → y6 ≤ hiw →
      0 < restGamma4F cfg (vec6 y1 2 2 y4 y5 y6) ∨ (∃ k ∈ ({3, 4, 5} : Finset (Fin 6)), 0 <
        restDerivTarget k cfg (vec6 y1 2 2 y4 y5 y6)))
    (hf346 : ∀ y3 y4 y6, 2 < y3 → y3 ≤ hiw → lo4 < y4 → y4 ≤ hiw → 2 < y6 → y6 ≤ hiw →
      0 < restGamma4F cfg (vec6 y1 2 y3 y4 2 y6) ∨ (∃ k ∈ ({2, 3, 5} : Finset (Fin 6)), 0 <
        restDerivTarget k cfg (vec6 y1 2 y3 y4 2 y6)))
    (hf345 : ∀ y3 y4 y5, 2 < y3 → y3 ≤ hiw → lo4 < y4 → y4 ≤ hiw → 2 < y5 → y5 ≤ hiw →
      0 < restGamma4F cfg (vec6 y1 2 y3 y4 y5 2) ∨ (∃ k ∈ ({2, 3, 4} : Finset (Fin 6)), 0 <
        restDerivTarget k cfg (vec6 y1 2 y3 y4 y5 2)))
    (hf3456 : ∀ y3 y4 y5 y6, 2 < y3 → y3 ≤ hiw → lo4 < y4 → y4 ≤ hiw → 2 < y5 → y5 ≤ hiw → 2 < y6 →
      y6 ≤ hiw →
      0 < restGamma4F cfg (vec6 y1 2 y3 y4 y5 y6) ∨ (∃ k ∈ ({2, 3, 4, 5} : Finset (Fin 6)), 0 <
        restDerivTarget k cfg (vec6 y1 2 y3 y4 y5 y6)))
    (hf23456 : ∀ y2 y3 y4 y5 y6, 2 < y2 → y2 ≤ hiw → 2 < y3 → y3 ≤ hiw → lo4 < y4 → y4 ≤ hiw →
      2 < y5 → y5 ≤ hiw → 2 < y6 → y6 ≤ hiw →
      0 < restGamma4F cfg (vec6 y1 y2 y3 y4 y5 y6) ∨ (∃ k ∈ ({1, 2, 3, 4, 5} : Finset (Fin 6)), 0 <
        restDerivTarget k cfg (vec6 y1 y2 y3 y4 y5 y6))) :
    ∀ y2 y3 y4 y5 y6 : ℝ,
      2 ≤ y2 → y2 ≤ hiw → 2 ≤ y3 → y3 ≤ hiw → lo4 ≤ y4 → y4 ≤ hiw →
      2 ≤ y5 → y5 ≤ hiw → 2 ≤ y6 → y6 ≤ hiw →
      0 < restGamma4F cfg (vec6 y1 y2 y3 y4 y5 y6) := by
  have hP_v4 : ∀ p, (p = cOxIdx1 ∨ p = cOxIdx2 ∨ p = cOxIdx3) → ∀ x, 0 < restGamma4F cfg (permAct p
    x) → 0 < restGamma4F cfg x :=
    fun p hp x h => by rwa [restGamma4F_perm_V4 cfg p hp x] at h
  have hrun := v4_fermat_run cfg y1 lo4 hiw hlo4 hhiw2 hlo4_hiw hhiw_hm h1l h1h hlm0 hlm_w
  obtain ⟨c5, c45, c25, c24, c245, hy4eq⟩ :=
    v4_fermat_lower_face cfg y1 lo4 hiw hlo4 hhiw2 hlo4_hiw hhiw_hm h1l h1h hlm0 hlm_w
      hfbase hf6 hf56 hf36 hf35 hf356 hf2356
  -- y4-free layer (7 canonical faces)
  have c3 : ∀ y4, lo4 ≤ y4 → y4 ≤ hiw → 0 < restGamma4F cfg (vec6 y1 2 2 y4 2 2) := fun y4 h4l h4h
    =>
    hrun {3} (by decide)
      (fun k hk _ _ _ _ _ h1 h2 _ h4 h5 hzk => by
        simp only [Finset.mem_singleton] at hk
        subst k
        dsimp only [vec6] at hzk
        rw [h1, h2, hzk, h4, h5]
        exact hfbase)
      (fun _ _ a4 _ _ h1 h2 h3 h4 h5 => by
        simp only [Fin.isValue, Finset.mem_singleton] at h1 h2 h3 h4 h5
        rw [h1, h2, h4, h5]; exact (hf4 a4 h3.1 h3.2).imp id fun hD => ⟨3,
          by simp, hD⟩)
      2 2 y4 2 2 (by simp) (by simp) (by simpa using ⟨h4l, h4h⟩) (by simp) (by simp)
  have c35 : ∀ y4 y6, lo4 ≤ y4 → y4 ≤ hiw → 2 ≤ y6 → y6 ≤ hiw → 0 < restGamma4F cfg (vec6 y1 2 2 y4
    2 y6) := fun y4 y6 h4l h4h h6l h6h =>
    hrun {3, 5} (by decide)
      (fun k hk _ _ a4 _ a6 h1 h2 h3 h4 h5 hzk => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hk
        simp only [Fin.isValue, Finset.mem_insert, Finset.mem_singleton] at h1 h2 h3 h4 h5
        rw [h1, h2, h4]
        rcases hk with rfl | rfl <;> dsimp only [vec6] at hzk <;> rw [hzk]
        · exact c5 a6 h5.1 h5.2
        · exact c3 a4 h3.1 h3.2)
      (fun _ _ a4 _ a6 h1 h2 h3 h4 h5 => by
        simp only [Fin.isValue, Finset.mem_insert, Finset.mem_singleton] at h1 h2 h3 h4 h5
        rw [h1, h2, h4]
        exact hf46 a4
          a6 h3.1 h3.2 h5.1 h5.2)
      2 2 y4 2 y6 (by simp) (by simp) (by simpa using ⟨h4l, h4h⟩) (by simp) (by simpa using ⟨h6l,
        h6h⟩)
  have c34 : ∀ y4 y5, lo4 ≤ y4 → y4 ≤ hiw → 2 ≤ y5 → y5 ≤ hiw → 0 < restGamma4F cfg (vec6 y1 2 2 y4
    y5 2) := fun y4 y5 h4l h4h h5l h5h =>
    hP_v4 cOxIdx1 (Or.inl rfl) _ (by rw [permAct_cOxIdx1_vec6]; exact c35 y4 y5 h4l h4h h5l h5h)
  have c23 : ∀ y3 y4, 2 ≤ y3 → y3 ≤ hiw → lo4 ≤ y4 → y4 ≤ hiw → 0 < restGamma4F cfg (vec6 y1 2 y3 y4
    2 2) := fun y3 y4 h3l h3h h4l h4h =>
    hP_v4 cOxIdx2 (Or.inr (Or.inl rfl)) _ (by
      rw [permAct_cOxIdx2_vec6]
      exact c35 y4 y3 h4l h4h h3l h3h)
  have c345 : ∀ y4 y5 y6, lo4 ≤ y4 → y4 ≤ hiw → 2 ≤ y5 → y5 ≤ hiw → 2 ≤ y6 → y6 ≤ hiw → 0 <
    restGamma4F cfg (vec6 y1 2 2 y4 y5 y6) :=
    fun y4 y5 y6 h4l h4h h5l h5h h6l h6h =>
    hrun {3, 4, 5} (by decide)
      (fun k hk _ _ a4 a5 a6 h1 h2 h3 h4 h5 hzk => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hk
        simp only [Fin.isValue, Finset.mem_insert, Finset.mem_singleton] at h1 h2 h3 h4 h5
        rw [h1, h2]
        rcases hk with rfl | rfl | rfl <;> dsimp only [vec6] at hzk <;> rw [hzk]
        · exact c45 a5 a6 h4.1 h4.2 h5.1 h5.2
        · exact c35 a4 a6 h3.1 h3.2 h5.1 h5.2
        · exact c34 a4 a5 h3.1 h3.2 h4.1 h4.2)
      (fun _ _ a4 a5 a6 h1 h2 h3 h4 h5 => by
        simp only [Fin.isValue, Finset.mem_insert, Finset.mem_singleton] at h1 h2 h3 h4 h5
        rw [h1, h2]
        exact hf456 a4 a5
          a6 h3.1 h3.2 h4.1 h4.2 h5.1 h5.2)
      2 2 y4 y5 y6 (by simp) (by simp) (by simpa using ⟨h4l, h4h⟩) (by simpa using ⟨h5l, h5h⟩) (by
        simpa using ⟨h6l, h6h⟩)
  have c235 : ∀ y3 y4 y6, 2 ≤ y3 → y3 ≤ hiw → lo4 ≤ y4 → y4 ≤ hiw → 2 ≤ y6 → y6 ≤ hiw → 0 <
    restGamma4F cfg (vec6 y1 2 y3 y4 2 y6) :=
    fun y3 y4 y6 h3l h3h h4l h4h h6l h6h =>
    hrun {2, 3, 5} (by decide)
      (fun k hk _ a3 a4 _ a6 h1 h2 h3 h4 h5 hzk => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hk
        simp only [Fin.isValue, Finset.mem_insert, Finset.mem_singleton] at h1 h2 h3 h4 h5
        rw [h1, h4]
        rcases hk with rfl | rfl | rfl <;> dsimp only [vec6] at hzk <;> rw [hzk]
        · exact c35 a4 a6 h3.1 h3.2 h5.1 h5.2
        · exact c25 a3 a6 h2.1 h2.2 h5.1 h5.2
        · exact c23 a3 a4 h2.1 h2.2 h3.1 h3.2)
      (fun _ a3 a4 _ a6 h1 h2 h3 h4 h5 => by
        simp only [Fin.isValue, Finset.mem_insert, Finset.mem_singleton] at h1 h2 h3 h4 h5
        rw [h1, h4]
        exact hf346 a3 a4
          a6 h2.1 h2.2 h3.1 h3.2 h5.1 h5.2)
      2 y3 y4 2 y6 (by simp) (by simpa using ⟨h3l, h3h⟩) (by simpa using ⟨h4l, h4h⟩) (by simp) (by
        simpa using ⟨h6l, h6h⟩)
  have c234 : ∀ y3 y4 y5, 2 ≤ y3 → y3 ≤ hiw → lo4 ≤ y4 → y4 ≤ hiw → 2 ≤ y5 → y5 ≤ hiw → 0 <
    restGamma4F cfg (vec6 y1 2 y3 y4 y5 2) :=
    fun y3 y4 y5 h3l h3h h4l h4h h5l h5h =>
    hrun {2, 3, 4} (by decide)
      (fun k hk _ a3 a4 a5 _ h1 h2 h3 h4 h5 hzk => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hk
        simp only [Fin.isValue, Finset.mem_insert, Finset.mem_singleton] at h1 h2 h3 h4 h5
        rw [h1, h5]
        rcases hk with rfl | rfl | rfl <;> dsimp only [vec6] at hzk <;> rw [hzk]
        · exact c34 a4 a5 h3.1 h3.2 h4.1 h4.2
        · exact c24 a3 a5 h2.1 h2.2 h4.1 h4.2
        · exact c23 a3 a4 h2.1 h2.2 h3.1 h3.2)
      (fun _ a3 a4 a5 _ h1 h2 h3 h4 h5 => by
        simp only [Fin.isValue, Finset.mem_insert, Finset.mem_singleton] at h1 h2 h3 h4 h5
        rw [h1, h5]
        exact hf345 a3 a4
          a5 h2.1 h2.2 h3.1 h3.2 h4.1 h4.2)
      2 y3 y4 y5 2 (by simp) (by simpa using ⟨h3l, h3h⟩) (by simpa using ⟨h4l, h4h⟩) (by simpa using
        ⟨h5l, h5h⟩) (by simp)
  have c2345 : ∀ y3 y4 y5 y6, 2 ≤ y3 → y3 ≤ hiw → lo4 ≤ y4 → y4 ≤ hiw → 2 ≤ y5 → y5 ≤ hiw → 2 ≤ y6 →
    y6 ≤ hiw →
      0 < restGamma4F cfg (vec6 y1 2 y3 y4 y5 y6) := fun y3 y4 y5 y6 h3l h3h h4l h4h h5l h5h h6l h6h
        =>
    hrun {2, 3, 4, 5} (by decide)
      (fun k hk _ a3 a4 a5 a6 h1 h2 h3 h4 h5 hzk => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hk
        simp only [Fin.isValue, Finset.mem_insert, Finset.mem_singleton] at h1 h2 h3 h4 h5
        rw [h1]
        rcases hk with rfl | rfl | rfl | rfl <;> dsimp only [vec6] at hzk <;> rw [hzk]
        · exact c345 a4 a5 a6 h3.1 h3.2 h4.1 h4.2 h5.1 h5.2
        · exact c245 a3 a5 a6 h2.1 h2.2 h4.1 h4.2 h5.1 h5.2
        · exact c235 a3 a4 a6 h2.1 h2.2 h3.1 h3.2 h5.1 h5.2
        · exact c234 a3 a4 a5 h2.1 h2.2 h3.1 h3.2 h4.1 h4.2)
      (fun _ a3 a4 a5 a6 h1 h2 h3 h4 h5 => by
        simp only [Fin.isValue, Finset.mem_insert, Finset.mem_singleton] at h1 h2 h3 h4 h5
        rw [h1]
        exact hf3456 a3 a4 a5
          a6 h2.1 h2.2 h3.1 h3.2 h4.1 h4.2 h5.1 h5.2)
      2 y3 y4 y5 y6 (by simp) (by simpa using ⟨h3l, h3h⟩) (by simpa using ⟨h4l, h4h⟩) (by simpa
        using ⟨h5l, h5h⟩) (by simpa using ⟨h6l, h6h⟩)
  intro y2 y3 y4 y5 y6 h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h
  exact hrun {1, 2, 3, 4, 5} (by decide)
    (fun k hk a2 a3 a4 a5 a6 h1 h2 h3 h4 h5 hzk => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk
      simp only [Fin.isValue, Finset.mem_insert, Finset.mem_singleton] at h1 h2 h3 h4 h5
      rcases hk with rfl | rfl | rfl | rfl | rfl <;> dsimp only [vec6] at hzk <;> rw [hzk]
      · exact c2345 a3 a4 a5 a6 h2.1 h2.2 h3.1 h3.2 h4.1 h4.2 h5.1 h5.2
      · exact hP_v4 cOxIdx1 (Or.inl rfl) _ (by
          rw [permAct_cOxIdx1_vec6]
          exact c2345 a2 a4 a6 a5 h1.1 h1.2 h3.1 h3.2 h5.1 h5.2 h4.1 h4.2)
      · exact hy4eq a2 a3 a5 a6 h1.1 h1.2 h2.1 h2.2 h4.1 h4.2 h5.1 h5.2
      · exact hP_v4 cOxIdx2 (Or.inr (Or.inl rfl)) _ (by
          rw [permAct_cOxIdx2_vec6]
          exact c2345 a6 a4 a2 a3 h5.1 h5.2 h3.1 h3.2 h1.1 h1.2 h2.1 h2.2)
      · exact hP_v4 cOxIdx3 (Or.inr (Or.inr rfl)) _ (by
          rw [permAct_cOxIdx3_vec6]
          exact c2345 a5 a4 a3 a2 h4.1 h4.2 h3.1 h3.2 h2.1 h2.2 h1.1 h1.2))
    (fun a2 a3 a4 a5 a6 h1 h2 h3 h4 h5 => by
      simp only [Fin.isValue, Finset.mem_insert, Finset.mem_singleton] at h1 h2 h3 h4 h5
      exact hf23456 a2 a3 a4 a5 a6 h1.1 h1.2 h2.1 h2.2 h3.1 h3.2 h4.1 h4.2 h5.1 h5.2)
    y2 y3 y4 y5 y6 (by simpa using ⟨h2l, h2h⟩) (by simpa using ⟨h3l, h3h⟩) (by simpa using ⟨h4l,
      h4h⟩) (by simpa using ⟨h5l, h5h⟩) (by simpa using ⟨h6l, h6h⟩)

private theorem fermat_v4_norad2_face_eval_noMC_analytic (cfg : RestFormulaCfg) (S : Finset (Fin 6))
    (ords : List (Fin 6 × Fin 6))
    (specs : List RestDagSpec) (root : CBox6) (tree : RestTree)
    (hchk : checkRestTreeAnalytic56 (specs.map RestDagSpec.toAnalytic) [] ords .v4 root tree = true)
    (hnoMC : restTreeNoMonoConcave tree = true)
    (hS_sub : ∀ k ∈ S, k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5)
    (hpin : ∀ i : Fin 6, (i = 1 ∨ i = 2 ∨ i = 4 ∨ i = 5) → i ∉ S → (qrToQ (root.hi i) : ℝ) ≤ 2)
    (hlm_v4 : cfg.lmMask 1 = true ∧ cfg.lmMask 2 = true ∧ cfg.lmMask 4 = true ∧ cfg.lmMask 5 = true)
    (hspecs_ok : ∀ s ∈ specs, (∃ k ∈ S, s = .deriv k cfg) ∨ s = .gamma4 cfg)
    (hord_inv : ∀ p : Fin 6 → Fin 6, (p = cOxIdx1 ∨ p = cOxIdx2 ∨ p = cOxIdx3) →
      ∀ x : Fin 6 → ℝ, (∃ q ∈ ords, permAct p x q.1 < permAct p x q.2) → (∃ q ∈ ords, x q.1 < x
        q.2))
    (hlo : ∀ i : Fin 6, (2 : ℝ) ≤ (qrToQ (root.lo i) : ℝ))
    (hdel : ∀ x : Fin 6 → ℝ, (tBox root).mem x → 0 < deltaXY x)
    (hlm_root : ∀ s ∈ specs, match s with
      | .gamma4 cfg' => ∀ x : Fin 6 → ℝ, (tBox root).mem x → ∀ i : Fin 6,
          if cfg'.lmMask i then x i ≤ 2 * h0 else 2 * h0 ≤ x i
      | _ => True) :
    ∀ x : Fin 6 → ℝ, (tBox root).mem x → (∀ k ∈ S, 2 < x k) →
      ((.gamma4 cfg ∈ specs ∧ 0 < restGamma4F cfg x) ∨
       (∃ k ∈ S, 0 < restDerivTarget k cfg x) ∨
       (∃ q ∈ ords, x q.1 < x q.2)) := by
  let Goal : (Fin 6 → ℝ) → Prop := fun x =>
    (∃ k ∈ S, x k ≤ 2) ∨
    ((.gamma4 cfg ∈ specs ∧ 0 < restGamma4F cfg x) ∨ (∃ k ∈ S, 0 < restDerivTarget k cfg x) ∨ (∃ q ∈
      ords, x q.1 < x q.2))
  have hsym_step : ∀ p : Fin 6 → Fin 6, (p = cOxIdx1 ∨ p = cOxIdx2 ∨ p = cOxIdx3) →
      ∀ x : Fin 6 → ℝ, (tBox root).mem x → (tBox root).mem (permAct p x) → Goal (permAct p x) → Goal
        x := by
    intro p hp x _ hpx hGp
    by_cases hpres : ∀ k ∈ S, p k ∈ S
    · rcases hGp with ⟨k, hkS, hle⟩ | ⟨hmem, hF⟩ | ⟨k, hkS, hD⟩ | hord
      · exact Or.inl ⟨p k, hpres k hkS, hle⟩
      · exact Or.inr (Or.inl ⟨hmem, by rwa [restGamma4F_perm_V4 cfg p hp x] at hF⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨p k, hpres k hkS, by
          rwa [restDerivTarget_perm_V4_all k cfg p hp (fun i => by rcases hp with rfl | rfl | rfl
            <;> fin_cases i <;> simp [cOxIdx1, cOxIdx2, cOxIdx3, vec6, hlm_v4.1, hlm_v4.2.1,
            hlm_v4.2.2.1, hlm_v4.2.2.2]) x] at hD⟩))
      · exact Or.inr (Or.inr (Or.inr (hord_inv p hp x hord)))
    · push Not at hpres; obtain ⟨k, hkS, hpk_not⟩ := hpres
      have hp_invol : ∀ i : Fin 6, p (p i) = i := fun i => by rcases hp with rfl | rfl | rfl <;>
        fin_cases i <;> rfl
      have hpk_wing : p k = 1 ∨ p k = 2 ∨ p k = 4 ∨ p k = 5 := by
        rcases hS_sub k hkS with rfl | rfl | rfl | rfl | rfl <;> rcases hp with rfl | rfl | rfl <;>
          first | (simp [cOxIdx1, cOxIdx2, cOxIdx3, vec6]; done) | exact absurd hkS hpk_not
      have hpx_pk := (hpx (p k)).2
      rw [show permAct p x (p k) = x k by unfold permAct; rw [hp_invol k]] at hpx_pk
      exact Or.inl ⟨k, hkS, le_trans hpx_pk (hpin (p k) hpk_wing hpk_not)⟩
  have hmain := restSpec_tree_sound_goal_noMC_analytic specs [] ords .v4 root tree Goal hchk hnoMC
    (fun h => absurd rfl h) (tBox_pos_of_ge2 hlo) hdel
    (fun s hs => by
      have := hlm_root s hs
      cases s with
      | gamma4 _ => exact this
      | deriv _ _ => trivial
      | _ => rcases hspecs_ok _ hs with ⟨_, _, h⟩ | h <;> cases h)
    (fun x _ htg => by
      rcases htg with ⟨F, hFmem, hFpos⟩ | ⟨_, hcg, _⟩ | hord
      · obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hFmem
        rcases hspecs_ok s hs with ⟨k, hkS, rfl⟩ | rfl
        · exact Or.inr (Or.inr (Or.inl ⟨k, hkS, hFpos⟩))
        · exact Or.inr (Or.inl ⟨hs, hFpos⟩)
      · cases hcg
      · exact Or.inr (Or.inr (Or.inr hord)))
    ⟨hsym_step cOxIdx1 (Or.inl rfl), hsym_step cOxIdx2 (Or.inr (Or.inl rfl)), hsym_step cOxIdx3
      (Or.inr (Or.inr rfl))⟩
  intro x hx hgt
  rcases hmain x hx (fun h => absurd rfl h) with ⟨k, hkS, hle⟩ | hrest
  · exact absurd (hgt k hkS) (not_lt.mpr hle)
  · exact hrest

private theorem eval_v4_noMC_tsk (cfg : RestFormulaCfg) (S : Finset (Fin 6))
    (specs : List RestDagSpec) (box : CBox6) (tree : RestTree)
    (hok : checkRestTreeAnalytic56 (specs.map RestDagSpec.toAnalytic) [] [] .v4 box tree = true)
    (hnoMC : restTreeNoMonoConcave tree = true)
    (hS : ∀ k ∈ S, k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5)
    (hpin : ∀ i : Fin 6, (i = 1 ∨ i = 2 ∨ i = 4 ∨ i = 5) → i ∉ S → (qrToQ (box.hi i) : ℝ) ≤ 2)
    (hlm_v4 : cfg.lmMask 1 = true ∧ cfg.lmMask 2 = true ∧ cfg.lmMask 4 = true ∧ cfg.lmMask 5 = true)
    (hs : ∀ s ∈ specs, (∃ k ∈ S, s = .deriv k cfg) ∨ s = .gamma4 cfg)
    (h0l : (2 : ℝ) ≤ (qrToQ (box.lo 0) : ℝ)) (h0h : (qrToQ (box.hi 0) : ℝ) ≤ 22627417 / 8000000)
    (hlo : ∀ i : Fin 6, (2 : ℝ) ≤ (qrToQ (box.lo i) : ℝ))
    (hhi : ∀ i : Fin 6, i ≠ 0 → (qrToQ (box.hi i) : ℝ) ≤ 15397 / 6250)
    (hlm_box : ∀ s ∈ specs, match s with
      | .gamma4 cfg' => ∀ x : Fin 6 → ℝ, (tBox box).mem x → ∀ i : Fin 6, if cfg'.lmMask i then x i ≤
        2 * h0 else 2 * h0 ≤ x i
      | _ => True)
    (x : Fin 6 → ℝ) (hx : (tBox box).mem x) (hgt : ∀ k ∈ S, 2 < x k) :
    0 < restGamma4F cfg x ∨ (∃ k ∈ S, 0 < restDerivTarget k cfg x) := by
  rcases fermat_v4_norad2_face_eval_noMC_analytic cfg S [] specs box tree hok hnoMC hS hpin hlm_v4
    hs
    (fun _ _ _ ⟨_, h, _⟩ => by cases h) hlo (tBox_del_of_tsk h0l h0h (fun i _ => hlo i) hhi) hlm_box
      x hx hgt with ⟨_, hF⟩ | hD | ⟨_, ho, _⟩
  · exact Or.inl hF
  · exact Or.inr hD
  · cases ho

private theorem eval_g4_v4_tsk (cfg : RestFormulaCfg) (sym : SymGroupKind) (box : CBox6) (tree :
  RestTree)
    (hok : checkRestTreeAnalytic56 [.gamma4 cfg] [] [] sym box tree = true)
    (hbt : checkBoxTsk box 2 1 22627417 8000000 = true) (hlm : checkBoxLm cfg.lmMask box = true)
    (x : Fin 6 → ℝ) (hx : (tBox box).mem x) : 0 < restGamma4F cfg x := by
  obtain ⟨h0l, h0h, hlo, hhi⟩ := checkBoxTsk_sound (by norm_num) (by norm_num) hbt
  have hp : ∀ p, (p = cOxIdx1 ∨ p = cOxIdx2 ∨ p = cOxIdx3) →
      ∀ z, RestTreeGoal [restGamma4F cfg] [] [] (permAct p z) → RestTreeGoal [restGamma4F cfg] [] []
        z := fun p hp z hz => by
    rcases hz with ⟨F, hF, hFp⟩ | ⟨_, hcg, _⟩ | ⟨_, ho, _⟩
    · simp only [List.mem_singleton] at hF; subst hF
      exact Or.inl ⟨_, List.mem_singleton.mpr rfl, by rwa [restGamma4F_perm_V4 cfg p hp z] at hFp⟩
    · cases hcg
    · cases ho
  have hsym : SymInvariant sym (RestTreeGoal [restGamma4F cfg] [] []) := by
    cases sym with
    | id => trivial
    | v4 => exact ⟨hp cOxIdx1 (Or.inl rfl), hp cOxIdx2 (Or.inr (Or.inl rfl)), hp cOxIdx3 (Or.inr
      (Or.inr rfl))⟩
    | z2_12_45 => exact hp cOxIdx1 (Or.inl rfl)
    | z2_14_25 => exact hp cOxIdx2 (Or.inr (Or.inl rfl))
    | z2_15_24 => exact hp cOxIdx3 (Or.inr (Or.inr rfl))
  rcases restGamma4_tree_sound_analytic cfg [] [] sym box tree hok (fun h => absurd rfl h)
    (tBox_pos_of_ge2 hlo)
    (tBox_del_of_tsk (by norm_num at h0l; linarith) h0h (fun i _ => hlo i) hhi)
    (checkBoxLm_sound hlm) hsym x hx (fun h => absurd rfl h) with ⟨F, hF, hFp⟩ | ⟨_, hcg, _⟩ | ⟨_,
      ho, _⟩
  · simp only [List.mem_singleton] at hF; subst hF; exact hFp
  · cases hcg
  · cases ho

/-! ## 3. `nliTskRIBCYXUsym` & `nliTskIYOUOBFsym` (Batched 6D->0D `ConcavAA1`) -/

private noncomputable def cfgTsk (b0 : Bool) : RestFormulaCfg :=
  ⟨⟨1, 0⟩, vec6 b0 true true true true true, ⟨0, 0⟩, ⟨0, 0⟩, false⟩

private theorem cfgTsk_eq (b0 : Bool) (y1 y2 y3 y4 y5 y6 : ℝ) :
    restGamma4F (cfgTsk b0) (vec6 y1 y2 y3 y4 y5 y6) = gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun := by
  unfold restGamma4F cfgTsk; simp only [vec6, qrToQ_toR, Bool.false_eq_true, ↓reduceIte]; norm_num

section TargetAConcav

open OxI
open Kepler.Nli.Engines.OxCompact (qrVal boxSplitLeft boxSplitRight)
open Kepler.Nli.RestCompact.ConcavAA1

private def q2 : QR := ⟨2, 0⟩
private def q2001 : QR := ⟨2001, 999⟩
private def qHmHi : QR := ⟨15397, 6249⟩
private def qHp : QR := ⟨6627, 2499⟩
private def qS8Hi : QR := ⟨22627417, 7999999⟩
private def qG1 : QR := ⟨1, 0⟩
private def q0 : QR := ⟨0, 0⟩
private def ribSymBox : CBox6 := ⟨vec6 q2 q2 q2 q2 q2 q2, vec6 qHmHi qHmHi qHmHi qHmHi qHmHi qHmHi⟩
private def ribBox : CBox6 := ⟨vec6 q2001 q2 q2 q2 q2 q2, vec6 qHmHi qHmHi qHmHi qHmHi qHmHi qHmHi⟩
private def ribLm : Fin 6 → Bool := vec6 true true true true true true
private def iyoBox : CBox6 := ⟨vec6 qHp q2001 q2 q2 q2 q2, vec6 qS8Hi qHmHi qHmHi qHmHi qHmHi qHmHi⟩
private def iyoLm : Fin 6 → Bool := vec6 false true true true true true

private theorem concav_step_eq {gQ : QR} {lm : Fin 6 → Bool} {cB cC : QR} {ax : Fin 6}
    {b bp blo bhi : CBox6}
    (hpos : ∀ i : Fin 6, 0 < (qrVal (b.lo i) : ℝ))
    (hd2 : D2Slot1OK gQ (fun i => lm (tetInv ax i)) (tetPerm ax 0) cB bp)
    (hlo : ∀ x, (tBox blo).mem x → 0 < restGamma4Target ⟨gQ, lm, cB, cC, false⟩ x)
    (hhi : ∀ x, (tBox bhi).mem x → 0 < restGamma4Target ⟨gQ, lm, cB, cC, false⟩ x)
    (hbp : ∀ i : Fin 6, bp.lo i = (permBox (tetInv ax) b).lo i ∧ bp.hi i = (permBox (tetInv ax)
      b).hi i)
    (hblo : ∀ i : Fin 6, blo.lo i = (pinBox b ax false).lo i ∧ blo.hi i = (pinBox b ax false).hi i)
    (hbhi : ∀ i : Fin 6, bhi.lo i = (pinBox b ax true).lo i ∧ bhi.hi i = (pinBox b ax true).hi i) :
    ∀ x, (tBox b).mem x → 0 < restGamma4Target ⟨gQ, lm, cB, cC, false⟩ x :=
  concav_step_of_ok hpos
    (d2Slot1_of_sub (fun i => by rw [← (hbp i).1, ← (hbp i).2]; exact ⟨le_rfl, le_rfl⟩) hd2)
    (fun x hx => hlo x fun i => by
      simp only [tBox] at hx ⊢
      rw [(hblo i).1, (hblo i).2]
      exact hx i)
    (fun x hx => hhi x fun i => by
      simp only [tBox] at hx ⊢
      rw [(hbhi i).1, (hbhi i).2]
      exact hx i)

private theorem rib_sym_d2_ok : D2Slot1OK qG1 ribLm 1 q0 ribSymBox := by
  have hlm : ribLm 0 = ribLm 2 ∧ ribLm 0 = ribLm 3 ∧ ribLm 0 = ribLm 5 := ⟨rfl, rfl, rfl⟩
  have hb : (qrVal q0 : ℝ) = 0 ∨ ((1 : Fin 6) = 1 ∨ (1 : Fin 6) = 4) := Or.inr (Or.inl rfl)
  have h0000 := d2Slot1_of_v4_orbits q2 qHmHi q2 qHmHi q2 ⟨27897, 12499⟩ ⟨52897, 24999⟩ hlm hb
    (d2Slot1_of_tree ConcavCerts0.rib_0000_0000) (d2Slot1_of_tree ConcavCerts0.rib_0000_0001)
    (d2Slot1_of_tree ConcavCerts0.rib_0000_0011) (d2Slot1_of_tree ConcavCerts0.rib_0000_0101)
    (d2Slot1_of_tree ConcavCerts0.rib_0000_0110) (d2Slot1_of_tree ConcavCerts0.rib_0000_0111)
    (d2Slot1_of_tree ConcavCerts0.rib_0000_1111)
  have h1111 := d2Slot1_of_v4_orbits q2 qHmHi q2 qHmHi ⟨27897, 12499⟩ qHmHi ⟨58691, 24999⟩ hlm hb
    (d2Slot1_of_tree ConcavCerts2.rib_1111_0000) (d2Slot1_of_tree ConcavCerts2.rib_1111_0001)
    (d2Slot1_of_tree ConcavCerts2.rib_1111_0011) (d2Slot1_of_tree ConcavCerts2.rib_1111_0101)
    (d2Slot1_of_tree ConcavCerts2.rib_1111_0110) (d2Slot1_of_tree ConcavCerts2.rib_1111_0111)
    (d2Slot1_of_tree ConcavCerts2.rib_1111_1111)
  exact d2Slot1_of_v4_orbits q2 qHmHi q2 qHmHi q2 qHmHi ⟨27897, 12499⟩ hlm hb
    h0000 (d2Slot1_of_tree ConcavCerts0.rib_0001)
    (d2Slot1_of_tree ConcavCerts0.rib_0011) (d2Slot1_of_tree ConcavCerts1.rib_0101)
    (d2Slot1_of_tree ConcavCerts1.rib_0110) (d2Slot1_of_tree ConcavCerts2.rib_0111)
    h1111

private theorem iyo_r_d2_ok : D2Slot1OK qG1 (fun i => iyoLm (tetInv 3 i)) (tetPerm 3 0) q0
    ⟨vec6 ⟨2, 0⟩ ⟨2, 0⟩ ⟨2001, 999⟩ ⟨2, 0⟩ ⟨6627, 2499⟩ ⟨2, 0⟩,
     vec6 ⟨15397, 6249⟩ ⟨15397, 6249⟩ ⟨15397, 6249⟩ ⟨15397, 6249⟩ ⟨22627417, 7999999⟩ ⟨15397, 6249⟩⟩
       := by
  have hsup := d2Slot1_of_v4_orbits (gQ := qG1) (lm := fun i => iyoLm (tetInv 3 i)) (bIdx := tetPerm
    3 0) (cB := q0)
    q2 qHmHi qHp qS8Hi q2 qHmHi ⟨27897, 12499⟩ ⟨rfl, rfl, rfl⟩ (Or.inr (Or.inr rfl))
    (d2Slot1_of_tree ConcavCerts3.iyo_r_0000) (d2Slot1_of_tree ConcavCerts3.iyo_r_0001)
    (d2Slot1_of_tree ConcavCerts3.iyo_r_0011) (d2Slot1_of_tree ConcavCerts3.iyo_r_0101)
    (d2Slot1_of_tree ConcavCerts3.iyo_r_0110) (d2Slot1_of_tree ConcavCerts3.iyo_r_0111)
    (d2Slot1_of_tree ConcavCerts3.iyo_r_1111)
  exact d2Slot1_of_sub (fun i => by fin_cases i <;> simp only [q2, qHmHi, qHp, qS8Hi, vec6, qrVal]
    <;> norm_num) hsup

private theorem iyo_pt_of_co {b : CBox6}
    (hco : checkCornersOnly qG1 iyoLm q0 q0 [] b = true)
    (hpos : ∀ i : Fin 6, 0 < (qrVal (b.lo i) : ℝ)) :
    ∀ x, (tBox b).mem x → 0 < restGamma4Target ⟨qG1, iyoLm, q0, q0, false⟩ x :=
  fun x hx => checkCornersOnly_sound qG1 iyoLm q0 q0 [] b hco hpos (by intro _ h; cases h) x hx

private theorem iyo_step_co {rest : List (Fin 6)} {ax : Fin 6} {b bp : CBox6}
    (hco : checkCornersOnly qG1 iyoLm q0 q0 (ax :: rest) b = true)
    (hpos : ∀ i : Fin 6, 0 < (qrVal (b.lo i) : ℝ))
    (hle : ∀ i : Fin 6, (qrVal (b.lo i) : ℝ) ≤ (qrVal (b.hi i) : ℝ))
    (hne : boxEqDim b ax = false)
    (hd : D2Slot1OK qG1 (fun i => iyoLm (tetInv ax i)) (tetPerm ax 0) q0 bp)
    (hbp : ∀ i : Fin 6, bp.lo i = (permBox (tetInv ax) b).lo i ∧ bp.hi i = (permBox (tetInv ax)
      b).hi i)
    (hlo : checkCornersOnly qG1 iyoLm q0 q0 rest (pinBox b ax false) = true →
      (∀ i : Fin 6, 0 < (qrVal ((pinBox b ax false).lo i) : ℝ)) →
      (∀ i : Fin 6, (qrVal ((pinBox b ax false).lo i) : ℝ) ≤ (qrVal ((pinBox b ax false).hi i) : ℝ))
        →
      ∀ x, (tBox (pinBox b ax false)).mem x → 0 < restGamma4Target ⟨qG1, iyoLm, q0, q0, false⟩ x)
    (hhi : checkCornersOnly qG1 iyoLm q0 q0 rest (pinBox b ax true) = true →
      (∀ i : Fin 6, 0 < (qrVal ((pinBox b ax true).lo i) : ℝ)) →
      (∀ i : Fin 6, (qrVal ((pinBox b ax true).lo i) : ℝ) ≤ (qrVal ((pinBox b ax true).hi i) : ℝ)) →
      ∀ x, (tBox (pinBox b ax true)).mem x → 0 < restGamma4Target ⟨qG1, iyoLm, q0, q0, false⟩ x) :
    ∀ x, (tBox b).mem x → 0 < restGamma4Target ⟨qG1, iyoLm, q0, q0, false⟩ x := by
  rw [checkCornersOnly, hne] at hco
  obtain ⟨hcL, hcH⟩ := (Bool.and_eq_true _ _).mp hco
  have hposL : ∀ i : Fin 6, 0 < (qrVal ((pinBox b ax false).lo i) : ℝ) := fun i => by
    by_cases h : i = ax <;> simp only [pinBox, h, ↓reduceIte, Bool.false_eq_true]
    · exact hpos ax
    · exact hpos i
  have hleL : ∀ i : Fin 6, (qrVal ((pinBox b ax false).lo i) : ℝ) ≤ (qrVal ((pinBox b ax false).hi
    i) : ℝ) := fun i => by
    by_cases h : i = ax <;> simp only [pinBox, h, ↓reduceIte, Bool.false_eq_true]
    · exact le_refl _
    · exact hle i
  have hposH : ∀ i : Fin 6, 0 < (qrVal ((pinBox b ax true).lo i) : ℝ) := fun i => by
    by_cases h : i = ax <;> simp only [pinBox, h, ↓reduceIte]
    · exact lt_of_lt_of_le (hpos ax) (hle ax)
    · exact hpos i
  have hleH : ∀ i : Fin 6, (qrVal ((pinBox b ax true).lo i) : ℝ) ≤ (qrVal ((pinBox b ax true).hi i)
    : ℝ) := fun i => by
    by_cases h : i = ax <;> simp only [pinBox, h, ↓reduceIte]
    · exact le_refl _
    · exact hle i
  exact concav_step_eq hpos hd (hlo hcL hposL hleL) (hhi hcH hposH hleH) hbp (fun _ => ⟨rfl, rfl⟩)
    (fun _ => ⟨rfl, rfl⟩)

private theorem iyo_rLLL_ok : ∀ x, (tBox ⟨vec6 ⟨6627, 2499⟩ ⟨2001, 999⟩ ⟨2, 0⟩ ⟨2, 0⟩ ⟨2, 0⟩ ⟨2, 0⟩,
  vec6 ⟨6627, 2499⟩ ⟨15397, 6249⟩ ⟨2, 0⟩ ⟨2, 0⟩ ⟨15397, 6249⟩ ⟨15397, 6249⟩⟩).mem x → 0 <
  restGamma4Target ⟨qG1, iyoLm, q0, q0, false⟩ x := by
  have hco := ConcavCerts5.iyo_rLLL_co
  have hpos : ∀ i : Fin 6, 0 < (qrVal ((⟨vec6 ⟨6627, 2499⟩ ⟨2001, 999⟩ ⟨2, 0⟩ ⟨2, 0⟩ ⟨2, 0⟩ ⟨2, 0⟩,
    vec6 ⟨6627, 2499⟩ ⟨15397, 6249⟩ ⟨2, 0⟩ ⟨2, 0⟩ ⟨15397, 6249⟩ ⟨15397, 6249⟩⟩ : CBox6).lo i) : ℝ)
    := by intro i; fin_cases i <;> simp only [vec6, qrVal] <;> norm_num
  have hle : ∀ i : Fin 6, (qrVal ((⟨vec6 ⟨6627, 2499⟩ ⟨2001, 999⟩ ⟨2, 0⟩ ⟨2, 0⟩ ⟨2, 0⟩ ⟨2, 0⟩, vec6
    ⟨6627, 2499⟩ ⟨15397, 6249⟩ ⟨2, 0⟩ ⟨2, 0⟩ ⟨15397, 6249⟩ ⟨15397, 6249⟩⟩ : CBox6).lo i) : ℝ) ≤
    (qrVal ((⟨vec6 ⟨6627, 2499⟩ ⟨2001, 999⟩ ⟨2, 0⟩ ⟨2, 0⟩ ⟨2, 0⟩ ⟨2, 0⟩, vec6 ⟨6627, 2499⟩ ⟨15397,
    6249⟩ ⟨2, 0⟩ ⟨2, 0⟩ ⟨15397, 6249⟩ ⟨15397, 6249⟩⟩ : CBox6).hi i) : ℝ) := by intro i; fin_cases i
    <;> simp only [vec6, qrVal] <;> norm_num
  exact
  iyo_step_co (ax := 4) hco hpos hle rfl
    (d2Slot1_of_tree ConcavCerts5.iyo_rLLL_a4) (by intro i; fin_cases i <;> exact ⟨rfl, rfl⟩)
    (fun hco hpos hle =>
    iyo_step_co (ax := 5) hco hpos hle rfl
      (d2Slot1_of_tree ConcavCerts5.iyo_rLLL_La5) (by intro i; fin_cases i <;> exact ⟨rfl, rfl⟩)
      (fun hco hpos hle =>
      iyo_step_co (ax := 1) hco hpos hle rfl
        (d2Slot1_of_tree ConcavCerts5.iyo_rLLL_LLa1) (by intro i; fin_cases i <;> exact ⟨rfl, rfl⟩)
        (fun hco hpos hle =>
        iyo_pt_of_co hco hpos)
        (fun hco hpos hle =>
        iyo_pt_of_co hco hpos))
      (fun hco hpos hle =>
      iyo_step_co (ax := 1) hco hpos hle rfl
        (d2Slot1_of_tree ConcavCerts5.iyo_rLLL_LHa1) (by intro i; fin_cases i <;> exact ⟨rfl, rfl⟩)
        (fun hco hpos hle =>
        iyo_pt_of_co hco hpos)
        (fun hco hpos hle =>
        iyo_pt_of_co hco hpos)))
    (fun hco hpos hle =>
    iyo_step_co (ax := 5) hco hpos hle rfl
      (d2Slot1_of_tree ConcavCerts5.iyo_rLLL_Ha5) (by intro i; fin_cases i <;> exact ⟨rfl, rfl⟩)
      (fun hco hpos hle =>
      iyo_step_co (ax := 1) hco hpos hle rfl
        (d2Slot1_of_tree ConcavCerts5.iyo_rLLL_HLa1) (by intro i; fin_cases i <;> exact ⟨rfl, rfl⟩)
        (fun hco hpos hle =>
        iyo_pt_of_co hco hpos)
        (fun hco hpos hle =>
        iyo_pt_of_co hco hpos))
      (fun hco hpos hle =>
      iyo_step_co (ax := 1) hco hpos hle rfl
        (d2Slot1_of_tree ConcavCerts5.iyo_rLLL_HHa1) (by intro i; fin_cases i <;> exact ⟨rfl, rfl⟩)
        (fun hco hpos hle =>
        iyo_pt_of_co hco hpos)
        (fun hco hpos hle =>
        iyo_pt_of_co hco hpos)))
private theorem iyo_rLLH_ok : ∀ x, (tBox ⟨vec6 ⟨6627, 2499⟩ ⟨2001, 999⟩ ⟨15397, 6249⟩ ⟨2, 0⟩ ⟨2, 0⟩
  ⟨2, 0⟩, vec6 ⟨6627, 2499⟩ ⟨15397, 6249⟩ ⟨15397, 6249⟩ ⟨2, 0⟩ ⟨15397, 6249⟩ ⟨15397, 6249⟩⟩).mem x →
  0 < restGamma4Target ⟨qG1, iyoLm, q0, q0, false⟩ x := by
  have hco := ConcavCerts5.iyo_rLLH_co
  have hpos : ∀ i : Fin 6, 0 < (qrVal ((⟨vec6 ⟨6627, 2499⟩ ⟨2001, 999⟩ ⟨15397, 6249⟩ ⟨2, 0⟩ ⟨2, 0⟩
    ⟨2, 0⟩, vec6 ⟨6627, 2499⟩ ⟨15397, 6249⟩ ⟨15397, 6249⟩ ⟨2, 0⟩ ⟨15397, 6249⟩ ⟨15397, 6249⟩⟩ :
    CBox6).lo i) : ℝ) := by intro i; fin_cases i <;> simp only [vec6, qrVal] <;> norm_num
  have hle : ∀ i : Fin 6, (qrVal ((⟨vec6 ⟨6627, 2499⟩ ⟨2001, 999⟩ ⟨15397, 6249⟩ ⟨2, 0⟩ ⟨2, 0⟩ ⟨2,
    0⟩, vec6 ⟨6627, 2499⟩ ⟨15397, 6249⟩ ⟨15397, 6249⟩ ⟨2, 0⟩ ⟨15397, 6249⟩ ⟨15397, 6249⟩⟩ :
    CBox6).lo i) : ℝ) ≤ (qrVal ((⟨vec6 ⟨6627, 2499⟩ ⟨2001, 999⟩ ⟨15397, 6249⟩ ⟨2, 0⟩ ⟨2, 0⟩ ⟨2, 0⟩,
    vec6 ⟨6627, 2499⟩ ⟨15397, 6249⟩ ⟨15397, 6249⟩ ⟨2, 0⟩ ⟨15397, 6249⟩ ⟨15397, 6249⟩⟩ : CBox6).hi i)
    : ℝ) := by intro i; fin_cases i <;> simp only [vec6, qrVal] <;> norm_num
  exact iyo_step_co (ax := 5) hco hpos hle rfl
    (d2Slot1_of_tree ConcavCerts5.iyo_rLLH_a5) (by intro i; fin_cases i <;> exact ⟨rfl, rfl⟩)
    (fun hco hpos hle =>
    iyo_step_co (ax := 4) hco hpos hle rfl
      (d2Slot1_of_tree ConcavCerts5.iyo_rLLH_La4) (by intro i; fin_cases i <;> exact ⟨rfl, rfl⟩)
      (fun hco hpos hle =>
      iyo_step_co (ax := 1) hco hpos hle rfl
        (d2Slot1_of_tree ConcavCerts5.iyo_rLLH_LLa1) (by intro i; fin_cases i <;> exact ⟨rfl, rfl⟩)
        (fun hco hpos hle =>
        iyo_pt_of_co hco hpos)
        (fun hco hpos hle =>
        iyo_pt_of_co hco hpos))
      (fun hco hpos hle =>
      iyo_step_co (ax := 1) hco hpos hle rfl
        (d2Slot1_of_tree ConcavCerts5.iyo_rLLH_LHa1) (by intro i; fin_cases i <;> exact ⟨rfl, rfl⟩)
        (fun hco hpos hle =>
        iyo_pt_of_co hco hpos)
        (fun hco hpos hle =>
        iyo_pt_of_co hco hpos)))
    (fun hco hpos hle =>
    iyo_step_co (ax := 4) hco hpos hle rfl
      (d2Slot1_of_tree ConcavCerts5.iyo_rLLH_Ha4) (by intro i; fin_cases i <;> exact ⟨rfl, rfl⟩)
      (fun hco hpos hle =>
      iyo_step_co (ax := 1) hco hpos hle rfl
        (d2Slot1_of_tree ConcavCerts5.iyo_rLLH_HLa1) (by intro i; fin_cases i <;> exact ⟨rfl, rfl⟩)
        (fun hco hpos hle =>
        iyo_pt_of_co hco hpos)
        (fun hco hpos hle =>
        iyo_pt_of_co hco hpos))
      (fun hco hpos hle =>
      iyo_step_co (ax := 1) hco hpos hle rfl
        (d2Slot1_of_tree ConcavCerts5.iyo_rLLH_HHa1) (by intro i; fin_cases i <;> exact ⟨rfl, rfl⟩)
        (fun hco hpos hle =>
        iyo_pt_of_co hco hpos)
        (fun hco hpos hle =>
        iyo_pt_of_co hco hpos)))
private theorem iyo_rLHL_ok : ∀ x, (tBox ⟨vec6 ⟨22627417, 7999999⟩ ⟨2001, 999⟩ ⟨2, 0⟩ ⟨2, 0⟩ ⟨2, 0⟩
  ⟨2, 0⟩, vec6 ⟨22627417, 7999999⟩ ⟨15397, 6249⟩ ⟨2, 0⟩ ⟨2, 0⟩ ⟨15397, 6249⟩ ⟨15397, 6249⟩⟩).mem x →
  0 < restGamma4Target ⟨qG1, iyoLm, q0, q0, false⟩ x := by
  have hco := ConcavCerts5.iyo_rLHL_co
  have hpos : ∀ i : Fin 6, 0 < (qrVal ((⟨vec6 ⟨22627417, 7999999⟩ ⟨2001, 999⟩ ⟨2, 0⟩ ⟨2, 0⟩ ⟨2, 0⟩
    ⟨2, 0⟩, vec6 ⟨22627417, 7999999⟩ ⟨15397, 6249⟩ ⟨2, 0⟩ ⟨2, 0⟩ ⟨15397, 6249⟩ ⟨15397, 6249⟩⟩ :
    CBox6).lo i) : ℝ) := by intro i; fin_cases i <;> simp only [vec6, qrVal] <;> norm_num
  have hle : ∀ i : Fin 6, (qrVal ((⟨vec6 ⟨22627417, 7999999⟩ ⟨2001, 999⟩ ⟨2, 0⟩ ⟨2, 0⟩ ⟨2, 0⟩ ⟨2,
    0⟩, vec6 ⟨22627417, 7999999⟩ ⟨15397, 6249⟩ ⟨2, 0⟩ ⟨2, 0⟩ ⟨15397, 6249⟩ ⟨15397, 6249⟩⟩ :
    CBox6).lo i) : ℝ) ≤ (qrVal ((⟨vec6 ⟨22627417, 7999999⟩ ⟨2001, 999⟩ ⟨2, 0⟩ ⟨2, 0⟩ ⟨2, 0⟩ ⟨2, 0⟩,
    vec6 ⟨22627417, 7999999⟩ ⟨15397, 6249⟩ ⟨2, 0⟩ ⟨2, 0⟩ ⟨15397, 6249⟩ ⟨15397, 6249⟩⟩ : CBox6).hi i)
    : ℝ) := by intro i; fin_cases i <;> simp only [vec6, qrVal] <;> norm_num
  exact
  iyo_step_co (ax := 4) hco hpos hle rfl
    (d2Slot1_of_tree ConcavCerts5.iyo_rLHL_a4) (by intro i; fin_cases i <;> exact ⟨rfl, rfl⟩)
    (fun hco hpos hle =>
    iyo_step_co (ax := 5) hco hpos hle rfl
      (d2Slot1_of_tree ConcavCerts5.iyo_rLHL_La5) (by intro i; fin_cases i <;> exact ⟨rfl, rfl⟩)
      (fun hco hpos hle =>
      iyo_step_co (ax := 1) hco hpos hle rfl
        (d2Slot1_of_tree ConcavCerts5.iyo_rLHL_LLa1) (by intro i; fin_cases i <;> exact ⟨rfl, rfl⟩)
        (fun hco hpos hle =>
        iyo_pt_of_co hco hpos)
        (fun hco hpos hle =>
        iyo_pt_of_co hco hpos))
      (fun hco hpos hle =>
      iyo_step_co (ax := 1) hco hpos hle rfl
        (d2Slot1_of_tree ConcavCerts5.iyo_rLHL_LHa1) (by intro i; fin_cases i <;> exact ⟨rfl, rfl⟩)
        (fun hco hpos hle =>
        iyo_pt_of_co hco hpos)
        (fun hco hpos hle =>
        iyo_pt_of_co hco hpos)))
    (fun hco hpos hle =>
    iyo_step_co (ax := 5) hco hpos hle rfl
      (d2Slot1_of_tree ConcavCerts5.iyo_rLHL_Ha5) (by intro i; fin_cases i <;> exact ⟨rfl, rfl⟩)
      (fun hco hpos hle =>
      iyo_step_co (ax := 1) hco hpos hle rfl
        (d2Slot1_of_tree ConcavCerts5.iyo_rLHL_HLa1) (by intro i; fin_cases i <;> exact ⟨rfl, rfl⟩)
        (fun hco hpos hle =>
        iyo_pt_of_co hco hpos)
        (fun hco hpos hle =>
        iyo_pt_of_co hco hpos))
      (fun hco hpos hle =>
      iyo_step_co (ax := 1) hco hpos hle rfl
        (d2Slot1_of_tree ConcavCerts5.iyo_rLHL_HHa1) (by intro i; fin_cases i <;> exact ⟨rfl, rfl⟩)
        (fun hco hpos hle =>
        iyo_pt_of_co hco hpos)
        (fun hco hpos hle =>
        iyo_pt_of_co hco hpos)))
private theorem iyo_rLHH_ok : ∀ x, (tBox ⟨vec6 ⟨22627417, 7999999⟩ ⟨2001, 999⟩ ⟨15397, 6249⟩ ⟨2, 0⟩
  ⟨2, 0⟩ ⟨2, 0⟩, vec6 ⟨22627417, 7999999⟩ ⟨15397, 6249⟩ ⟨15397, 6249⟩ ⟨2, 0⟩ ⟨15397, 6249⟩ ⟨15397,
  6249⟩⟩).mem x → 0 < restGamma4Target ⟨qG1, iyoLm, q0, q0, false⟩ x := by
  have hco := ConcavCerts5.iyo_rLHH_co
  have hpos : ∀ i : Fin 6, 0 < (qrVal ((⟨vec6 ⟨22627417, 7999999⟩ ⟨2001, 999⟩ ⟨15397, 6249⟩ ⟨2, 0⟩
    ⟨2, 0⟩ ⟨2, 0⟩, vec6 ⟨22627417, 7999999⟩ ⟨15397, 6249⟩ ⟨15397, 6249⟩ ⟨2, 0⟩ ⟨15397, 6249⟩ ⟨15397,
    6249⟩⟩ : CBox6).lo i) : ℝ) := by intro i; fin_cases i <;> simp only [vec6, qrVal] <;> norm_num
  have hle : ∀ i : Fin 6, (qrVal ((⟨vec6 ⟨22627417, 7999999⟩ ⟨2001, 999⟩ ⟨15397, 6249⟩ ⟨2, 0⟩ ⟨2, 0⟩
    ⟨2, 0⟩, vec6 ⟨22627417, 7999999⟩ ⟨15397, 6249⟩ ⟨15397, 6249⟩ ⟨2, 0⟩ ⟨15397, 6249⟩ ⟨15397, 6249⟩⟩
    : CBox6).lo i) : ℝ) ≤ (qrVal ((⟨vec6 ⟨22627417, 7999999⟩ ⟨2001, 999⟩ ⟨15397, 6249⟩ ⟨2, 0⟩ ⟨2, 0⟩
    ⟨2, 0⟩, vec6 ⟨22627417, 7999999⟩ ⟨15397, 6249⟩ ⟨15397, 6249⟩ ⟨2, 0⟩ ⟨15397, 6249⟩ ⟨15397, 6249⟩⟩
    : CBox6).hi i) : ℝ) := by intro i; fin_cases i <;> simp only [vec6, qrVal] <;> norm_num
  exact
  iyo_step_co (ax := 1) hco hpos hle rfl
    (d2Slot1_of_tree ConcavCerts5.iyo_rLHH_a1) (by intro i; fin_cases i <;> exact ⟨rfl, rfl⟩)
    (fun hco hpos hle =>
    iyo_step_co (ax := 4) hco hpos hle rfl
      (d2Slot1_of_tree ConcavCerts5.iyo_rLHH_La4) (by intro i; fin_cases i <;> exact ⟨rfl, rfl⟩)
      (fun hco hpos hle =>
      iyo_step_co (ax := 5) hco hpos hle rfl
        (d2Slot1_of_tree ConcavCerts5.iyo_rLHH_LLa5) (by intro i; fin_cases i <;> exact ⟨rfl, rfl⟩)
        (fun hco hpos hle =>
        iyo_pt_of_co hco hpos)
        (fun hco hpos hle =>
        iyo_pt_of_co hco hpos))
      (fun hco hpos hle =>
      iyo_step_co (ax := 5) hco hpos hle rfl
        (d2Slot1_of_tree ConcavCerts5.iyo_rLHH_LHa5) (by intro i; fin_cases i <;> exact ⟨rfl, rfl⟩)
        (fun hco hpos hle =>
        iyo_pt_of_co hco hpos)
        (fun hco hpos hle =>
        iyo_pt_of_co hco hpos)))
    (fun hco hpos hle =>
    iyo_step_co (ax := 4) hco hpos hle rfl
      (d2Slot1_of_tree ConcavCerts5.iyo_rLHH_Ha4) (by intro i; fin_cases i <;> exact ⟨rfl, rfl⟩)
      (fun hco hpos hle =>
      iyo_step_co (ax := 5) hco hpos hle rfl
        (d2Slot1_of_tree ConcavCerts5.iyo_rLHH_HLa5) (by intro i; fin_cases i <;> exact ⟨rfl, rfl⟩)
        (fun hco hpos hle =>
        iyo_pt_of_co hco hpos)
        (fun hco hpos hle =>
        iyo_pt_of_co hco hpos))
      (fun hco hpos hle =>
      iyo_step_co (ax := 5) hco hpos hle rfl
        (d2Slot1_of_tree ConcavCerts5.iyo_rLHH_HHa5) (by intro i; fin_cases i <;> exact ⟨rfl, rfl⟩)
        (fun hco hpos hle =>
        iyo_pt_of_co hco hpos)
        (fun hco hpos hle =>
        iyo_pt_of_co hco hpos)))
private theorem iyo_rHLLL_ok : ∀ x, (tBox ⟨vec6 ⟨6627, 2499⟩ ⟨2001, 999⟩ ⟨2, 0⟩ ⟨15397, 6249⟩ ⟨2, 0⟩
  ⟨2, 0⟩, vec6 ⟨6627, 2499⟩ ⟨15397, 6249⟩ ⟨2, 0⟩ ⟨15397, 6249⟩ ⟨2, 0⟩ ⟨15397, 6249⟩⟩).mem x → 0 <
  restGamma4Target ⟨qG1, iyoLm, q0, q0, false⟩ x := by
  have hco := ConcavCerts5.iyo_rHLLL_co
  have hpos : ∀ i : Fin 6, 0 < (qrVal ((⟨vec6 ⟨6627, 2499⟩ ⟨2001, 999⟩ ⟨2, 0⟩ ⟨15397, 6249⟩ ⟨2, 0⟩
    ⟨2, 0⟩, vec6 ⟨6627, 2499⟩ ⟨15397, 6249⟩ ⟨2, 0⟩ ⟨15397, 6249⟩ ⟨2, 0⟩ ⟨15397, 6249⟩⟩ : CBox6).lo
    i) : ℝ) := by intro i; fin_cases i <;> simp only [vec6, qrVal] <;> norm_num
  have hle : ∀ i : Fin 6, (qrVal ((⟨vec6 ⟨6627, 2499⟩ ⟨2001, 999⟩ ⟨2, 0⟩ ⟨15397, 6249⟩ ⟨2, 0⟩ ⟨2,
    0⟩, vec6 ⟨6627, 2499⟩ ⟨15397, 6249⟩ ⟨2, 0⟩ ⟨15397, 6249⟩ ⟨2, 0⟩ ⟨15397, 6249⟩⟩ : CBox6).lo i) :
    ℝ) ≤ (qrVal ((⟨vec6 ⟨6627, 2499⟩ ⟨2001, 999⟩ ⟨2, 0⟩ ⟨15397, 6249⟩ ⟨2, 0⟩ ⟨2, 0⟩, vec6 ⟨6627,
    2499⟩ ⟨15397, 6249⟩ ⟨2, 0⟩ ⟨15397, 6249⟩ ⟨2, 0⟩ ⟨15397, 6249⟩⟩ : CBox6).hi i) : ℝ) := by
    intro i
    fin_cases i <;> simp only [vec6, qrVal] <;> norm_num
  exact iyo_step_co (ax := 5) hco hpos hle rfl
    (d2Slot1_of_tree ConcavCerts5.iyo_rHLLL_a5) (by intro i; fin_cases i <;> exact ⟨rfl, rfl⟩)
    (fun hco hpos hle =>
    iyo_step_co (ax := 1) hco hpos hle rfl
      (d2Slot1_of_tree ConcavCerts5.iyo_rHLLL_La1) (by intro i; fin_cases i <;> exact ⟨rfl, rfl⟩)
      (fun hco hpos hle =>
      iyo_pt_of_co hco hpos)
      (fun hco hpos hle =>
      iyo_pt_of_co hco hpos))
    (fun hco hpos hle =>
    iyo_step_co (ax := 1) hco hpos hle rfl
      (d2Slot1_of_tree ConcavCerts5.iyo_rHLLL_Ha1) (by intro i; fin_cases i <;> exact ⟨rfl, rfl⟩)
      (fun hco hpos hle =>
      iyo_pt_of_co hco hpos)
      (fun hco hpos hle =>
      iyo_pt_of_co hco hpos))
private theorem iyo_rHLLH_ok : ∀ x, (tBox ⟨vec6 ⟨6627, 2499⟩ ⟨2001, 999⟩ ⟨2, 0⟩ ⟨15397, 6249⟩
  ⟨15397, 6249⟩ ⟨2, 0⟩, vec6 ⟨6627, 2499⟩ ⟨15397, 6249⟩ ⟨2, 0⟩ ⟨15397, 6249⟩ ⟨15397, 6249⟩ ⟨15397,
  6249⟩⟩).mem x → 0 < restGamma4Target ⟨qG1, iyoLm, q0, q0, false⟩ x := by
  have hco := ConcavCerts5.iyo_rHLLH_co
  have hpos : ∀ i : Fin 6, 0 < (qrVal ((⟨vec6 ⟨6627, 2499⟩ ⟨2001, 999⟩ ⟨2, 0⟩ ⟨15397, 6249⟩ ⟨15397,
    6249⟩ ⟨2, 0⟩, vec6 ⟨6627, 2499⟩ ⟨15397, 6249⟩ ⟨2, 0⟩ ⟨15397, 6249⟩ ⟨15397, 6249⟩ ⟨15397, 6249⟩⟩
    : CBox6).lo i) : ℝ) := by intro i; fin_cases i <;> simp only [vec6, qrVal] <;> norm_num
  have hle : ∀ i : Fin 6, (qrVal ((⟨vec6 ⟨6627, 2499⟩ ⟨2001, 999⟩ ⟨2, 0⟩ ⟨15397, 6249⟩ ⟨15397, 6249⟩
    ⟨2, 0⟩, vec6 ⟨6627, 2499⟩ ⟨15397, 6249⟩ ⟨2, 0⟩ ⟨15397, 6249⟩ ⟨15397, 6249⟩ ⟨15397, 6249⟩⟩ :
    CBox6).lo i) : ℝ) ≤ (qrVal ((⟨vec6 ⟨6627, 2499⟩ ⟨2001, 999⟩ ⟨2, 0⟩ ⟨15397, 6249⟩ ⟨15397, 6249⟩
    ⟨2, 0⟩, vec6 ⟨6627, 2499⟩ ⟨15397, 6249⟩ ⟨2, 0⟩ ⟨15397, 6249⟩ ⟨15397, 6249⟩ ⟨15397, 6249⟩⟩ :
    CBox6).hi i) : ℝ) := by intro i; fin_cases i <;> simp only [vec6, qrVal] <;> norm_num
  exact iyo_step_co (ax := 5) hco hpos hle rfl
    (d2Slot1_of_tree ConcavCerts5.iyo_rHLLH_a5) (by intro i; fin_cases i <;> exact ⟨rfl, rfl⟩)
    (fun hco hpos hle =>
    iyo_step_co (ax := 1) hco hpos hle rfl
      (d2Slot1_of_tree ConcavCerts5.iyo_rHLLH_La1) (by intro i; fin_cases i <;> exact ⟨rfl, rfl⟩)
      (fun hco hpos hle =>
      iyo_pt_of_co hco hpos)
      (fun hco hpos hle =>
      iyo_pt_of_co hco hpos))
    (fun hco hpos hle =>
    iyo_step_co (ax := 1) hco hpos hle rfl
      (d2Slot1_of_tree ConcavCerts5.iyo_rHLLH_Ha1) (by intro i; fin_cases i <;> exact ⟨rfl, rfl⟩)
      (fun hco hpos hle =>
      iyo_pt_of_co hco hpos)
      (fun hco hpos hle =>
      iyo_pt_of_co hco hpos))
private theorem iyo_rHLH_ok : ∀ x, (tBox ⟨vec6 ⟨6627, 2499⟩ ⟨2001, 999⟩ ⟨15397, 6249⟩ ⟨15397, 6249⟩
  ⟨2, 0⟩ ⟨2, 0⟩, vec6 ⟨6627, 2499⟩ ⟨15397, 6249⟩ ⟨15397, 6249⟩ ⟨15397, 6249⟩ ⟨15397, 6249⟩ ⟨15397,
  6249⟩⟩).mem x → 0 < restGamma4Target ⟨qG1, iyoLm, q0, q0, false⟩ x := by
  have hco := ConcavCerts5.iyo_rHLH_co
  have hpos : ∀ i : Fin 6, 0 < (qrVal ((⟨vec6 ⟨6627, 2499⟩ ⟨2001, 999⟩ ⟨15397, 6249⟩ ⟨15397, 6249⟩
    ⟨2, 0⟩ ⟨2, 0⟩, vec6 ⟨6627, 2499⟩ ⟨15397, 6249⟩ ⟨15397, 6249⟩ ⟨15397, 6249⟩ ⟨15397, 6249⟩ ⟨15397,
    6249⟩⟩ : CBox6).lo i) : ℝ) := by intro i; fin_cases i <;> simp only [vec6, qrVal] <;> norm_num
  have hle : ∀ i : Fin 6, (qrVal ((⟨vec6 ⟨6627, 2499⟩ ⟨2001, 999⟩ ⟨15397, 6249⟩ ⟨15397, 6249⟩ ⟨2, 0⟩
    ⟨2, 0⟩, vec6 ⟨6627, 2499⟩ ⟨15397, 6249⟩ ⟨15397, 6249⟩ ⟨15397, 6249⟩ ⟨15397, 6249⟩ ⟨15397, 6249⟩⟩
    : CBox6).lo i) : ℝ) ≤ (qrVal ((⟨vec6 ⟨6627, 2499⟩ ⟨2001, 999⟩ ⟨15397, 6249⟩ ⟨15397, 6249⟩ ⟨2, 0⟩
    ⟨2, 0⟩, vec6 ⟨6627, 2499⟩ ⟨15397, 6249⟩ ⟨15397, 6249⟩ ⟨15397, 6249⟩ ⟨15397, 6249⟩ ⟨15397, 6249⟩⟩
    : CBox6).hi i) : ℝ) := by intro i; fin_cases i <;> simp only [vec6, qrVal] <;> norm_num
  exact
  iyo_step_co (ax := 4) hco hpos hle rfl
    (d2Slot1_of_tree ConcavCerts5.iyo_rHLH_a4) (by intro i; fin_cases i <;> exact ⟨rfl, rfl⟩)
    (fun hco hpos hle =>
    iyo_step_co (ax := 1) hco hpos hle rfl
      (d2Slot1_of_tree ConcavCerts5.iyo_rHLH_La1) (by intro i; fin_cases i <;> exact ⟨rfl, rfl⟩)
      (fun hco hpos hle =>
      iyo_step_co (ax := 5) hco hpos hle rfl
        (d2Slot1_of_tree ConcavCerts5.iyo_rHLH_LLa5) (by intro i; fin_cases i <;> exact ⟨rfl, rfl⟩)
        (fun hco hpos hle =>
        iyo_pt_of_co hco hpos)
        (fun hco hpos hle =>
        iyo_pt_of_co hco hpos))
      (fun hco hpos hle =>
      iyo_step_co (ax := 5) hco hpos hle rfl
        (d2Slot1_of_tree ConcavCerts5.iyo_rHLH_LHa5) (by intro i; fin_cases i <;> exact ⟨rfl, rfl⟩)
        (fun hco hpos hle =>
        iyo_pt_of_co hco hpos)
        (fun hco hpos hle =>
        iyo_pt_of_co hco hpos)))
    (fun hco hpos hle =>
    iyo_step_co (ax := 1) hco hpos hle rfl
      (d2Slot1_of_tree ConcavCerts5.iyo_rHLH_Ha1) (by intro i; fin_cases i <;> exact ⟨rfl, rfl⟩)
      (fun hco hpos hle =>
      iyo_step_co (ax := 5) hco hpos hle rfl
        (d2Slot1_of_tree ConcavCerts5.iyo_rHLH_HLa5) (by intro i; fin_cases i <;> exact ⟨rfl, rfl⟩)
        (fun hco hpos hle =>
        iyo_pt_of_co hco hpos)
        (fun hco hpos hle =>
        iyo_pt_of_co hco hpos))
      (fun hco hpos hle =>
      iyo_step_co (ax := 5) hco hpos hle rfl
        (d2Slot1_of_tree ConcavCerts5.iyo_rHLH_HHa5) (by intro i; fin_cases i <;> exact ⟨rfl, rfl⟩)
        (fun hco hpos hle =>
        iyo_pt_of_co hco hpos)
        (fun hco hpos hle =>
        iyo_pt_of_co hco hpos)))
private theorem iyo_rHHLL_ok : ∀ x, (tBox ⟨vec6 ⟨22627417, 7999999⟩ ⟨2001, 999⟩ ⟨2, 0⟩ ⟨15397, 6249⟩
  ⟨2, 0⟩ ⟨2, 0⟩, vec6 ⟨22627417, 7999999⟩ ⟨15397, 6249⟩ ⟨2, 0⟩ ⟨15397, 6249⟩ ⟨2, 0⟩ ⟨15397,
  6249⟩⟩).mem x → 0 < restGamma4Target ⟨qG1, iyoLm, q0, q0, false⟩ x := by
  have hco := ConcavCerts5.iyo_rHHLL_co
  have hpos : ∀ i : Fin 6, 0 < (qrVal ((⟨vec6 ⟨22627417, 7999999⟩ ⟨2001, 999⟩ ⟨2, 0⟩ ⟨15397, 6249⟩
    ⟨2, 0⟩ ⟨2, 0⟩, vec6 ⟨22627417, 7999999⟩ ⟨15397, 6249⟩ ⟨2, 0⟩ ⟨15397, 6249⟩ ⟨2, 0⟩ ⟨15397, 6249⟩⟩
    : CBox6).lo i) : ℝ) := by intro i; fin_cases i <;> simp only [vec6, qrVal] <;> norm_num
  have hle : ∀ i : Fin 6, (qrVal ((⟨vec6 ⟨22627417, 7999999⟩ ⟨2001, 999⟩ ⟨2, 0⟩ ⟨15397, 6249⟩ ⟨2, 0⟩
    ⟨2, 0⟩, vec6 ⟨22627417, 7999999⟩ ⟨15397, 6249⟩ ⟨2, 0⟩ ⟨15397, 6249⟩ ⟨2, 0⟩ ⟨15397, 6249⟩⟩ :
    CBox6).lo i) : ℝ) ≤ (qrVal ((⟨vec6 ⟨22627417, 7999999⟩ ⟨2001, 999⟩ ⟨2, 0⟩ ⟨15397, 6249⟩ ⟨2, 0⟩
    ⟨2, 0⟩, vec6 ⟨22627417, 7999999⟩ ⟨15397, 6249⟩ ⟨2, 0⟩ ⟨15397, 6249⟩ ⟨2, 0⟩ ⟨15397, 6249⟩⟩ :
    CBox6).hi i) : ℝ) := by intro i; fin_cases i <;> simp only [vec6, qrVal] <;> norm_num
  exact iyo_step_co (ax := 5) hco hpos hle rfl
    (d2Slot1_of_tree ConcavCerts5.iyo_rHHLL_a5) (by intro i; fin_cases i <;> exact ⟨rfl, rfl⟩)
    (fun hco hpos hle =>
    iyo_step_co (ax := 1) hco hpos hle rfl
      (d2Slot1_of_tree ConcavCerts5.iyo_rHHLL_La1) (by intro i; fin_cases i <;> exact ⟨rfl, rfl⟩)
      (fun hco hpos hle =>
      iyo_pt_of_co hco hpos)
      (fun hco hpos hle =>
      iyo_pt_of_co hco hpos))
    (fun hco hpos hle =>
    iyo_step_co (ax := 1) hco hpos hle rfl
      (d2Slot1_of_tree ConcavCerts5.iyo_rHHLL_Ha1) (by intro i; fin_cases i <;> exact ⟨rfl, rfl⟩)
      (fun hco hpos hle =>
      iyo_pt_of_co hco hpos)
      (fun hco hpos hle =>
      iyo_pt_of_co hco hpos))
private theorem iyo_rHHLH_ok : ∀ x, (tBox ⟨vec6 ⟨22627417, 7999999⟩ ⟨2001, 999⟩ ⟨2, 0⟩ ⟨15397, 6249⟩
  ⟨15397, 6249⟩ ⟨2, 0⟩, vec6 ⟨22627417, 7999999⟩ ⟨15397, 6249⟩ ⟨2, 0⟩ ⟨15397, 6249⟩ ⟨15397, 6249⟩
  ⟨15397, 6249⟩⟩).mem x → 0 < restGamma4Target ⟨qG1, iyoLm, q0, q0, false⟩ x := by
  have hco := ConcavCerts5.iyo_rHHLH_co
  have hpos : ∀ i : Fin 6, 0 < (qrVal ((⟨vec6 ⟨22627417, 7999999⟩ ⟨2001, 999⟩ ⟨2, 0⟩ ⟨15397, 6249⟩
    ⟨15397, 6249⟩ ⟨2, 0⟩, vec6 ⟨22627417, 7999999⟩ ⟨15397, 6249⟩ ⟨2, 0⟩ ⟨15397, 6249⟩ ⟨15397, 6249⟩
    ⟨15397, 6249⟩⟩ : CBox6).lo i) : ℝ) := by intro i; fin_cases i <;> simp only [vec6, qrVal] <;>
    norm_num
  have hle : ∀ i : Fin 6, (qrVal ((⟨vec6 ⟨22627417, 7999999⟩ ⟨2001, 999⟩ ⟨2, 0⟩ ⟨15397, 6249⟩
    ⟨15397, 6249⟩ ⟨2, 0⟩, vec6 ⟨22627417, 7999999⟩ ⟨15397, 6249⟩ ⟨2, 0⟩ ⟨15397, 6249⟩ ⟨15397, 6249⟩
    ⟨15397, 6249⟩⟩ : CBox6).lo i) : ℝ) ≤ (qrVal ((⟨vec6 ⟨22627417, 7999999⟩ ⟨2001, 999⟩ ⟨2, 0⟩
    ⟨15397, 6249⟩ ⟨15397, 6249⟩ ⟨2, 0⟩, vec6 ⟨22627417, 7999999⟩ ⟨15397, 6249⟩ ⟨2, 0⟩ ⟨15397, 6249⟩
    ⟨15397, 6249⟩ ⟨15397, 6249⟩⟩ : CBox6).hi i) : ℝ) := by intro i; fin_cases i <;> simp only [vec6,
    qrVal] <;> norm_num
  exact iyo_step_co (ax := 5) hco hpos hle rfl
    (d2Slot1_of_tree ConcavCerts5.iyo_rHHLH_a5) (by intro i; fin_cases i <;> exact ⟨rfl, rfl⟩)
    (fun hco hpos hle =>
    iyo_step_co (ax := 1) hco hpos hle rfl
      (d2Slot1_of_tree ConcavCerts5.iyo_rHHLH_La1) (by intro i; fin_cases i <;> exact ⟨rfl, rfl⟩)
      (fun hco hpos hle =>
      iyo_pt_of_co hco hpos)
      (fun hco hpos hle =>
      iyo_pt_of_co hco hpos))
    (fun hco hpos hle =>
    iyo_step_co (ax := 1) hco hpos hle rfl
      (d2Slot1_of_tree ConcavCerts5.iyo_rHHLH_Ha1) (by intro i; fin_cases i <;> exact ⟨rfl, rfl⟩)
      (fun hco hpos hle =>
      iyo_pt_of_co hco hpos)
      (fun hco hpos hle =>
      iyo_pt_of_co hco hpos))
private theorem iyo_rHHH_ok : ∀ x, (tBox ⟨vec6 ⟨22627417, 7999999⟩ ⟨2001, 999⟩ ⟨15397, 6249⟩ ⟨15397,
  6249⟩ ⟨2, 0⟩ ⟨2, 0⟩, vec6 ⟨22627417, 7999999⟩ ⟨15397, 6249⟩ ⟨15397, 6249⟩ ⟨15397, 6249⟩ ⟨15397,
  6249⟩ ⟨15397, 6249⟩⟩).mem x → 0 < restGamma4Target ⟨qG1, iyoLm, q0, q0, false⟩ x := by
  have hco := ConcavCerts5.iyo_rHHH_co
  have hpos : ∀ i : Fin 6, 0 < (qrVal ((⟨vec6 ⟨22627417, 7999999⟩ ⟨2001, 999⟩ ⟨15397, 6249⟩ ⟨15397,
    6249⟩ ⟨2, 0⟩ ⟨2, 0⟩, vec6 ⟨22627417, 7999999⟩ ⟨15397, 6249⟩ ⟨15397, 6249⟩ ⟨15397, 6249⟩ ⟨15397,
    6249⟩ ⟨15397, 6249⟩⟩ : CBox6).lo i) : ℝ) := by intro i; fin_cases i <;> simp only [vec6, qrVal]
    <;> norm_num
  have hle : ∀ i : Fin 6, (qrVal ((⟨vec6 ⟨22627417, 7999999⟩ ⟨2001, 999⟩ ⟨15397, 6249⟩ ⟨15397, 6249⟩
    ⟨2, 0⟩ ⟨2, 0⟩, vec6 ⟨22627417, 7999999⟩ ⟨15397, 6249⟩ ⟨15397, 6249⟩ ⟨15397, 6249⟩ ⟨15397, 6249⟩
    ⟨15397, 6249⟩⟩ : CBox6).lo i) : ℝ) ≤ (qrVal ((⟨vec6 ⟨22627417, 7999999⟩ ⟨2001, 999⟩ ⟨15397,
    6249⟩ ⟨15397, 6249⟩ ⟨2, 0⟩ ⟨2, 0⟩, vec6 ⟨22627417, 7999999⟩ ⟨15397, 6249⟩ ⟨15397, 6249⟩ ⟨15397,
    6249⟩ ⟨15397, 6249⟩ ⟨15397, 6249⟩⟩ : CBox6).hi i) : ℝ) := by intro i; fin_cases i <;> simp only
    [vec6, qrVal] <;> norm_num
  exact
  iyo_step_co (ax := 4) hco hpos hle rfl
    (d2Slot1_of_tree ConcavCerts5.iyo_rHHH_a4) (by intro i; fin_cases i <;> exact ⟨rfl, rfl⟩)
    (fun hco hpos hle =>
    iyo_step_co (ax := 5) hco hpos hle rfl
      (d2Slot1_of_tree ConcavCerts5.iyo_rHHH_La5) (by intro i; fin_cases i <;> exact ⟨rfl, rfl⟩)
      (fun hco hpos hle =>
      iyo_step_co (ax := 1) hco hpos hle rfl
        (d2Slot1_of_tree ConcavCerts5.iyo_rHHH_LLa1) (by intro i; fin_cases i <;> exact ⟨rfl, rfl⟩)
        (fun hco hpos hle =>
        iyo_pt_of_co hco hpos)
        (fun hco hpos hle =>
        iyo_pt_of_co hco hpos))
      (fun hco hpos hle =>
      iyo_step_co (ax := 1) hco hpos hle rfl
        (d2Slot1_of_tree ConcavCerts5.iyo_rHHH_LHa1) (by intro i; fin_cases i <;> exact ⟨rfl, rfl⟩)
        (fun hco hpos hle =>
        iyo_pt_of_co hco hpos)
        (fun hco hpos hle =>
        iyo_pt_of_co hco hpos)))
    (fun hco hpos hle =>
    iyo_step_co (ax := 5) hco hpos hle rfl
      (d2Slot1_of_tree ConcavCerts5.iyo_rHHH_Ha5) (by intro i; fin_cases i <;> exact ⟨rfl, rfl⟩)
      (fun hco hpos hle =>
      iyo_step_co (ax := 1) hco hpos hle rfl
        (d2Slot1_of_tree ConcavCerts5.iyo_rHHH_HLa1) (by intro i; fin_cases i <;> exact ⟨rfl, rfl⟩)
        (fun hco hpos hle =>
        iyo_pt_of_co hco hpos)
        (fun hco hpos hle =>
        iyo_pt_of_co hco hpos))
      (fun hco hpos hle =>
      iyo_step_co (ax := 1) hco hpos hle rfl
        (d2Slot1_of_tree ConcavCerts5.iyo_rHHH_HHa1) (by intro i; fin_cases i <;> exact ⟨rfl, rfl⟩)
        (fun hco hpos hle =>
        iyo_pt_of_co hco hpos)
        (fun hco hpos hle =>
        iyo_pt_of_co hco hpos)))
private theorem iyo_rLL_ok : ∀ x, (tBox ⟨vec6 ⟨6627, 2499⟩ ⟨2001, 999⟩ ⟨2, 0⟩ ⟨2, 0⟩ ⟨2, 0⟩ ⟨2, 0⟩,
  vec6 ⟨6627, 2499⟩ ⟨15397, 6249⟩ ⟨15397, 6249⟩ ⟨2, 0⟩ ⟨15397, 6249⟩ ⟨15397, 6249⟩⟩).mem x → 0 <
  restGamma4Target ⟨qG1, iyoLm, q0, q0, false⟩ x :=
  concav_step_eq (ax := 2) (by intro i; fin_cases i <;> simp only [vec6, qrVal] <;> norm_num)
    (d2Slot1_of_tree ConcavCerts4.iyo_rLL) iyo_rLLL_ok iyo_rLLH_ok (by intro i; fin_cases i <;>
    exact ⟨rfl, rfl⟩) (by intro i; fin_cases i <;> exact ⟨rfl, rfl⟩) (by intro i; fin_cases i <;>
    exact ⟨rfl, rfl⟩)
private theorem iyo_rLH_ok : ∀ x, (tBox ⟨vec6 ⟨22627417, 7999999⟩ ⟨2001, 999⟩ ⟨2, 0⟩ ⟨2, 0⟩ ⟨2, 0⟩
  ⟨2, 0⟩, vec6 ⟨22627417, 7999999⟩ ⟨15397, 6249⟩ ⟨15397, 6249⟩ ⟨2, 0⟩ ⟨15397, 6249⟩ ⟨15397,
  6249⟩⟩).mem x → 0 < restGamma4Target ⟨qG1, iyoLm, q0, q0, false⟩ x :=
  concav_step_eq (ax := 2) (by intro i; fin_cases i <;> simp only [vec6, qrVal] <;> norm_num)
    (d2Slot1_of_tree ConcavCerts4.iyo_rLH) iyo_rLHL_ok iyo_rLHH_ok (by intro i; fin_cases i <;>
    exact ⟨rfl, rfl⟩) (by intro i; fin_cases i <;> exact ⟨rfl, rfl⟩) (by intro i; fin_cases i <;>
    exact ⟨rfl, rfl⟩)
private theorem iyo_rL_ok : ∀ x, (tBox ⟨vec6 ⟨6627, 2499⟩ ⟨2001, 999⟩ ⟨2, 0⟩ ⟨2, 0⟩ ⟨2, 0⟩ ⟨2, 0⟩,
  vec6 ⟨22627417, 7999999⟩ ⟨15397, 6249⟩ ⟨15397, 6249⟩ ⟨2, 0⟩ ⟨15397, 6249⟩ ⟨15397, 6249⟩⟩).mem x →
  0 < restGamma4Target ⟨qG1, iyoLm, q0, q0, false⟩ x :=
  concav_step_eq (ax := 0) (by intro i; fin_cases i <;> simp only [vec6, qrVal] <;> norm_num)
    (d2Slot1_of_tree ConcavCerts3.iyo_rL) iyo_rLL_ok iyo_rLH_ok (by intro i; fin_cases i <;> exact
    ⟨rfl, rfl⟩) (by intro i; fin_cases i <;> exact ⟨rfl, rfl⟩) (by intro i; fin_cases i <;> exact
    ⟨rfl, rfl⟩)
private theorem iyo_rHLL_ok : ∀ x, (tBox ⟨vec6 ⟨6627, 2499⟩ ⟨2001, 999⟩ ⟨2, 0⟩ ⟨15397, 6249⟩ ⟨2, 0⟩
  ⟨2, 0⟩, vec6 ⟨6627, 2499⟩ ⟨15397, 6249⟩ ⟨2, 0⟩ ⟨15397, 6249⟩ ⟨15397, 6249⟩ ⟨15397, 6249⟩⟩).mem x →
  0 < restGamma4Target ⟨qG1, iyoLm, q0, q0, false⟩ x :=
  concav_step_eq (ax := 4) (by intro i; fin_cases i <;> simp only [vec6, qrVal] <;> norm_num)
    (d2Slot1_of_tree ConcavCerts4.iyo_rHLL) iyo_rHLLL_ok iyo_rHLLH_ok (by intro i; fin_cases i <;>
    exact ⟨rfl, rfl⟩) (by intro i; fin_cases i <;> exact ⟨rfl, rfl⟩) (by intro i; fin_cases i <;>
    exact ⟨rfl, rfl⟩)
private theorem iyo_rHL_ok : ∀ x, (tBox ⟨vec6 ⟨6627, 2499⟩ ⟨2001, 999⟩ ⟨2, 0⟩ ⟨15397, 6249⟩ ⟨2, 0⟩
  ⟨2, 0⟩, vec6 ⟨6627, 2499⟩ ⟨15397, 6249⟩ ⟨15397, 6249⟩ ⟨15397, 6249⟩ ⟨15397, 6249⟩ ⟨15397,
  6249⟩⟩).mem x → 0 < restGamma4Target ⟨qG1, iyoLm, q0, q0, false⟩ x :=
  concav_step_eq (ax := 2) (by intro i; fin_cases i <;> simp only [vec6, qrVal] <;> norm_num)
    (d2Slot1_of_tree ConcavCerts4.iyo_rHL) iyo_rHLL_ok iyo_rHLH_ok (by intro i; fin_cases i <;>
    exact ⟨rfl, rfl⟩) (by intro i; fin_cases i <;> exact ⟨rfl, rfl⟩) (by intro i; fin_cases i <;>
    exact ⟨rfl, rfl⟩)
private theorem iyo_rHHL_ok : ∀ x, (tBox ⟨vec6 ⟨22627417, 7999999⟩ ⟨2001, 999⟩ ⟨2, 0⟩ ⟨15397, 6249⟩
  ⟨2, 0⟩ ⟨2, 0⟩, vec6 ⟨22627417, 7999999⟩ ⟨15397, 6249⟩ ⟨2, 0⟩ ⟨15397, 6249⟩ ⟨15397, 6249⟩ ⟨15397,
  6249⟩⟩).mem x → 0 < restGamma4Target ⟨qG1, iyoLm, q0, q0, false⟩ x :=
  concav_step_eq (ax := 4) (by intro i; fin_cases i <;> simp only [vec6, qrVal] <;> norm_num)
    (d2Slot1_of_tree ConcavCerts5.iyo_rHHL) iyo_rHHLL_ok iyo_rHHLH_ok (by intro i; fin_cases i <;>
    exact ⟨rfl, rfl⟩) (by intro i; fin_cases i <;> exact ⟨rfl, rfl⟩) (by intro i; fin_cases i <;>
    exact ⟨rfl, rfl⟩)
private theorem iyo_rHH_ok : ∀ x, (tBox ⟨vec6 ⟨22627417, 7999999⟩ ⟨2001, 999⟩ ⟨2, 0⟩ ⟨15397, 6249⟩
  ⟨2, 0⟩ ⟨2, 0⟩, vec6 ⟨22627417, 7999999⟩ ⟨15397, 6249⟩ ⟨15397, 6249⟩ ⟨15397, 6249⟩ ⟨15397, 6249⟩
  ⟨15397, 6249⟩⟩).mem x → 0 < restGamma4Target ⟨qG1, iyoLm, q0, q0, false⟩ x :=
  concav_step_eq (ax := 2) (by intro i; fin_cases i <;> simp only [vec6, qrVal] <;> norm_num)
    (d2Slot1_of_tree ConcavCerts5.iyo_rHH) iyo_rHHL_ok iyo_rHHH_ok (by intro i; fin_cases i <;>
    exact ⟨rfl, rfl⟩) (by intro i; fin_cases i <;> exact ⟨rfl, rfl⟩) (by intro i; fin_cases i <;>
    exact ⟨rfl, rfl⟩)
private theorem iyo_rH_ok : ∀ x, (tBox ⟨vec6 ⟨6627, 2499⟩ ⟨2001, 999⟩ ⟨2, 0⟩ ⟨15397, 6249⟩ ⟨2, 0⟩
  ⟨2, 0⟩, vec6 ⟨22627417, 7999999⟩ ⟨15397, 6249⟩ ⟨15397, 6249⟩ ⟨15397, 6249⟩ ⟨15397, 6249⟩ ⟨15397,
  6249⟩⟩).mem x → 0 < restGamma4Target ⟨qG1, iyoLm, q0, q0, false⟩ x :=
  concav_step_eq (ax := 0) (by intro i; fin_cases i <;> simp only [vec6, qrVal] <;> norm_num)
    (d2Slot1_of_tree ConcavCerts4.iyo_rH) iyo_rHL_ok iyo_rHH_ok (by intro i; fin_cases i <;> exact
    ⟨rfl, rfl⟩) (by intro i; fin_cases i <;> exact ⟨rfl, rfl⟩) (by intro i; fin_cases i <;> exact
    ⟨rfl, rfl⟩)
private theorem iyo_r_ok : ∀ x, (tBox ⟨vec6 ⟨6627, 2499⟩ ⟨2001, 999⟩ ⟨2, 0⟩ ⟨2, 0⟩ ⟨2, 0⟩ ⟨2, 0⟩,
  vec6 ⟨22627417, 7999999⟩ ⟨15397, 6249⟩ ⟨15397, 6249⟩ ⟨15397, 6249⟩ ⟨15397, 6249⟩ ⟨15397,
  6249⟩⟩).mem x → 0 < restGamma4Target ⟨qG1, iyoLm, q0, q0, false⟩ x :=
  concav_step_eq (ax := 3) (by intro i; fin_cases i <;> simp only [vec6, qrVal] <;> norm_num)
    iyo_r_d2_ok iyo_rL_ok iyo_rH_ok (by intro i; fin_cases i <;> exact ⟨rfl, rfl⟩) (by
      intro i
      fin_cases i <;> exact ⟨rfl, rfl⟩) (by intro i; fin_cases i <;> exact ⟨rfl, rfl⟩)

theorem nliTskRIBCYXUsym : bank_TSKAJXYRIBCYXUsym := by
  unfold bank_TSKAJXYRIBCYXUsym
  intro y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h
  have hmem : (tBox ribBox).mem (vec6 y1 y2 y3 y4 y5 y6) := fun i => by
    fin_cases i <;>
      simp only [tBox, ribBox, q2, q2001, qHmHi, vec6] <;>
      norm_num <;>
      exact ⟨by linarith, by linarith [two_hminus_hi_rat]⟩
  have hpos_b : ∀ i : Fin 6, 0 < (qrVal (ribBox.lo i) : ℝ) := fun i => by
    fin_cases i <;> simp only [ribBox, q2, q2001, vec6, qrVal] <;> norm_num
  have hrib_lm : ∀ ax : Fin 6, (fun i => ribLm (tetInv ax i)) = ribLm := fun ax =>
    funext fun i => by fin_cases ax <;> fin_cases i <;> rfl
  have hsub_ij : ∀ i j : Fin 6, (qrVal (ribSymBox.lo i) : ℝ) ≤ (qrVal (ribBox.lo j) : ℝ) ∧
      (qrVal (ribBox.hi j) : ℝ) ≤ (qrVal (ribSymBox.hi i) : ℝ) := fun i j => by
    fin_cases i <;> fin_cases j <;> simp only [ribSymBox, ribBox, q2, q2001, qHmHi, vec6, qrVal] <;>
      norm_num
  have hpos : 0 < restGamma4Target ⟨qG1, ribLm, q0, q0, false⟩ (vec6 y1 y2 y3 y4 y5 y6) :=
    checkCornersOnly_sound qG1 ribLm q0 q0 [0, 1, 2, 3, 4, 5] ribBox ConcavCerts2.rib_corners_ok
      hpos_b
      (fun ax _ y hy => by
        have h0 : D2Slot1OK qG1 ribLm (tetPerm ax 0) ⟨0, 0⟩ ribSymBox :=
          d2Slot1_of_eq_bIdx_zero (bIdx1 := 1) (bIdx2 := tetPerm ax 0) rib_sym_d2_ok
        have hd2 : D2Slot1OK qG1 (fun i => ribLm (tetInv ax i)) (tetPerm ax 0) q0 (permBox (tetInv
          ax) ribBox) := by
          rw [hrib_lm ax]
          exact d2Slot1_of_sub (fun i => hsub_ij i (tetInv ax i)) h0
        exact d2Axis_reduce_of_ok hd2 hpos_b hy)
      (vec6 y1 y2 y3 y4 y5 y6) hmem
  have hlm : ∀ i : Fin 6, if (cfgTsk true).lmMask i then vec6 y1 y2 y3 y4 y5 y6 i ≤ 2 * h0 else 2 *
    h0 ≤ vec6 y1 y2 y3 y4 y5 y6 i := by
    intro i; fin_cases i <;> simp only [cfgTsk, vec6, ↓reduceIte] <;> linarith
      [two_hminus_lt_two_h0]
  have hcfg : (⟨qG1, ribLm, q0, q0, false⟩ : RestFormulaCfg) = cfgTsk true := rfl
  have heq : restGamma4Target ⟨qG1, ribLm, q0, q0, false⟩ (vec6 y1 y2 y3 y4 y5 y6) = gamma4fgcy y1
    y2 y3 y4 y5 y6 lmfun := by
    rw [hcfg, ← restGamma4F_eq_target (cfgTsk true) _ hlm]; exact cfgTsk_eq true y1 y2 y3 y4 y5 y6
  exact Or.inl (heq ▸ hpos)

theorem nliTskIYOUOBFsym : bank_TSKAJXYIYOUOBFsym := by
  unfold bank_TSKAJXYIYOUOBFsym
  intro y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h
  have hmem : (tBox iyoBox).mem (vec6 y1 y2 y3 y4 y5 y6) := fun i => by
    fin_cases i <;>
      simp only [tBox, iyoBox, qHp, qS8Hi, q2001, q2, qHmHi, vec6] <;>
      norm_num <;>
      first
        | exact ⟨by linarith [two_hplus_rat], le_trans h1h sqrt8_le_rat⟩
        | exact ⟨by linarith, by linarith [two_hminus_hi_rat]⟩
  have hpos : 0 < restGamma4Target ⟨qG1, iyoLm, q0, q0, false⟩ (vec6 y1 y2 y3 y4 y5 y6) :=
    iyo_r_ok (vec6 y1 y2 y3 y4 y5 y6) hmem
  have hlm : ∀ i : Fin 6, if (cfgTsk false).lmMask i then vec6 y1 y2 y3 y4 y5 y6 i ≤ 2 * h0 else 2 *
    h0 ≤ vec6 y1 y2 y3 y4 y5 y6 i := by
    intro i; fin_cases i <;>
      simp only [cfgTsk, vec6, Bool.false_eq_true, ↓reduceIte] <;>
      first | linarith [two_h0_lt_two_hplus] | linarith [two_hminus_lt_two_h0]
  have hcfg : (⟨qG1, iyoLm, q0, q0, false⟩ : RestFormulaCfg) = cfgTsk false := rfl
  have heq : restGamma4Target ⟨qG1, iyoLm, q0, q0, false⟩ (vec6 y1 y2 y3 y4 y5 y6) = gamma4fgcy y1
    y2 y3 y4 y5 y6 lmfun := by
    rw [hcfg, ← restGamma4F_eq_target (cfgTsk false) _ hlm]; exact cfgTsk_eq false y1 y2 y3 y4 y5 y6
  exact Or.inl (le_of_lt (heq ▸ hpos))

end TargetAConcav

end Kepler.Nli.RestCompact.CloseW1A
