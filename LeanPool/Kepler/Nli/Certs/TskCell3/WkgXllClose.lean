/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
module

public import LeanPool.Kepler.Nli.Certs.TskCell3.WkgXllCore
public import LeanPool.Kepler.Nli.Certs.TskCell3.QPadeAnalyticSound
public import LeanPool.Kepler.Nli.Engines.RestCompact.Analytic56Bridge
public import LeanPool.Kepler.Nli.Certs.TskCell3.Shards.QPadeAll
public import LeanPool.Kepler.Nli.Certs.TskCell3.Shards.Xll2DAll
public import LeanPool.Kepler.Nli.Certs.TskCell3.Shards.Wkg2DAll
public import LeanPool.Kepler.Nli.Certs.RestCompact.SharedW0
public import LeanPool.Kepler.Text.Packing.PA21.Tsk034Capstone

/-!
# Wkg Xll Close

Kepler.Nli.TskCell3.WkgXllClose — Unconditional True-Standard-Three Closure of
BOTH `nliTskXLLIPLS` AND `nliTskWKGUESBsym` via a single 0-`sqrt` 0-`atan` Padé `[3,2]`
derivative certificate (`QPadeAll`, 327 pure-rational `Flat56` leaves) + 2D face certs
(`Xll2DAll` 143L, `Wkg2DAll` 208L).

Trust: True Standard Three (`[propext, Classical.choice, Quot.sound]`), 0 `sorryAx`.
-/

@[expose] public section

namespace Kepler.Nli.TskCell3

open Kepler.Text
open OxI (idxGetG nthOptG)
open Kepler.Nli.Engines.OxCompact (CBox6 vec6 tBox qrToQ qrToQ_def FoldI evalOxFun evalOxFunI
  gchi0R gchi1R idxGetG_append idxGetG_cons_top fold_append_chain deltaXY mk2 mkc mk7 dXPartY
    dihYPerm
  dXPartY_eq_dX4_0 dXPartY_eq_dX4_1 dXPartY_eq_dX4_2
  dXPartY_eq_dX4_3 dXPartY_eq_dX4_4 dXPartY_eq_dX4_5
  cOxIdx1 cOxIdx2 cOxIdx3)
open Kepler.Nli.Engines.RestCompact
open Kepler.Nli.RestCompact.SharedW0 (two_hminus_hi_rat two_h0_rat two_hplus_rat sqrt8_le_rat
  pin_axis_down_left tBox_pos_of_ge2)
open Kepler.Nli.TskCell3.Shards


private def qrLeRat (q : OxI.QR) (num : Int) (den : Nat) : Bool := decide (q.n * den ≤ num * (q.d +
  1))
private def ratLeQr (num : Int) (den : Nat) (q : OxI.QR) : Bool := decide (num * (q.d + 1) ≤ q.n *
  den)

private theorem qrLeRat_sound {q : OxI.QR} {num : Int} {den : Nat} (hd : 0 < den)
    (h : qrLeRat q num den = true) : (qrToQ q : ℝ) ≤ (num : ℝ) / den := by
  have h1 : q.n * den ≤ num * (q.d + 1) := of_decide_eq_true h
  rw [Kepler.Nli.RestCompact.SharedW0.qrToQ_toR, div_le_div_iff₀ (by positivity) (by positivity)]
  exact_mod_cast h1

private theorem ratLeQr_sound {q : OxI.QR} {num : Int} {den : Nat} (hd : 0 < den)
    (h : ratLeQr num den q = true) : (num : ℝ) / den ≤ (qrToQ q : ℝ) := by
  have h1 : num * (q.d + 1) ≤ q.n * den := of_decide_eq_true h
  rw [Kepler.Nli.RestCompact.SharedW0.qrToQ_toR, div_le_div_iff₀ (by positivity) (by positivity)]
  exact_mod_cast h1

private def checkBoxLoGe2 (b : CBox6) : Bool :=
  (List.finRange 6).all fun i => ratLeQr 2 1 (b.lo i)

private theorem checkBoxLoGe2_sound {b : CBox6} (h : checkBoxLoGe2 b = true) :
    ∀ i : Fin 6, (2 : ℝ) ≤ (qrToQ (b.lo i) : ℝ) := fun i => by
  simp only [checkBoxLoGe2, List.all_eq_true] at h
  have := ratLeQr_sound (by norm_num) (h i (List.mem_finRange i)); norm_num at this; exact this

private def checkBoxLm (lm : Fin 6 → Bool) (b : CBox6) : Bool :=
  (List.finRange 6).all fun i => if lm i then qrLeRat (b.hi i) 63 25 else ratLeQr 63 25 (b.lo i)

private theorem checkBoxLm_sound {b : CBox6} (h : checkBoxLm cfgXll.lmMask b = true) :
    ∀ x : Fin 6 → ℝ, (tBox b).mem x → ∀ i : Fin 6, if cfgXll.lmMask i then x i ≤ 2 * h0 else 2 * h0
      ≤ x i := fun x hx i => by
  simp only [checkBoxLm, List.all_eq_true] at h
  simp only [tBox] at hx
  have hi := h i (List.mem_finRange i)
  rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5) with rfl | rfl |
    rfl | rfl | rfl | rfl <;>
    simp only [cfgXll, vec6, Bool.false_eq_true, ↓reduceIte] at hi ⊢
  · have hb := ratLeQr_sound (by norm_num) hi; norm_num at hb; linarith [(hx 0).1, two_h0_rat]
  · have hb := qrLeRat_sound (by norm_num) hi; norm_num at hb; linarith [(hx 1).2, two_h0_rat]
  · have hb := qrLeRat_sound (by norm_num) hi; norm_num at hb; linarith [(hx 2).2, two_h0_rat]
  · have hb := ratLeQr_sound (by norm_num) hi; norm_num at hb; linarith [(hx 3).1, two_h0_rat]
  · have hb := qrLeRat_sound (by norm_num) hi; norm_num at hb; linarith [(hx 4).2, two_h0_rat]
  · have hb := qrLeRat_sound (by norm_num) hi; norm_num at hb; linarith [(hx 5).2, two_h0_rat]

private def checkInBox (b : CBox6) (loN : Fin 6 → Int) (loD : Fin 6 → Nat)
    (hiN : Fin 6 → Int) (hiD : Fin 6 → Nat) : Bool :=
  (List.finRange 6).all fun i =>
    (loD i != 0) && (hiD i != 0) && ratLeQr (loN i) (loD i) (b.lo i) && qrLeRat (b.hi i) (hiN i)
      (hiD i)

private theorem checkInBox_sound {b : CBox6} {loN hiN : Fin 6 → Int} {loD hiD : Fin 6 → Nat}
    (h : checkInBox b loN loD hiN hiD = true) :
    ∀ z : Fin 6 → ℝ, (tBox b).mem z → ∀ i : Fin 6, (loN i : ℝ) / loD i ≤ z i ∧ z i ≤ (hiN i : ℝ) /
      hiD i := by
  simp only [checkInBox, List.all_eq_true, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
  intro z hz i
  have hb := h i (List.mem_finRange i)
  exact ⟨le_trans (ratLeQr_sound (Nat.pos_of_ne_zero hb.1.1.1) hb.1.2) (hz i).1,
         le_trans (hz i).2 (qrLeRat_sound (Nat.pos_of_ne_zero hb.1.1.2) hb.2)⟩

private def checkSubBox (b : CBox6) (loN : Fin 6 → Int) (loD : Fin 6 → Nat)
    (hiN : Fin 6 → Int) (hiD : Fin 6 → Nat) : Bool :=
  (List.finRange 6).all fun i =>
    (loD i != 0) && (hiD i != 0) && qrLeRat (b.lo i) (loN i) (loD i) && ratLeQr (hiN i) (hiD i)
      (b.hi i)

private theorem mem_box_6 {b : CBox6} {loN hiN : Fin 6 → Int} {loD hiD : Fin 6 → Nat}
    (h : checkSubBox b loN loD hiN hiD = true)
    {x0 x1 x2 x3 x4 x5 : ℝ}
    (h0 : (loN 0 : ℝ) / loD 0 ≤ x0 ∧ x0 ≤ (hiN 0 : ℝ) / hiD 0)
    (h1 : (loN 1 : ℝ) / loD 1 ≤ x1 ∧ x1 ≤ (hiN 1 : ℝ) / hiD 1)
    (h2 : (loN 2 : ℝ) / loD 2 ≤ x2 ∧ x2 ≤ (hiN 2 : ℝ) / hiD 2)
    (h3 : (loN 3 : ℝ) / loD 3 ≤ x3 ∧ x3 ≤ (hiN 3 : ℝ) / hiD 3)
    (h4 : (loN 4 : ℝ) / loD 4 ≤ x4 ∧ x4 ≤ (hiN 4 : ℝ) / hiD 4)
    (h5 : (loN 5 : ℝ) / loD 5 ≤ x5 ∧ x5 ≤ (hiN 5 : ℝ) / hiD 5) :
    (tBox b).mem (vec6 x0 x1 x2 x3 x4 x5) := by
  simp only [checkSubBox, List.all_eq_true, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
  intro i
  have hb := h i (List.mem_finRange i)
  have hL := qrLeRat_sound (Nat.pos_of_ne_zero hb.1.1.1) hb.1.2
  have hR := ratLeQr_sound (Nat.pos_of_ne_zero hb.1.1.2) hb.2
  fin_cases i <;> simp only [vec6] at hL hR ⊢
  · exact ⟨le_trans hL h0.1, le_trans h0.2 hR⟩
  · exact ⟨le_trans hL h1.1, le_trans h1.2 hR⟩
  · exact ⟨le_trans hL h2.1, le_trans h2.2 hR⟩
  · exact ⟨le_trans hL h3.1, le_trans h3.2 hR⟩
  · exact ⟨le_trans hL h4.1, le_trans h4.2 hR⟩
  · exact ⟨le_trans hL h5.1, le_trans h5.2 hR⟩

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

/-! ## 0. O(1) `FoldI` Prefix Stepping Helpers -/

private theorem nthOptG_zero {α : Type} (x : α) (xs : List α) : nthOptG (x :: xs) 0 = some x := rfl
private theorem nthOptG_ofNat {α : Type} (x : α) (xs : List α) (n : Nat) (h : n ≠ 0) :
    nthOptG (x :: xs) n = nthOptG xs (n - 1) := by cases n <;> simp_all [nthOptG]

private theorem nthOptG_app_lt {α : Type} : ∀ (m acc : List α) {k : Nat}, k < m.length →
    nthOptG (m ++ acc) k = nthOptG m k
  | [], _, _, hk => absurd hk (Nat.not_lt_zero _)
  | _ :: _, _, 0, _ => rfl
  | _ :: ms, acc, _ + 1, hk => nthOptG_app_lt ms acc (Nat.lt_of_succ_lt_succ hk)

private theorem idxG_app_lt' {α : Type} {m acc : List α} {base k : Nat} (hb : acc.length = base)
    (hk : k < base) : idxGetG (m ++ acc) k = idxGetG acc k :=
  idxGetG_append m acc k (hb.symm ▸ hk)

private theorem idxG_app_ge {α : Type} {m acc : List α} {base k : Nat} (hb : acc.length = base)
    (h1 : base ≤ k) (h2 : k < base + m.length) :
    idxGetG (m ++ acc) k = nthOptG m (m.length - 1 - (k - base)) := by
  unfold idxGetG
  have hlen : (m ++ acc).length = m.length + base := by rw [List.length_append, hb]
  rw [hlen, show m.length + base - 1 - k = m.length - 1 - (k - base) by omega]
  exact nthOptG_app_lt m acc (by omega)

private theorem idxG_head_app {α : Type} (f : α) (m acc : List α) {k : Nat}
    (hk : k = acc.length + m.length) : idxGetG ((f :: m) ++ acc) k = some f := by
  rw [List.cons_append, show k = (m ++ acc).length by simp [hk]; omega]
  exact idxGetG_cons_top f (m ++ acc)

private theorem foldI_cons_app {α : Type} {n : Nat} {step : List α → OxI.NNode n → Option α}
    {nd : OxI.NNode n} {ns : List (OxI.NNode n)} {m acc : List α} :
    FoldI step (nd :: ns) (m ++ acc) =
      match step (m ++ acc) nd with | some v => FoldI step ns ((v :: m) ++ acc) | none => none :=
        rfl

private theorem foldI_nil_app {α : Type} {n : Nat} {step : List α → OxI.NNode n → Option α}
    {m acc : List α} : FoldI step [] (m ++ acc) = some (m ++ acc) := rfl

/-! ## 1. Analytic Padé `[3,2]` Upper Bound on `arctan t` (`t ≥ 0`) -/

private theorem arctan_le_pade32 {t : ℝ} (ht : 0 ≤ t) :
    Real.arctan t ≤ (4 / 9 : ℝ) * t + (25 / 9 : ℝ) * t / (5 + 3 * t ^ 2) := by
  let g : ℝ → ℝ := fun u => (4 / 9 : ℝ) * u + (25 / 9 : ℝ) * u / (5 + 3 * u ^ 2) - Real.arctan u
  have hg_deriv : ∀ u : ℝ, HasDerivAt g (4 * u ^ 6 / ((1 + u ^ 2) * (5 + 3 * u ^ 2) ^ 2)) u := fun u
    => by
    have hden : (5 + 3 * u ^ 2 : ℝ) ≠ 0 := by positivity
    have h1u : (1 + u ^ 2 : ℝ) ≠ 0 := by positivity
    have hq := (((hasDerivAt_id u).const_mul (25 / 9 : ℝ)).div
      ((((hasDerivAt_pow 2 u).const_mul 3).const_add 5)) hden)
    exact ((((hasDerivAt_id u).const_mul (4 / 9 : ℝ)).add hq).sub (Real.hasDerivAt_arctan
      u)).congr_deriv
      (by dsimp only [id_eq]; field_simp [hden, h1u]; ring)
  have hmono : MonotoneOn g (Set.Ici 0) := monotoneOn_of_deriv_nonneg (convex_Ici 0)
    (fun u _ => (hg_deriv u).continuousAt.continuousWithinAt)
    (fun u _ => (hg_deriv u).differentiableAt.differentiableWithinAt)
    (fun u _ => by rw [(hg_deriv u).deriv]; positivity)
  have h0 : g 0 ≤ g t := hmono Set.self_mem_Ici ht ht
  simp only [g, mul_zero, zero_div, add_zero, Real.arctan_zero, sub_zero] at h0; linarith

private theorem gchi1R_pos : 0 < gchi1R := by
  have hm2 := Kepler.Nli.Engines.OxCompact.mm2_bounds_real.1
  unfold gchi1R; exact div_pos (mul_pos (by norm_num) (div_pos (by linarith) Real.pi_pos)) (by
    norm_num)

private theorem sqrt_mul_dihYPerm1_le_pade {x : Fin 6 → ℝ}
    (hy1 : 0 < x 1) (hD : 0 < deltaXY x) (hd5 : 0 < dXPartY 4 x) :
    Real.sqrt (deltaXY x) * dihYPerm 1 x ≤
      (8 / 9 : ℝ) * (x 1 * deltaXY x * (dXPartY 4 x)⁻¹) +
      (50 / 9 : ℝ) * (x 1 * deltaXY x * dXPartY 4 x *
        (5 * (dXPartY 4 x * dXPartY 4 x) + 12 * (x 1 * x 1 * deltaXY x))⁻¹) := by
  set D := deltaXY x; set d5 := dXPartY 4 x
  have hD_perm : deltaX (x 1 * x 1) (x 2 * x 2) (x 0 * x 0) (x 4 * x 4) (x 5 * x 5) (x 3 * x 3) = D
    := by
    unfold D deltaXY deltaX; ring
  have hdih : dihYPerm 1 x = Real.arctan (2 * x 1 * Real.sqrt D / d5) := by
    change dihY (x 1) (x 2) (x 0) (x 4) (x 5) (x 3) = _
    rw [Kepler.Nli.Engines.OxCompact.dihY_eq_atn hy1 (by rwa [hD_perm]), hD_perm, dXPartY_eq_dX4_4
      x,
        show Real.sqrt (4 * (x 1 * x 1) * D) = 2 * x 1 * Real.sqrt D by
          rw [show 4 * (x 1 * x 1) * D = (2 * x 1) ^ 2 * D by ring, Real.sqrt_mul (by positivity),
            Real.sqrt_sq (by positivity)],
        ← div_eq_mul_inv, neg_div, Real.arctan_neg]
    have hinv := Real.arctan_inv_of_pos (show 0 < 2 * x 1 * Real.sqrt D / d5 by positivity)
    rw [inv_div] at hinv; linarith
  rw [hdih]
  set t := 2 * x 1 * Real.sqrt D / d5
  refine le_trans (mul_le_mul_of_nonneg_left (arctan_le_pade32 (by positivity)) (Real.sqrt_nonneg
    D)) (le_of_eq ?_)
  have hsD2 : Real.sqrt D ^ 2 = D := Real.sq_sqrt hD.le
  have hd5ne : d5 ≠ 0 := ne_of_gt hd5
  have hden2 : (5 * (d5 * d5) + 12 * (x 1 * x 1 * D) : ℝ) ≠ 0 := by positivity
  have ht2 : t ^ 2 = 4 * (x 1 * x 1) * D / (d5 * d5) := by
    dsimp only [t]; rw [div_pow, mul_pow, mul_pow, hsD2]; ring
  have h1 : Real.sqrt D * ((4 / 9 : ℝ) * t) = (8 / 9 : ℝ) * (x 1 * D * d5⁻¹) := by
    dsimp only [t]; rw [show Real.sqrt D * ((4 / 9 : ℝ) * (2 * x 1 * Real.sqrt D / d5)) =
      (8 / 9 : ℝ) * (x 1 * Real.sqrt D ^ 2 * d5⁻¹) by ring, hsD2]
  have h2 : Real.sqrt D * ((25 / 9 : ℝ) * t / (5 + 3 * t ^ 2)) =
      (50 / 9 : ℝ) * (x 1 * D * d5 * (5 * (d5 * d5) + 12 * (x 1 * x 1 * D))⁻¹) := by
    rw [ht2, show 5 + 3 * (4 * (x 1 * x 1) * D / (d5 * d5)) =
        (5 * (d5 * d5) + 12 * (x 1 * x 1 * D)) / (d5 * d5) by field_simp [hd5ne]; ring]
    dsimp only [t]
    rw [show Real.sqrt D * ((25 / 9 : ℝ) * (2 * x 1 * Real.sqrt D / d5) /
          ((5 * (d5 * d5) + 12 * (x 1 * x 1 * D)) / (d5 * d5))) =
        (50 / 9 : ℝ) * (x 1 * Real.sqrt D ^ 2 * d5 * (5 * (d5 * d5) + 12 * (x 1 * x 1 * D))⁻¹) by
          field_simp [hd5ne, hden2]; ring, hsD2]
  rw [mul_add, h1, h2]

/-! ## 2. Exact Target & Fold Soundness of `mkQPadeCFNodes` -/

noncomputable def qPadeCFTarget (x : Fin 6 → ℝ) : ℝ :=
  let diffC (k : Fin 6) : ℝ := restDerivCoef cfgXll k x * x 1 - restDerivCoef cfgXll 1 x * x k
  let upsA := upsX (x 1 * x 1) (x 0 * x 0) (x 5 * x 5)
  let upsB := upsX (x 1 * x 1) (x 2 * x 2) (x 3 * x 3)
  let alg :=
    x 1 * dXPartY 1 x * (1 / 12 : ℝ)
    + diffC 4 * x 4 * 2
    - (diffC 0 * x 0 * dXPartY 2 x + diffC 5 * x 5 * dXPartY 3 x) * upsA⁻¹ * 2
    - (diffC 2 * x 2 * dXPartY 0 x + diffC 3 * x 3 * dXPartY 5 x) * upsB⁻¹ * 2
  let D := deltaXY x
  let d5 := dXPartY 4 x
  let pDen := 5 * (d5 * d5) + 12 * (x 1 * x 1 * D)
  alg - gchi1R * ((8 / 9 : ℝ) * (x 1 * D * d5⁻¹) + (50 / 9 : ℝ) * (x 1 * D * d5 * pDen⁻¹))

theorem qPadeCFTarget_le_restDerivTarget {x : Fin 6 → ℝ}
    (hy1 : 0 < x 1) (hD : 0 < deltaXY x) (hd5 : 0 < dXPartY 4 x) :
    qPadeCFTarget x ≤ restDerivTarget 1 cfgXll x := by
  have hmul := mul_le_mul_of_nonneg_left (sqrt_mul_dihYPerm1_le_pade hy1 hD hd5) gchi1R_pos.le
  have hgQ : (qrToQ cfgXll.gQ : ℝ) = 1 := by unfold cfgXll; simp only [qrToQ_def]; norm_num
  unfold qPadeCFTarget restDerivTarget
  rw [show schlafliAxisTable 1 = (4, 0, 5, 2, 3, 2, 3, 0, 5) from rfl]; dsimp only
  rw [show fin6Of 0 = 0 from rfl, show fin6Of 2 = 2 from rfl, show fin6Of 3 = 3 from rfl,
      show fin6Of 4 = 4 from rfl, show fin6Of 5 = 5 from rfl, hgQ,
      show cfgXll.lmMask 1 = true from rfl, show cfgXll.hasBump = false from rfl]
  simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, add_zero, Fin.val_one]; linarith

/-! ## 3. Positivity of `d5` (`dXPartY 4`), `deltaXY`, and `restDerivTarget k` for all 4 wings -/

private theorem d5_pos_xll_wkg {x : Fin 6 → ℝ}
    (h0l : (6627 / 2500 : ℝ) ≤ x 0) (h1l : 2 ≤ x 1) (h1h : x 1 ≤ 15397 / 6250)
    (h2l : 2 ≤ x 2) (h2h : x 2 ≤ 15397 / 6250) (h3l : (6627 / 2500 : ℝ) ≤ x 3)
    (h4l : 2 ≤ x 4) (h4h : x 4 ≤ 15397 / 6250) (h5l : 2 ≤ x 5) (h5h : x 5 ≤ 15397 / 6250) :
    0 < dXPartY 4 x := by
  rw [← dXPartY_eq_dX4_4]; unfold deltaX4
  set x0 := x 0 * x 0; set x1 := x 1 * x 1; set x2 := x 2 * x 2
  set x3 := x 3 * x 3; set x4 := x 4 * x 4; set x5 := x 5 * x 5
  have hx0 : (7 : ℝ) ≤ x0 := by nlinarith only [h0l]
  have hx1 : (4 : ℝ) ≤ x1 ∧ x1 ≤ 6.07 := ⟨by nlinarith only [h1l], by nlinarith only [h1l, h1h]⟩
  have hx2 : (4 : ℝ) ≤ x2 ∧ x2 ≤ 6.07 := ⟨by nlinarith only [h2l], by nlinarith only [h2l, h2h]⟩
  have hx3 : (7 : ℝ) ≤ x3 := by nlinarith only [h3l]
  have hx4 : (4 : ℝ) ≤ x4 ∧ x4 ≤ 6.07 := ⟨by nlinarith only [h4l], by nlinarith only [h4l, h4h]⟩
  have hx5 : (4 : ℝ) ≤ x5 ∧ x5 ≤ 6.07 := ⟨by nlinarith only [h5l], by nlinarith only [h5l, h5h]⟩
  rw [show -x2 * x0 - x1 * x4 + x2 * x5 + x0 * x3 - x5 * x3 + x1 * (-x1 + x2 + x0 - x4 + x5 + x3) =
      (x0 - x5) * (x3 - x2) + x1 * (x0 + x2 + x3 + x5 - x1 - 2 * x4) by ring]
  have ht1 : 0 ≤ (x0 - x5) * (x3 - x2) := mul_nonneg (by linarith only [hx0, hx5.2]) (by linarith
    only [hx3, hx2.2])
  have ht2 : 0 < x1 * (x0 + x2 + x3 + x5 - x1 - 2 * x4) :=
    mul_pos (by linarith only [hx1.1]) (by linarith only [hx0, hx1.2, hx2.1, hx3, hx4.2, hx5.1])
  linarith only [ht1, ht2]

private theorem deltaX_concave_1 (x2 x3 x4 x5 x6 a b x : ℝ)
    (hx4 : 0 ≤ x4) (hax : a ≤ x) (hxb : x ≤ b) (hab : a < b) :
    min (deltaX a x2 x3 x4 x5 x6) (deltaX b x2 x3 x4 x5 x6) ≤ deltaX x x2 x3 x4 x5 x6 := by
  have hid : (b - a) * deltaX x x2 x3 x4 x5 x6 - (b - x) * deltaX a x2 x3 x4 x5 x6 -
      (x - a) * deltaX b x2 x3 x4 x5 x6 = x4 * (b - a) * (x - a) * (b - x) := by unfold deltaX; ring
  have hba : 0 < b - a := sub_pos.mpr hab
  have : 0 ≤ x4 * (b - a) * (x - a) * (b - x) :=
    mul_nonneg (mul_nonneg (mul_nonneg hx4 hba.le) (sub_nonneg.mpr hax)) (sub_nonneg.mpr hxb)
  nlinarith [min_le_left (deltaX a x2 x3 x4 x5 x6) (deltaX b x2 x3 x4 x5 x6),
             min_le_right (deltaX a x2 x3 x4 x5 x6) (deltaX b x2 x3 x4 x5 x6)]

private theorem deltaX_pos_of_corners {l1 u1 l2 u2 l3 u3 l4 u4 l5 u5 l6 u6 x1 x2 x3 x4 x5 x6 : ℝ}
    (h10 : 0 ≤ l1) (h20 : 0 ≤ l2) (h30 : 0 ≤ l3) (h40 : 0 ≤ l4) (h50 : 0 ≤ l5) (h60 : 0 ≤ l6)
    (h1lt : l1 < u1) (h2lt : l2 < u2) (h3lt : l3 < u3) (h4lt : l4 < u4) (h5lt : l5 < u5) (h6lt : l6
      < u6)
    (h1l : l1 ≤ x1) (h1h : x1 ≤ u1) (h2l : l2 ≤ x2) (h2h : x2 ≤ u2) (h3l : l3 ≤ x3) (h3h : x3 ≤ u3)
    (h4l : l4 ≤ x4) (h4h : x4 ≤ u4) (h5l : l5 ≤ x5) (h5h : x5 ≤ u5) (h6l : l6 ≤ x6) (h6h : x6 ≤ u6)
    (hcor : ∀ a1 a2 a3 a4 a5 a6 : ℝ, (a1 = l1 ∨ a1 = u1) → (a2 = l2 ∨ a2 = u2) →
      (a3 = l3 ∨ a3 = u3) → (a4 = l4 ∨ a4 = u4) → (a5 = l5 ∨ a5 = u5) → (a6 = l6 ∨ a6 = u6) →
      0 < deltaX a1 a2 a3 a4 a5 a6) :
    0 < deltaX x1 x2 x3 x4 x5 x6 := by
  have hs2 : ∀ a b c d e f, deltaX a b c d e f = deltaX b c a e f d := fun _ _ _ _ _ _ => by unfold
    deltaX; ring
  have hs3 : ∀ a b c d e f, deltaX a b c d e f = deltaX c a b f d e := fun _ _ _ _ _ _ => by unfold
    deltaX; ring
  have hs4 : ∀ a b c d e f, deltaX a b c d e f = deltaX d c e a f b := fun _ _ _ _ _ _ => by unfold
    deltaX; ring
  have hs5 : ∀ a b c d e f, deltaX a b c d e f = deltaX e a f b d c := fun _ _ _ _ _ _ => by unfold
    deltaX; ring
  have hs6 : ∀ a b c d e f, deltaX a b c d e f = deltaX f b d c e a := fun _ _ _ _ _ _ => by unfold
    deltaX; ring
  have c6 : ∀ a1 a2 a3 a4 a5, (a1=l1∨a1=u1) → (a2=l2∨a2=u2) → (a3=l3∨a3=u3) → (a4=l4∨a4=u4) →
    (a5=l5∨a5=u5) →
      0 < deltaX a1 a2 a3 a4 a5 x6 := fun _ _ _ _ _ h1 h2 h3 h4 h5 => by
    rw [hs6]; exact lt_of_lt_of_le (lt_min (by rw [← hs6]; exact hcor _ _ _ _ _ _ h1 h2 h3 h4 h5
      (Or.inl rfl))
      (by rw [← hs6]; exact hcor _ _ _ _ _ _ h1 h2 h3 h4 h5 (Or.inr rfl)))
      (deltaX_concave_1 _ _ _ _ _ l6 u6 x6 (by rcases h3 with rfl|rfl <;> linarith) h6l h6h h6lt)
  have c5 : ∀ a1 a2 a3 a4, (a1=l1∨a1=u1) → (a2=l2∨a2=u2) → (a3=l3∨a3=u3) → (a4=l4∨a4=u4) →
      0 < deltaX a1 a2 a3 a4 x5 x6 := fun _ _ _ _ h1 h2 h3 h4 => by
    rw [hs5]; exact lt_of_lt_of_le (lt_min (by rw [← hs5]; exact c6 _ _ _ _ _ h1 h2 h3 h4 (Or.inl
      rfl))
      (by rw [← hs5]; exact c6 _ _ _ _ _ h1 h2 h3 h4 (Or.inr rfl)))
      (deltaX_concave_1 _ _ _ _ _ l5 u5 x5 (by rcases h2 with rfl|rfl <;> linarith) h5l h5h h5lt)
  have c4 : ∀ a1 a2 a3, (a1=l1∨a1=u1) → (a2=l2∨a2=u2) → (a3=l3∨a3=u3) → 0 < deltaX a1 a2 a3 x4 x5 x6
    := fun _ _ _ h1 h2 h3 => by
    rw [hs4]; exact lt_of_lt_of_le (lt_min (by rw [← hs4]; exact c5 _ _ _ _ h1 h2 h3 (Or.inl rfl))
      (by rw [← hs4]; exact c5 _ _ _ _ h1 h2 h3 (Or.inr rfl)))
      (deltaX_concave_1 _ _ _ _ _ l4 u4 x4 (by rcases h1 with rfl|rfl <;> linarith) h4l h4h h4lt)
  have c3 : ∀ a1 a2, (a1=l1∨a1=u1) → (a2=l2∨a2=u2) → 0 < deltaX a1 a2 x3 x4 x5 x6 := fun _ _ h1 h2
    => by
    rw [hs3]; exact lt_of_lt_of_le (lt_min (by rw [← hs3]; exact c4 _ _ _ h1 h2 (Or.inl rfl))
      (by rw [← hs3]; exact c4 _ _ _ h1 h2 (Or.inr rfl)))
      (deltaX_concave_1 _ _ _ _ _ l3 u3 x3 (by linarith) h3l h3h h3lt)
  have c2 : ∀ a1, (a1=l1∨a1=u1) → 0 < deltaX a1 x2 x3 x4 x5 x6 := fun _ h1 => by
    rw [hs2]; exact lt_of_lt_of_le (lt_min (by rw [← hs2]; exact c3 _ _ h1 (Or.inl rfl))
      (by rw [← hs2]; exact c3 _ _ h1 (Or.inr rfl)))
      (deltaX_concave_1 _ _ _ _ _ l2 u2 x2 (by linarith) h2l h2h h2lt)
  exact lt_of_lt_of_le (lt_min (c2 l1 (Or.inl rfl)) (c2 u1 (Or.inr rfl)))
    (deltaX_concave_1 _ _ _ _ _ l1 u1 x1 (by linarith) h1l h1h h1lt)

private theorem dX_pos_xll {x : Fin 6 → ℝ}
    (h0l : (6627 / 2500 : ℝ) ≤ x 0) (h0h : x 0 ≤ 22627417 / 8000000)
    (h1l : 2 ≤ x 1) (h1h : x 1 ≤ 2.01) (h2l : 2 ≤ x 2) (h2h : x 2 ≤ 2.01)
    (h3l : (6627 / 2500 : ℝ) ≤ x 3) (h3h : x 3 ≤ 2.8)
    (h4l : 2 ≤ x 4) (h4h : x 4 ≤ 2.01) (h5l : 2 ≤ x 5) (h5h : x 5 ≤ 2.01) : 0 < deltaXY x := by
  unfold deltaXY
  refine deltaX_pos_of_corners (l1 := 70000 / 10000) (u1 := 80010 / 10000) (l2 := 40000 / 10000) (u2
    := 40401 / 10000)
    (l3 := 40000 / 10000) (u3 := 40401 / 10000) (l4 := 70000 / 10000) (u4 := 78400 / 10000)
    (l5 := 40000 / 10000) (u5 := 40401 / 10000) (l6 := 40000 / 10000) (u6 := 40401 / 10000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by nlinarith only [h0l]) (by nlinarith only [h0l, h0h]) (by nlinarith only [h1l]) (by nlinarith
      only [h1l, h1h])
    (by nlinarith only [h2l]) (by nlinarith only [h2l, h2h]) (by nlinarith only [h3l]) (by nlinarith
      only [h3l, h3h])
    (by nlinarith only [h4l]) (by nlinarith only [h4l, h4h]) (by nlinarith only [h5l]) (by nlinarith
      only [h5l, h5h])
    (checkDeltaXCorners_sound (D := 10000) (by norm_num)
      (by decide : checkDeltaXCorners 70000 80010 40000 40401 40000 40401 70000 78400 40000 40401
        40000 40401 = true))

private theorem dX_pos_wkg {x : Fin 6 → ℝ}
    (h0l : (6627 / 2500 : ℝ) ≤ x 0) (h0h : x 0 ≤ 22627417 / 8000000)
    (h1l : (2.01 : ℝ) ≤ x 1) (h1h : x 1 ≤ 15397 / 6250) (h2l : 2 ≤ x 2) (h2h : x 2 ≤ 15397 / 6250)
    (h3l : (6627 / 2500 : ℝ) ≤ x 3) (h3h : x 3 ≤ 22627417 / 8000000)
    (h4l : 2 ≤ x 4) (h4h : x 4 ≤ 15397 / 6250) (h5l : 2 ≤ x 5) (h5h : x 5 ≤ 15397 / 6250) : 0 <
      deltaXY x := by
  unfold deltaXY
  refine deltaX_pos_of_corners (l1 := 70000 / 10000) (u1 := 80010 / 10000) (l2 := 40401 / 10000) (u2
    := 60700 / 10000)
    (l3 := 40000 / 10000) (u3 := 60700 / 10000) (l4 := 70000 / 10000) (u4 := 80010 / 10000)
    (l5 := 40000 / 10000) (u5 := 60700 / 10000) (l6 := 40000 / 10000) (u6 := 60700 / 10000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by nlinarith only [h0l]) (by nlinarith only [h0l, h0h]) (by nlinarith only [h1l]) (by nlinarith
      only [h1l, h1h])
    (by nlinarith only [h2l]) (by nlinarith only [h2l, h2h]) (by nlinarith only [h3l]) (by nlinarith
      only [h3l, h3h])
    (by nlinarith only [h4l]) (by nlinarith only [h4l, h4h]) (by nlinarith only [h5l]) (by nlinarith
      only [h5l, h5h])
    (checkDeltaXCorners_sound (D := 10000) (by norm_num)
      (by decide : checkDeltaXCorners 70000 80010 40401 60700 40000 60700 70000 80010 40000 60700
        40000 60700 = true))

theorem qpade_pos_6d {x : Fin 6 → ℝ}
    (h0l : (6627 / 2500 : ℝ) ≤ x 0) (h0h : x 0 ≤ 22627417 / 8000000)
    (h1l : 2 ≤ x 1) (h1h : x 1 ≤ 15397 / 6250) (h2l : 2 ≤ x 2) (h2h : x 2 ≤ 15397 / 6250)
    (h3l : (6627 / 2500 : ℝ) ≤ x 3) (h3h : x 3 ≤ 22627417 / 8000000)
    (h4l : 2 ≤ x 4) (h4h : x 4 ≤ 15397 / 6250) (h5l : 2 ≤ x 5) (h5h : x 5 ≤ 15397 / 6250) :
    0 < qPadeCFTarget x := by
  have hmem : (tBox box_QPadeAll).mem x := by
    have hxvec : vec6 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) = x := funext fun i => by fin_cases i <;>
      rfl
    rw [← hxvec]
    exact mem_box_6 (show checkSubBox box_QPadeAll (vec6 6627 2 2 6627 2 2) (vec6 2500 1 1 2500 1 1)
      (vec6 22627417 15397 15397 22627417 15397 15397) (vec6 8000000 6250 6250 8000000 6250 6250) =
        true by decide)
      (by simp only [vec6]; exact ⟨by push_cast; exact h0l, by push_cast; exact h0h⟩)
      (by simp only [vec6]; exact ⟨by norm_num; exact h1l, by push_cast; exact h1h⟩)
      (by simp only [vec6]; exact ⟨by norm_num; exact h2l, by push_cast; exact h2h⟩)
      (by simp only [vec6]; exact ⟨by push_cast; exact h3l, by push_cast; exact h3h⟩)
      (by simp only [vec6]; exact ⟨by norm_num; exact h4l, by push_cast; exact h4h⟩)
      (by simp only [vec6]; exact ⟨by norm_num; exact h5l, by push_cast; exact h5h⟩)
  exact checkQPadeTree_sound tree_QPadeAll box_QPadeAll ok_QPadeAll x hmem

theorem wing_deriv_pos_6d (k : Fin 6) (hk : k = 1 ∨ k = 2 ∨ k = 4 ∨ k = 5) {x : Fin 6 → ℝ}
    (h0l : (6627 / 2500 : ℝ) ≤ x 0) (h0h : x 0 ≤ 22627417 / 8000000)
    (h1l : 2 ≤ x 1) (h1h : x 1 ≤ 15397 / 6250) (h2l : 2 ≤ x 2) (h2h : x 2 ≤ 15397 / 6250)
    (h3l : (6627 / 2500 : ℝ) ≤ x 3) (h3h : x 3 ≤ 22627417 / 8000000)
    (h4l : 2 ≤ x 4) (h4h : x 4 ≤ 15397 / 6250) (h5l : 2 ≤ x 5) (h5h : x 5 ≤ 15397 / 6250)
    (hdel : 0 < deltaXY x) :
    0 < restDerivTarget k cfgXll x := by
  have h1_of : ∀ z : Fin 6 → ℝ,
      (6627 / 2500 : ℝ) ≤ z 0 → z 0 ≤ 22627417 / 8000000 → 2 ≤ z 1 → z 1 ≤ 15397 / 6250 →
      2 ≤ z 2 → z 2 ≤ 15397 / 6250 → (6627 / 2500 : ℝ) ≤ z 3 → z 3 ≤ 22627417 / 8000000 →
      2 ≤ z 4 → z 4 ≤ 15397 / 6250 → 2 ≤ z 5 → z 5 ≤ 15397 / 6250 →
      0 < deltaXY z → 0 < restDerivTarget 1 cfgXll z := fun z b0l b0h b1l b1h b2l b2h b3l b3h b4l
        b4h b5l b5h hdz =>
    lt_of_lt_of_le (qpade_pos_6d b0l b0h b1l b1h b2l b2h b3l b3h b4l b4h b5l b5h)
      (qPadeCFTarget_le_restDerivTarget (by linarith) hdz (d5_pos_xll_wkg b0l b1l b1h b2l b2h b3l
        b4l b4h b5l b5h))
  have hlm_p : ∀ p : Fin 6 → Fin 6, (p = cOxIdx1 ∨ p = cOxIdx2 ∨ p = cOxIdx3) →
      ∀ i : Fin 6, cfgXll.lmMask (p i) = cfgXll.lmMask i := fun p hp i => by
    rcases hp with rfl | rfl | rfl <;> fin_cases i <;> rfl
  rcases hk with rfl | rfl | rfl | rfl
  · exact h1_of x h0l h0h h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h hdel
  · have h := h1_of (permAct cOxIdx1 x) h0l h0h h2l h2h h1l h1h h3l h3h h5l h5h h4l h4h
      (by change 0 < yOfX deltaX _ _ _ _ _ _; rw [(v4_perm_invariants cOxIdx1 (Or.inl rfl) x).1];
        exact hdel)
    rwa [restDerivTarget_perm_V4_all 1 cfgXll cOxIdx1 (Or.inl rfl) (hlm_p cOxIdx1 (Or.inl rfl)) x]
      at h
  · have h := h1_of (permAct cOxIdx2 x) h0l h0h h4l h4h h5l h5h h3l h3h h1l h1h h2l h2h
      (by change 0 < yOfX deltaX _ _ _ _ _ _; rw [(v4_perm_invariants cOxIdx2 (Or.inr (Or.inl rfl))
        x).1]; exact hdel)
    rwa [restDerivTarget_perm_V4_all 1 cfgXll cOxIdx2 (Or.inr (Or.inl rfl)) (hlm_p cOxIdx2 (Or.inr
      (Or.inl rfl))) x] at h
  · have h := h1_of (permAct cOxIdx3 x) h0l h0h h5l h5h h4l h4h h3l h3h h2l h2h h1l h1h
      (by change 0 < yOfX deltaX _ _ _ _ _ _; rw [(v4_perm_invariants cOxIdx3 (Or.inr (Or.inr rfl))
        x).1]; exact hdel)
    rwa [restDerivTarget_perm_V4_all 1 cfgXll cOxIdx3 (Or.inr (Or.inr rfl)) (hlm_p cOxIdx3 (Or.inr
      (Or.inr rfl))) x] at h

private theorem restGamma4F_cfgXll_eq (x : Fin 6 → ℝ) :
    restGamma4F cfgXll x = gamma4fgcy (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) lmfun := by
  unfold restGamma4F cfgXll; simp only [Bool.false_eq_true, ↓reduceIte, qrToQ_def]; norm_num

/-! ## 4. Closure of `nliTskXLLIPLS` (143 2D leaves) & `nliTskWKGUESBsym` (208 2D leaves) -/

private theorem pin_4wings_xll_wkg {y1 y2 y3 y4 y5 y6 w1lo wHi : ℝ}
    (h0l : (6627 / 2500 : ℝ) ≤ y1) (h0h : y1 ≤ 22627417 / 8000000)
    (h3l : (6627 / 2500 : ℝ) ≤ y4) (h3h : y4 ≤ 22627417 / 8000000)
    (hw1 : 2 ≤ w1lo) (hwhi : w1lo ≤ wHi) (hwhi_le : wHi ≤ 15397 / 6250)
    (hy2 : w1lo ≤ y2 ∧ y2 ≤ wHi) (hy3 : 2 ≤ y3 ∧ y3 ≤ wHi) (hy5 : 2 ≤ y5 ∧ y5 ≤ wHi) (hy6 : 2 ≤ y6 ∧
      y6 ≤ wHi)
    (hdX : ∀ u : Fin 6 → ℝ, u 0 = y1 → w1lo ≤ u 1 ∧ u 1 ≤ wHi → 2 ≤ u 2 ∧ u 2 ≤ wHi →
      u 3 = y4 → 2 ≤ u 4 ∧ u 4 ≤ wHi → 2 ≤ u 5 ∧ u 5 ≤ wHi → 0 < deltaXY u)
    (hbase : 0 < restGamma4F cfgXll (vec6 y1 w1lo 2 y4 2 2)) :
    0 < gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun := by
  have hh0 := two_h0_rat
  have pin1 : ∀ (k : Fin 6) (_ : k = 1 ∨ k = 2 ∨ k = 4 ∨ k = 5) (a b : Fin 6 → ℝ),
      a 0 = y1 → b 0 = y1 → a 3 = y4 → b 3 = y4 → w1lo ≤ a 1 → b 1 ≤ wHi →
      (∀ i : Fin 6, i = 2 ∨ i = 4 ∨ i = 5 → 2 ≤ a i ∧ b i ≤ wHi) →
      (∀ z : Fin 6 → ℝ, (∀ i, a i ≤ z i ∧ z i ≤ b i) → z k = a k → 0 < restGamma4F cfgXll z) →
      ∀ z : Fin 6 → ℝ, (∀ i, a i ≤ z i ∧ z i ≤ b i) → 0 < restGamma4F cfgXll z := by
    intro k hk a b ha0 hb0 ha3 hb3 ha1 hb1 hwb hface z hz
    have hdel : ∀ u : Fin 6 → ℝ, (∀ i, a i ≤ u i ∧ u i ≤ b i) → 0 < deltaXY u := fun u hu =>
      hdX u (by linarith [(hu 0).1, (hu 0).2]) ⟨by linarith [(hu 1).1], by linarith [(hu 1).2]⟩
        ⟨by linarith [(hu 2).1, (hwb 2 (Or.inl rfl)).1], by linarith [(hu 2).2, (hwb 2 (Or.inl
          rfl)).2]⟩
        (by linarith [(hu 3).1, (hu 3).2])
        ⟨by linarith [(hu 4).1, (hwb 4 (Or.inr (Or.inl rfl))).1], by linarith [(hu 4).2, (hwb 4
          (Or.inr (Or.inl rfl))).2]⟩
        ⟨by linarith [(hu 5).1, (hwb 5 (Or.inr (Or.inr rfl))).1], by linarith [(hu 5).2, (hwb 5
          (Or.inr (Or.inr rfl))).2]⟩
    have hres := pin_axis_down_left k cfgXll (G := fun _ => False) (c_const := 0) (a := a) (b := b)
      (fun u hu i => by
        rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5) with rfl |
          rfl | rfl | rfl | rfl | rfl
        · linarith [(hu 0).1, ha0]
        · linarith [(hu 1).1, ha1]
        · linarith [(hu 2).1, (hwb 2 (Or.inl rfl)).1]
        · linarith [(hu 3).1, ha3]
        · linarith [(hu 4).1, (hwb 4 (Or.inr (Or.inl rfl))).1]
        · linarith [(hu 5).1, (hwb 5 (Or.inr (Or.inr rfl))).1])
      hdel
      (fun u hu i => by
        rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5) with rfl |
          rfl | rfl | rfl | rfl | rfl <;>
          simp only [cfgXll, vec6, Bool.false_eq_true, ↓reduceIte]
        · linarith [(hu 0).1, ha0]
        · linarith [(hu 1).2, hb1]
        · linarith [(hu 2).2, (hwb 2 (Or.inl rfl)).2]
        · linarith [(hu 3).1, ha3]
        · linarith [(hu 4).2, (hwb 4 (Or.inr (Or.inl rfl))).2]
        · linarith [(hu 5).2, (hwb 5 (Or.inr (Or.inr rfl))).2])
      (fun _ _ _ hlm => by rcases hk with rfl|rfl|rfl|rfl <;> simp [cfgXll, vec6] at hlm)
      (fun _ _ _ _ _ h => h) (fun u hu huk => Or.inl (by rw [add_zero]; exact hface u hu huk))
      (fun u hu _ => Or.inr (Or.inr (wing_deriv_pos_6d k hk
        (by linarith [(hu 0).1, ha0]) (by linarith [(hu 0).2, hb0]) (by linarith [(hu 1).1, ha1])
          (by linarith [(hu 1).2, hb1])
        (by linarith [(hu 2).1, (hwb 2 (Or.inl rfl)).1]) (by linarith [(hu 2).2, (hwb 2 (Or.inl
          rfl)).2])
        (by linarith [(hu 3).1, ha3]) (by linarith [(hu 3).2, hb3])
        (by linarith [(hu 4).1, (hwb 4 (Or.inr (Or.inl rfl))).1]) (by linarith [(hu 4).2, (hwb 4
          (Or.inr (Or.inl rfl))).2])
        (by linarith [(hu 5).1, (hwb 5 (Or.inr (Or.inr rfl))).1]) (by linarith [(hu 5).2, (hwb 5
          (Or.inr (Or.inr rfl))).2])
        (hdel u hu)))) z hz
    rcases hres with hpos | hF
    · simpa using hpos
    · exact hF.elim
  have s5 : ∀ z, (∀ i, vec6 y1 w1lo 2 y4 2 2 i ≤ z i ∧ z i ≤ vec6 y1 w1lo 2 y4 2 wHi i) → 0 <
    restGamma4F cfgXll z :=
    pin1 5 (Or.inr (Or.inr (Or.inr rfl))) _ _ rfl rfl rfl rfl le_rfl hwhi
      (fun i hi => by rcases hi with rfl|rfl|rfl <;> simp only [vec6] <;> exact ⟨le_rfl, by
        linarith⟩)
      (fun z hz hz5 => by
        rw [show z = vec6 y1 w1lo 2 y4 2 2 by funext i; have hzi := hz i; fin_cases i <;> first |
          exact hz5 | (simp only [vec6] at hzi ⊢; linarith)]
        exact hbase)
  have s4 : ∀ z, (∀ i, vec6 y1 w1lo 2 y4 2 2 i ≤ z i ∧ z i ≤ vec6 y1 w1lo 2 y4 wHi wHi i) → 0 <
    restGamma4F cfgXll z :=
    pin1 4 (Or.inr (Or.inr (Or.inl rfl))) _ _ rfl rfl rfl rfl le_rfl hwhi
      (fun i hi => by rcases hi with rfl|rfl|rfl <;> simp only [vec6] <;> exact ⟨le_rfl, by
        linarith⟩)
      (fun z hz hz4 => s5 z fun i => by have hzi := hz i; rcases (by fin_cases i <;> simp : i = 0 ∨
        i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5) with rfl | rfl | rfl | rfl | rfl | rfl <;> (simp only
        [vec6] at hz4 hzi ⊢; exact ⟨by linarith, by linarith⟩))
  have s2 : ∀ z, (∀ i, vec6 y1 w1lo 2 y4 2 2 i ≤ z i ∧ z i ≤ vec6 y1 w1lo wHi y4 wHi wHi i) → 0 <
    restGamma4F cfgXll z :=
    pin1 2 (Or.inr (Or.inl rfl)) _ _ rfl rfl rfl rfl le_rfl hwhi
      (fun i hi => by rcases hi with rfl|rfl|rfl <;> simp only [vec6] <;> exact ⟨le_rfl, by
        linarith⟩)
      (fun z hz hz2 => s4 z fun i => by have hzi := hz i; rcases (by fin_cases i <;> simp : i = 0 ∨
        i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5) with rfl | rfl | rfl | rfl | rfl | rfl <;> (simp only
        [vec6] at hz2 hzi ⊢; exact ⟨by linarith, by linarith⟩))
  have s1 : ∀ z, (∀ i, vec6 y1 w1lo 2 y4 2 2 i ≤ z i ∧ z i ≤ vec6 y1 wHi wHi y4 wHi wHi i) → 0 <
    restGamma4F cfgXll z :=
    pin1 1 (Or.inl rfl) _ _ rfl rfl rfl rfl le_rfl le_rfl
      (fun i hi => by rcases hi with rfl|rfl|rfl <;> simp only [vec6] <;> exact ⟨le_rfl, by
        linarith⟩)
      (fun z hz hz1 => s2 z fun i => by have hzi := hz i; rcases (by fin_cases i <;> simp : i = 0 ∨
        i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5) with rfl | rfl | rfl | rfl | rfl | rfl <;> (simp only
        [vec6] at hz1 hzi ⊢; exact ⟨by linarith, by linarith⟩))
  have hfin := s1 (vec6 y1 y2 y3 y4 y5 y6) fun i => by fin_cases i <;> simp only [vec6] <;> exact
    ⟨by linarith, by linarith⟩
  rwa [restGamma4F_cfgXll_eq] at hfin

theorem nliTskXLLIPLS : bank_TSKAJXYXLLIPLS := by
  intro y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h
  have hhp := two_hplus_rat; have hh0 := two_h0_rat; have hs8 := sqrt8_le_rat
  have hz_xll := checkInBox_sound (show checkInBox box_Xll2DAll (vec6 6627 2 2 6627 2 2) (vec6 2500
    1 1 2500 1 1)
    (vec6 22627417 201 201 28 201 201) (vec6 8000000 100 100 10 100 100) = true by decide)
  have hbase : 0 < restGamma4F cfgXll (vec6 y1 2 2 y4 2 2) := by
    have hgoal := restGamma4_tree_sound_analytic cfgXll [] [] .id box_Xll2DAll tree_Xll2DAll
      ok_Xll2DAll
      (fun h => absurd rfl h)
      (tBox_pos_of_ge2 (checkBoxLoGe2_sound (by decide)))
      (fun z hz => by
        have h := hz_xll z hz
        have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3; have h4 := h 4; have h5 := h
          5
        simp only [vec6] at h0 h1 h2 h3 h4 h5; norm_num at h0 h1 h2 h3 h4 h5
        exact dX_pos_xll h0.1 h0.2 h1.1 (by linarith only [h1.2]) h2.1 (by linarith only [h2.2])
          h3.1 (by linarith only [h3.2]) h4.1 (by linarith only [h4.2]) h5.1 (by linarith only
            [h5.2]))
      (checkBoxLm_sound (by decide))
      (by trivial) (vec6 y1 2 2 y4 2 2)
      (mem_box_6 (show checkSubBox box_Xll2DAll (vec6 6627 2 2 6627 2 2) (vec6 2500 1 1 2500 1 1)
        (vec6 22627417 2 2 28 2 2) (vec6 8000000 1 1 10 1 1) = true by decide)
        (by simp only [vec6]; exact ⟨by push_cast; linarith, by push_cast; linarith⟩)
        (by simp only [vec6]; norm_num) (by simp only [vec6]; norm_num)
        (by simp only [vec6]; exact ⟨by push_cast; linarith, by push_cast; linarith⟩)
        (by simp only [vec6]; norm_num) (by simp only [vec6]; norm_num))
      (fun h => absurd rfl h)
    rcases hgoal with ⟨F, hF, hpos⟩ | ⟨_, hcg, _⟩ | ⟨_, hp, _⟩
    · simp only [List.mem_singleton] at hF; exact hF ▸ hpos
    · cases hcg
    · cases hp
  exact pin_4wings_xll_wkg (w1lo := 2) (wHi := 2.01) (by linarith) (by linarith) (by linarith) (by
    linarith)
    le_rfl (by norm_num) (by norm_num) ⟨h2l, h2h⟩ ⟨h3l, h3h⟩ ⟨h5l, h5h⟩ ⟨h6l, h6h⟩
    (fun u hu0 hu1 hu2 hu3 hu4 hu5 => dX_pos_xll (by linarith) (by linarith) hu1.1 hu1.2 hu2.1 hu2.2
      (by linarith) (by linarith) hu4.1 hu4.2 hu5.1 hu5.2) hbase

theorem nliTskWKGUESBsym : bank_TSKAJXYWKGUESBsym := by
  intro y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h
  by_cases h14 : y1 < y4
  · exact Or.inr (Or.inr (Or.inr (Or.inr h14)))
  left; have h41 : y4 ≤ y1 := not_lt.mp h14
  have hhp := two_hplus_rat; have hhm := two_hminus_hi_rat; have hh0 := two_h0_rat; have hs8 :=
    sqrt8_le_rat
  have hz_wkg := checkInBox_sound (show checkInBox box_Wkg2DAll (vec6 6627 201 2 6627 2 2) (vec6
    2500 100 1 2500 1 1)
    (vec6 22627417 15397 15397 22627417 15397 15397) (vec6 8000000 6250 6250 8000000 6250 6250) =
      true by decide)
  have hbase : 0 < restGamma4F cfgXll (vec6 y1 2.01 2 y4 2 2) := by
    have hgoal := restGamma4_tree_sound_analytic cfgXll [] [(⟨0, by decide⟩, ⟨3, by decide⟩)] .id
      box_Wkg2DAll tree_Wkg2DAll ok_Wkg2DAll (fun h => absurd rfl h)
      (tBox_pos_of_ge2 (checkBoxLoGe2_sound (by decide)))
      (fun z hz => by
        have h := hz_wkg z hz
        have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3; have h4 := h 4; have h5 := h
          5
        simp only [vec6] at h0 h1 h2 h3 h4 h5; norm_num at h0 h1 h2 h3 h4 h5
        exact dX_pos_wkg h0.1 h0.2 (by linarith only [h1.1]) h1.2 h2.1 h2.2 h3.1 h3.2 h4.1 h4.2 h5.1
          h5.2)
      (checkBoxLm_sound (by decide))
      (by trivial) (vec6 y1 2.01 2 y4 2 2)
      (mem_box_6 (show checkSubBox box_Wkg2DAll (vec6 6627 201 2 6627 2 2) (vec6 2500 100 1 2500 1
        1)
        (vec6 22627417 201 2 22627417 2 2) (vec6 8000000 100 1 8000000 1 1) = true by decide)
        (by simp only [vec6]; exact ⟨by push_cast; linarith, by push_cast; linarith⟩)
        (by simp only [vec6]; norm_num) (by simp only [vec6]; norm_num)
        (by simp only [vec6]; exact ⟨by push_cast; linarith, by push_cast; linarith⟩)
        (by simp only [vec6]; norm_num) (by simp only [vec6]; norm_num))
      (fun h => absurd rfl h)
    rcases hgoal with ⟨F, hF, hpos⟩ | ⟨_, hcg, _⟩ | ⟨p, hp, hlt⟩
    · simp only [List.mem_singleton] at hF; exact hF ▸ hpos
    · cases hcg
    · simp only [List.mem_singleton] at hp; subst hp; simp only [vec6] at hlt; linarith
  exact pin_4wings_xll_wkg (w1lo := 2.01) (wHi := 15397 / 6250) (by linarith) (by linarith) (by
    linarith) (by linarith)
    (by norm_num) (by norm_num) le_rfl ⟨h2l, by linarith⟩ ⟨h3l, by linarith⟩ ⟨h5l, by linarith⟩
      ⟨h6l, by linarith⟩
    (fun u hu0 hu1 hu2 hu3 hu4 hu5 => dX_pos_wkg (by linarith) (by linarith) hu1.1 hu1.2 hu2.1 hu2.2
      (by linarith) (by linarith) hu4.1 hu4.2 hu5.1 hu5.2) hbase

end Kepler.Nli.TskCell3
