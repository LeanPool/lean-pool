/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Scalar.RowCheck

/-! # Subdivision of the two row domains -/

public section
namespace Lieb.Scalar.Data
open Lieb.Frame

/-- The common denominator for the adaptive scalar subdivision coordinates. -/
@[expose] def K : ℕ := 100 * 2^24
/-- Decodes a scalar subdivision coordinate as a fraction. -/
@[expose] def coord (a : ℕ) : Frac := ⟨a,K,by decide⟩
/-- The affine relation linking the normalized parameters in the nonflat domain. -/
@[expose] def w (c : Data) (q : Frac) := c.s - (c.s-c.r)*q

/-- The rational box test at a subdivision node of the scalar comparison. -/
@[expose] def box (c : Data) (flat : Bool) (l h a v : ℕ) :=
  let A := 1 + c.t * coord a
  if flat then
    c.test 1 1 (coord v) (coord h) (A + 4*coord l)
  else
    let lo := coord l
    let hi := coord h
    c.test lo hi (coord v) (c.w lo)
      ((lo*A + 4*c.w lo).min (hi*A + 4*c.w hi))

/-- Recursively covers the scalar domain with boxes accepted by the checker. -/
@[expose] def cover (c : Data) (flat : Bool) : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _ => false
  | k+1, l, h, b, v =>
    let a := max b (if flat then K else l)
    if v < a then true
    else if c.box flat l h a v then true
    else if 4*(h-l) ≥ v-a then
      let i := (l+h)/2
      c.cover flat k l i a v && c.cover flat k i h a v
    else
      let i := (a+v)/2
      c.cover flat k l h a i && c.cover flat k l h i v


variable {c : Data} {x q m : ℝ} {l h a v : ℕ}

@[simp] theorem at_one : (coord K).val = 1 := by
  unfold coord
  rw [Frac.val_mk, div_self (by exact_mod_cast (show K ≠ 0 by decide))]

@[simp] theorem at_zero : (coord 0).val = 0 := by simp [coord, Frac.val_mk]

theorem coord_mono {i j : ℕ} (h : i ≤ j) : (coord i).val ≤ (coord j).val := by
  simp only [coord, Frac.val_mk]
  gcongr

theorem w_val (hc : c.Valid) {z : Frac} (hz : z.val ≤ 1) :
    (c.w z).val = c.s.val - (c.s.val - c.r.val)*z.val := by
  have hs : ((c.s-c.r)*z).val ≤ c.s.val := by
    rw [Frac.val_mul, Frac.val_sub hc.2.2]
    exact (mul_le_of_le_one_right (sub_nonneg.mpr hc.2.2) hz).trans (sub_le_self _ c.r.nonneg)
  rw [w, Frac.val_sub hs, Frac.val_mul, Frac.val_sub hc.2.2]

/-- The parameter relation selecting either the flat or the affine comparison. -/
@[expose] def InDomain (c : Data) (flat : Bool) (x q : ℝ) : Prop :=
  if flat then q = 1 else x*q = c.s.val - (c.s.val-c.r.val)*q

theorem box_sound (hc : c.Valid) {flat : Bool} (hx : 0 ≤ x) (hq : 0 < q) (hm : q ≤ m)
    (hd : c.InDomain flat x q) (hl : (coord l).val ≤ if flat then x else q)
    (hh : (if flat then x else q) ≤ (coord h).val) (hu : h ≤ K)
    (ha : (coord a).val ≤ m) (hv : m ≤ (coord v).val)
    (ht : c.box flat l h a v = true) : c.Pass x q m := by
  have hm' := mul_le_mul_of_nonneg_left ha hc.2.1.le
  cases flat <;> simp only [InDomain, box, Bool.false_eq_true, ite_false, ite_true] at hd hl hh ht
  · have hb := (coord_mono hu).trans_eq at_one
    have hb' := hl.trans (hh.trans hb)
    refine test_sound hc _ _ _ _ _ hx hq hl hh hm hv ?_ ?_ ht
    · rw [w_val hc hb', hd]
      gcongr
      exact sub_nonneg.mpr hc.2.2
    · simp only [Frac.val_min, Frac.val_add, Frac.one, Frac.val_mul, Frac.four,
        w_val hc hb, w_val hc hb']
      exact lower_D _ _ hl hh hd hc.2.1.le ha (min_le_left _ _) (min_le_right _ _) hq.le
  · subst q
    refine test_sound hc _ _ _ _ _ hx hq Frac.one.le Frac.one.ge hm hv (by simpa) ?_ ht
    simp only [Frac.val_add, Frac.val_mul, Frac.one, Frac.four]
    linarith


theorem cover_sound (hc : c.Valid) {flat : Bool} (hx : 0 ≤ x) (hq : 0 < q) (hm : q ≤ m)
    (hd : c.InDomain flat x q) (k : ℕ)
    (hl : (coord l).val ≤ if flat then x else q)
    (hh : (if flat then x else q) ≤ (coord h).val) (hu : h ≤ K) (hlh : l ≤ h)
    (ha : (coord a).val ≤ m) (hv : m ≤ (coord v).val)
    (ht : c.cover flat k l h a v = true) : c.Pass x q m := by
  induction k generalizing l h a v with
  | zero => simp [cover] at ht
  | succ k ih =>
    let b := max a (if flat then K else l)
    have hb : (coord b).val ≤ m := by
      unfold b
      rcases max_choice a (if flat then K else l) with he | he
      · rw [he]; exact ha
      · rw [he]
        cases flat <;> simp only [InDomain, Bool.false_eq_true, ite_false, ite_true, at_one] at *
        · exact hl.trans hm
        · exact hd ▸ hm
    rw [cover] at ht
    dsimp only at ht
    rw [show max a (if flat then K else l) = b from rfl] at ht
    split at ht
    · rename_i hlt
      have ht' : (coord v).val < (coord b).val := by
        simp only [coord, Frac.val_mk]
        exact div_lt_div_of_pos_right (Nat.cast_lt.mpr hlt) (by unfold K; positivity)
      exact absurd (hb.trans hv) ht'.not_ge
    split at ht
    · rename_i ht'
      exact box_sound hc hx hq hm hd hl hh hu hb hv ht'
    split at ht <;> rw [Bool.and_eq_true] at ht
    · rcases le_total (if flat then x else q) (coord ((l+h)/2)).val with hh' | hl'
      · exact ih hl hh' (by omega) (by omega) hb hv ht.1
      · exact ih hl' hh hu (by omega) hb hv ht.2
    · rcases le_total m (coord ((b+v)/2)).val with hv' | ha'
      · exact ih hl hh hu hlh hb hv' ht.1
      · exact ih hl hh hu hlh ha' hv ht.2

theorem row_test (hc : c.Valid) {R M k : ℕ} (hr : c.r.val ≤ (coord R).val)
    (hu : R ≤ K) (hM : c.M.val ≤ (coord M).val)
    (hf : c.cover true k 0 R K M = true) (hg : c.cover false k 0 K 0 M = true) :
    RowTest c.M.val c.r.val c.s.val c.t.val c.β.val c.δ.val := by
  intro x q m hx hq hqu hm hv hd
  rcases hd with ⟨rfl,hr'⟩ | hd
  · exact cover_sound hc hx hq hm (flat := true) rfl k (at_zero.le.trans hx) (hr'.trans hr)
      hu (Nat.zero_le _) (at_one.le.trans hm) (hv.trans hM) hf
  · exact cover_sound hc hx hq hm (flat := false) hd k (at_zero.le.trans hq.le)
      (hqu.trans_eq at_one.symm) le_rfl (Nat.zero_le _) (at_zero.le.trans (hq.le.trans hm))
      (hv.trans hM) hg

end Lieb.Scalar.Data
