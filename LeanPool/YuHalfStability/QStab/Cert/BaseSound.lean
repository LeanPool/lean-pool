/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Google Research
-/

-- Modified by Lean Pool for its module layout and pinned dependency versions.

module

public import LeanPool.YuHalfStability.QStab.Cert.BaseIv
public import LeanPool.YuHalfStability.QStab.Stage2.Cont.Cert.IvSound
public import LeanPool.YuHalfStability.QStab.Cert.Pair.Generic
public import LeanPool.YuHalfStability.QStab.Stage2.PairReduction

/-!
# C-B3: soundness of the base-gap checker

* `ivOfRat_mem`, `ivArith_rel`: the interval arithmetic `ivArith` (`QStab/Cert/BaseIv.lean`)
encloses the real
  arithmetic `QStab.Sec9.realArith` for the weak membership `Iv.mem` of
  `QStab/Stage2/Cont/Cert/IvSound.lean`
  (relation preserved by every operation, `QStab.Cert.Pair.ArithRel`);
* `baseGap_rel`: relational parametricity of the generic base gap (`QStab/Cert/BaseExpr.lean`), one
lemma per
  generic definition;
* `pieceOK_sound`, `chkPieces_sound`, `chkCell_sound`: an accepted certificate proves that the real
base gap is
  positive on the whole range `[R0/10⁴, R1/10⁴]`;
* `gap_pos_of_split`: gluing two ranges.
-/

@[expose] public section

namespace QStab.Sec9.CB3

open QStab.Sec9 QStab.Cont.Cert QStab.Cert.Pair

/-! ## The interval arithmetic encloses the real one -/

theorem ivOfRat_mem (n : Int) (d : Nat) : (ivOfRat n d).mem ((n : ℝ) / (d : ℝ)) := by
  unfold ivOfRat
  cases hd : Nat.beq d 0
  · have hd0 : d ≠ 0 := by rintro rfl; simp at hd
    have hdpos : 0 < d := Nat.pos_of_ne_zero hd0
    simp only [Bool.cond_false]
    intro _
    have hx : ((Int.mul n (Int.ofNat S) : Int) : ℝ) = (n : ℝ) * (S : ℝ) := by
      rw [show Int.mul n (Int.ofNat S) = n * (S : Int) from rfl]; push_cast; ring
    have h1 := fdN_le_div (Int.mul n (Int.ofNat S)) hdpos
    have h2 := div_le_cdN (Int.mul n (Int.ofNat S)) hdpos
    rw [hx] at h1 h2
    have hS := S_pos
    have hd' : (0 : ℝ) < d := by exact_mod_cast hdpos
    constructor
    · rw [div_le_iff₀ hS]
      calc ((fdN (Int.mul n (Int.ofNat S)) d : Int) : ℝ) ≤ (n : ℝ) * S / d := h1
        _ = (n : ℝ) / d * S := by ring
    · rw [le_div_iff₀ hS]
      calc (n : ℝ) / d * S = (n : ℝ) * S / d := by ring
        _ ≤ _ := h2
  · simp only [Bool.cond_true]
    exact Iv.mem_bad _

/-- `ivArith` encloses `realArith` (weak membership is preserved by every operation). -/
theorem ivArith_rel : ArithRel realArith ivArith (fun x I => I.mem x) where
  ofRat n d := ivOfRat_mem n d
  add ha hb := Iv.mem_add ha hb
  neg ha := Iv.mem_neg ha
  mul ha hb := Iv.mem_mul ha hb
  inv ha := Iv.mem_inv ha
  sqrt ha := Iv.mem_sqrt ha
  sq {a} {_} ha := by
    have h := Iv.mem_sq ha
    rw [pow_two] at h
    exact h

/-! ## Relational parametricity of the generic base gap -/

section Rel

variable {α β : Type} {A : Arith α} {B : Arith β} {R : α → β → Prop}

theorem foldl_rel {γ : Type} {fA : α → γ → α} {fB : β → γ → β}
    (hf : ∀ (a : α) (b : β) (y : γ), R a b → R (fA a y) (fB b y)) :
    ∀ (l : List γ) {a : α} {b : β}, R a b → R (l.foldl fA a) (l.foldl fB b)
  | [], _, _, hab => hab
  | y :: t, _, _, hab => foldl_rel hf t (hf _ _ y hab)

theorem kf_rel (h : ArithRel A B R) {ρ : α} {ρ' : β} (hρ : R ρ ρ') (bx by' : Bool) :
    R (kf A ρ bx by') (kf B ρ' bx by') := by
  unfold kf
  by_cases hb : bx = by'
  · rw [ite_eq_left hb, ite_eq_left hb]
    exact h.mul (h.add (h.ofInt 1) hρ) (h.ofRat 1 2)
  · rw [ite_eq_right hb, ite_eq_right hb]
    exact h.mul (h.sub (h.ofInt 1) hρ) (h.ofRat 1 2)

theorem wt_rel (h : ArithRel A B R) {ρ : α} {ρ' : β} (hρ : R ρ ρ') (x y : Nat) :
    R (wt A ρ x y) (wt B ρ' x y) :=
  h.mul (h.mul (kf_rel h hρ _ _) (kf_rel h hρ _ _)) (kf_rel h hρ _ _)

theorem wsum_rel (h : ArithRel A B R) {ρ : α} {ρ' : β} (hρ : R ρ ρ') (mem : Nat → Bool) (b : Bool)
    (x : Nat) : R (wsum A ρ mem b x) (wsum B ρ' mem b x) := by
  unfold wsum
  refine foldl_rel (fun a a' y hab => ?_) _ (h.ofInt 0)
  by_cases hm : mem y = b
  · rw [ite_eq_left hm, ite_eq_left hm]
    exact h.add hab (wt_rel h hρ x y)
  · rw [ite_eq_right hm, ite_eq_right hm]
    exact hab

theorem G2_rel (h : ArithRel A B R) {p q : α} {p' q' : β} (hp : R p p') (hq : R q q') :
    R (G2 A p q) (G2 B p' q') := by
  have hs : R (A.sqrt (A.mul p q)) (B.sqrt (B.mul p' q')) := h.sqrt (h.mul hp hq)
  have hh : R (A.mul (A.ofInt 2) (A.sqrt (A.mul p q))) (B.mul (B.ofInt 2) (B.sqrt (B.mul p' q'))) :=
    h.mul (h.ofInt 2) hs
  have hlam : R (A.add (A.add A.LG (A.mul A.UG (A.mul (A.ofInt 2) (A.sqrt (A.mul p q)))))
      (A.mul A.VG (A.sq (A.mul (A.ofInt 2) (A.sqrt (A.mul p q))))))
      (B.add (B.add B.LG (B.mul B.UG (B.mul (B.ofInt 2) (B.sqrt (B.mul p' q')))))
      (B.mul B.VG (B.sq (B.mul (B.ofInt 2) (B.sqrt (B.mul p' q')))))) :=
    h.add (h.add h.LG (h.mul h.UG hh)) (h.mul h.VG (h.sq hh))
  exact h.mul (h.sub (h.sqrt (h.add (h.ofInt 1) (h.sqrt (h.mul (h.ofInt 4) (h.mul hp hq)))))
    (h.ofInt 1))
    (h.div (h.add (h.mul (h.ofInt 2) hp) (h.mul hh hlam)) (h.add (h.ofInt 1) (h.mul hh hlam)))

theorem rhoA_rel (h : ArithRel A B R) {r : α} {r' : β} (hr : R r r') : R (rhoA A r) (rhoA B r') :=
  h.sqrt (h.sub (h.ofInt 1) (h.sq (h.sub (h.sq hr) (h.ofInt 1))))

theorem EG_rel (h : ArithRel A B R) {ρ : α} {ρ' : β} (hρ : R ρ ρ') (mem : Nat → Bool) :
    R (EG A ρ mem) (EG B ρ' mem) := by
  unfold EG
  exact h.mul (foldl_rel (fun a a' x hab => h.add hab (G2_rel h (wsum_rel h hρ mem true x)
    (wsum_rel h hρ mem false x))) _ (h.ofInt 0)) (h.ofRat 1 8)

theorem Ef_rel (h : ArithRel A B R) (mem : Nat → Bool) : R (Ef A mem) (Ef B mem) := by
  unfold Ef
  refine h.mul (foldl_rel (fun a a' y hab => ?_) _ (h.ofInt 0)) (h.ofRat 1 8)
  by_cases hm : mem y = true
  · rw [ite_eq_left hm, ite_eq_left hm]
    exact h.add hab (h.ofInt 1)
  · rw [ite_eq_right hm, ite_eq_right hm]
    exact h.add hab (h.ofInt (-1))

theorem powS_rel (h : ArithRel A B R) {m : α} {m' : β} (hm : R m m') :
    ∀ n : Nat, R (powS A m n) (powS B m' n)
  | 0 => hm
  | n + 1 => h.mul (powS_rel h hm n) hm

theorem PhatA_rel (h : ArithRel A B R) (coef : List Int) {m : α} {m' : β} (hm : R m m') :
    R (PhatA A coef m) (PhatA B coef m') := by
  unfold PhatA
  exact foldl_rel (fun a a' j hab => h.add hab (h.mul (h.ofRat (coef.getD j 0) 1000000000)
    (powS_rel h hm j)))
    _ (h.ofInt 1)

theorem BhatA_rel (h : ArithRel A B R) (coef : List Int) {m : α} {m' : β} (hm : R m m') :
    R (BhatA A coef m) (BhatA B coef m') :=
  h.mul (h.sub (h.ofInt 1) (h.sq hm)) (PhatA_rel h coef hm)

theorem baseGap_rel (h : ArithRel A B R) (coef : List Int) (mem : Nat → Bool) {r : α} {r' : β}
    (hr : R r r') : R (baseGap A coef mem r) (baseGap B coef mem r') :=
  h.sub (EG_rel h (rhoA_rel h hr) mem) (h.mul (h.sub hr (h.ofInt 1)) (BhatA_rel h coef (Ef_rel h
    mem)))

end Rel

/-! ## Soundness of the checker -/

theorem pieceOK_sound {coef : List Int} {mem : Nat → Bool} {a b : Nat} (hp : pieceOK coef mem a b =
  true)
    {r : ℝ} (hr0 : (a : ℝ) / (S : ℝ) ≤ r) (hr1 : r ≤ (b : ℝ) / (S : ℝ)) :
    0 < baseGap realArith coef mem r := by
  have hmem : (Iv.cst (Int.ofNat a) (Int.ofNat b)).mem r :=
    Iv.mem_cst (by simpa using hr0) (by simpa using hr1)
  exact Iv.pos_of_posB hp (baseGap_rel ivArith_rel coef mem hmem)

theorem chkPieces_sound {coef : List Int} {mem : Nat → Bool} {R1 : Nat} :
    ∀ (a : Nat) (bs : List Nat), chkPieces coef mem R1 a bs = true →
      ∀ r : ℝ, (a : ℝ) / (S : ℝ) ≤ r → r ≤ (R1 : ℝ) / 10000 → 0 < baseGap realArith coef mem r
  | _, [], h => by simp [chkPieces] at h
  | a, [b], h => by
    simp only [chkPieces, Bool.and_eq_true] at h
    intro r hr0 hr1
    refine pieceOK_sound h.1 hr0 (hr1.trans ?_)
    have hle : R1 * S ≤ b * 10000 := Nat.le_of_ble_eq_true h.2
    have hle' : (R1 : ℝ) * (S : ℝ) ≤ (b : ℝ) * 10000 := by exact_mod_cast hle
    rw [div_le_div_iff₀ (by norm_num) S_pos]
    linarith
  | a, b :: c :: rest, h => by
    simp only [chkPieces, Bool.and_eq_true] at h
    intro r hr0 hr1
    by_cases hrb : r ≤ (b : ℝ) / (S : ℝ)
    · exact pieceOK_sound h.1 hr0 hrb
    · exact chkPieces_sound b (c :: rest) h.2 r (le_of_lt (not_le.mp hrb)) hr1

/-- An accepted certificate for `(coef, idx)` on `[R0/10⁴, R1/10⁴]` proves the real base gap
positive there. -/
theorem chkCell_sound {coef : List Int} {idx R0 R1 : Nat} {bs : List Nat}
    (h : chkCell coef idx R0 R1 bs = true) :
    ∀ r : ℝ, (R0 : ℝ) / 10000 ≤ r → r ≤ (R1 : ℝ) / 10000 → 0 < baseGap realArith coef (memOf idx) r
      := by
  cases bs with
  | nil => simp [chkCell] at h
  | cons b0 rest =>
    simp only [chkCell, Bool.and_eq_true] at h
    intro r hr0 hr1
    refine chkPieces_sound b0 rest h.2 r (le_trans ?_ hr0) hr1
    have hle : b0 * 10000 ≤ R0 * S := Nat.le_of_ble_eq_true h.1
    have hle' : (b0 : ℝ) * 10000 ≤ (R0 : ℝ) * (S : ℝ) := by exact_mod_cast hle
    rw [div_le_div_iff₀ S_pos (by norm_num)]
    linarith

/-- Gluing two ranges `[a, m]` and `[m, b]`. -/
theorem gap_pos_of_split {P : ℝ → Prop} {a m b : ℝ} (h1 : ∀ r, a ≤ r → r ≤ m → P r)
    (h2 : ∀ r, m ≤ r → r ≤ b → P r) : ∀ r, a ≤ r → r ≤ b → P r := by
  intro r ha hb
  rcases le_total r m with hm | hm
  · exact h1 r ha hm
  · exact h2 r hm hb

end QStab.Sec9.CB3
