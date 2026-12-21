/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
module

public import LeanPool.Kepler.Nli.Engines.FermatPoly.SoundPoly
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-!
# Sound Bound

Kepler.Nli.Engines.FermatPoly.SoundBound — Soundness of On-the-Fly `w`-Scaled
`sumW6`, `checkBound0S6`, and `checkQuadS6` (Gershgorin Order-2 Quadratic Certifier).

Trust: True Standard Three `[propext, Classical.choice, Quot.sound]`,
zero `sorry` / `admit` / `axiom` / `native_decide`.
-/

@[expose] public section

namespace Kepler.Nli.Engines.FermatPoly


/-! ## 1. Floor / Ceil Integer Division Helpers -/

theorem iFlDiv_le (a b : Int) (hb : (0 : Int) < b) :
    (iFlDiv a b : ℝ) ≤ (a : ℝ) / (b : ℝ) := by
  have hbr : (0 : ℝ) < (b : ℝ) := Int.cast_pos.mpr hb
  rw [le_div_iff₀ hbr]
  have h : iFlDiv a b * b ≤ a := by
    change a / b * b ≤ a
    have h1 := Int.mul_ediv_add_emod a b
    have h2 : 0 ≤ a % b := Int.emod_nonneg a (ne_of_gt hb)
    linarith [mul_comm b (a / b)]
  exact_mod_cast h

theorem le_iClDiv (a b : Int) (hb : (0 : Int) < b) :
    (a : ℝ) / (b : ℝ) ≤ (iClDiv a b : ℝ) := by
  have hbr : (0 : ℝ) < (b : ℝ) := Int.cast_pos.mpr hb
  rw [div_le_iff₀ hbr]
  have h : a ≤ iClDiv a b * b := by
    change a ≤ -((-a) / b) * b
    have h1 := Int.mul_ediv_add_emod (-a) b
    have h2 : 0 ≤ (-a) % b := Int.emod_nonneg (-a) (ne_of_gt hb)
    linarith [mul_comm b ((-a) / b)]
  exact_mod_cast h

/-! ## 2. Total-Degree Partition (`evalLtS6 + evalMDS6 = evalS6`) -/

private noncomputable def evalLMD {α} (ev : Nat → α → ℝ) (d : Nat) (z : ℝ) : Nat → List α → ℝ
  | _, [] => 0
  | k, a :: xs => ev (d + k) a * z ^ k + evalLMD ev d z (k + 1) xs

private theorem evalLMD_add {α} (ev1 ev2 : Nat → α → ℝ) (d : Nat) (z : ℝ) :
    ∀ (xs : List α) (k : Nat), evalLMD ev1 d z k xs + evalLMD ev2 d z k xs = evalLMD (fun n a => ev1
      n a + ev2 n a) d z k xs
  | [], _ => by simp [evalLMD]
  | _ :: xs, k => by simp only [evalLMD]; rw [← evalLMD_add ev1 ev2 d z xs (k + 1)]; ring

private theorem evalLMD_congr_ev {α} {ev1 ev2 : Nat → α → ℝ} (h : ∀ n a, ev1 n a = ev2 n a) (d :
  Nat) (z : ℝ) :
    ∀ (xs : List α) (k : Nat), evalLMD ev1 d z k xs = evalLMD ev2 d z k xs
  | [], _ => rfl
  | _ :: xs, k => by simp only [evalLMD, h, evalLMD_congr_ev h d z xs (k + 1)]

private theorem evalLMD_const_ev {α} (ev : α → ℝ) (d : Nat) (z : ℝ) :
    ∀ (xs : List α) (k : Nat), evalLMD (fun _ a => ev a) d z k xs = z ^ k * evalL ev z xs
  | [], _ => by simp [evalLMD, evalL]
  | _ :: xs, k => by simp only [evalLMD, evalL, evalLMD_const_ev ev d z xs (k + 1), pow_succ]; ring

private theorem evalLMD_of_zero {α} (ev : Nat → α → ℝ) (d : Nat) (z : ℝ) :
    ∀ (xs : List α) (k : Nat), (∀ n a, d + k ≤ n → ev n a = 0) → evalLMD ev d z k xs = 0
  | [], _, _ => rfl
  | a :: xs, k, h0 => by
      simp only [evalLMD, h0 (d + k) a (le_refl _), zero_mul, zero_add]
      exact evalLMD_of_zero ev d z xs (k + 1) (fun n b hn => h0 n b (by omega))

private noncomputable def evalMDS0 (minDeg d : Nat) (v : SN) : ℝ := if d < minDeg then 0 else snVal
  v
private noncomputable def evalMDS1 (minDeg : Nat) (u5 : ℝ) (d : Nat) : S1 → ℝ := evalLMD (evalMDS0
  minDeg) d u5 0
private noncomputable def evalMDS2 (minDeg : Nat) (u4 u5 : ℝ) (d : Nat) : S2 → ℝ := evalLMD
  (evalMDS1 minDeg u5) d u4 0
private noncomputable def evalMDS3 (minDeg : Nat) (u3 u4 u5 : ℝ) (d : Nat) : S3 → ℝ := evalLMD
  (evalMDS2 minDeg u4 u5) d u3 0
private noncomputable def evalMDS4 (minDeg : Nat) (u2 u3 u4 u5 : ℝ) (d : Nat) : S4 → ℝ := evalLMD
  (evalMDS3 minDeg u3 u4 u5) d u2 0
private noncomputable def evalMDS5 (minDeg : Nat) (u1 u2 u3 u4 u5 : ℝ) (d : Nat) : S5 → ℝ := evalLMD
  (evalMDS4 minDeg u2 u3 u4 u5) d u1 0
private noncomputable def evalMDS6 (minDeg : Nat) (u0 u1 u2 u3 u4 u5 : ℝ) : S6 → ℝ := evalLMD
  (evalMDS5 minDeg u1 u2 u3 u4 u5) 0 u0 0

private noncomputable def evalLtS0 (minDeg d : Nat) (v : SN) : ℝ := if d < minDeg then snVal v else
  0
private noncomputable def evalLtS1 (minDeg : Nat) (u5 : ℝ) (d : Nat) : S1 → ℝ := evalLMD (evalLtS0
  minDeg) d u5 0
private noncomputable def evalLtS2 (minDeg : Nat) (u4 u5 : ℝ) (d : Nat) : S2 → ℝ := evalLMD
  (evalLtS1 minDeg u5) d u4 0
private noncomputable def evalLtS3 (minDeg : Nat) (u3 u4 u5 : ℝ) (d : Nat) : S3 → ℝ := evalLMD
  (evalLtS2 minDeg u4 u5) d u3 0
private noncomputable def evalLtS4 (minDeg : Nat) (u2 u3 u4 u5 : ℝ) (d : Nat) : S4 → ℝ := evalLMD
  (evalLtS3 minDeg u3 u4 u5) d u2 0
private noncomputable def evalLtS5 (minDeg : Nat) (u1 u2 u3 u4 u5 : ℝ) (d : Nat) : S5 → ℝ := evalLMD
  (evalLtS4 minDeg u2 u3 u4 u5) d u1 0
private noncomputable def evalLtS6 (minDeg : Nat) (u0 u1 u2 u3 u4 u5 : ℝ) : S6 → ℝ := evalLMD
  (evalLtS5 minDeg u1 u2 u3 u4 u5) 0 u0 0

private theorem evalLt_add_MDS6 (minDeg : Nat) (u0 u1 u2 u3 u4 u5 : ℝ) (p : S6) :
    evalLtS6 minDeg u0 u1 u2 u3 u4 u5 p + evalMDS6 minDeg u0 u1 u2 u3 u4 u5 p = evalS6 u0 u1 u2 u3
      u4 u5 p := by
  have h0 : ∀ n a, evalLtS0 minDeg n a + evalMDS0 minDeg n a = snVal a := fun n a => by
    unfold evalLtS0 evalMDS0; split_ifs <;> ring
  have h1 : ∀ d (q : S1), evalLtS1 minDeg u5 d q + evalMDS1 minDeg u5 d q = evalS1 u5 q := fun d q
    => by
    unfold evalLtS1 evalMDS1; rw [evalLMD_add, evalLMD_congr_ev h0, evalLMD_const_ev, pow_zero,
      one_mul]; rfl
  have h2 : ∀ d (q : S2), evalLtS2 minDeg u4 u5 d q + evalMDS2 minDeg u4 u5 d q = evalS2 u4 u5 q :=
    fun d q => by
    unfold evalLtS2 evalMDS2; rw [evalLMD_add, evalLMD_congr_ev h1, evalLMD_const_ev, pow_zero,
      one_mul]; rfl
  have h3 : ∀ d (q : S3), evalLtS3 minDeg u3 u4 u5 d q + evalMDS3 minDeg u3 u4 u5 d q = evalS3 u3 u4
    u5 q := fun d q => by
    unfold evalLtS3 evalMDS3; rw [evalLMD_add, evalLMD_congr_ev h2, evalLMD_const_ev, pow_zero,
      one_mul]; rfl
  have h4 : ∀ d (q : S4), evalLtS4 minDeg u2 u3 u4 u5 d q + evalMDS4 minDeg u2 u3 u4 u5 d q = evalS4
    u2 u3 u4 u5 q := fun d q => by
    unfold evalLtS4 evalMDS4; rw [evalLMD_add, evalLMD_congr_ev h3, evalLMD_const_ev, pow_zero,
      one_mul]; rfl
  have h5 : ∀ d (q : S5), evalLtS5 minDeg u1 u2 u3 u4 u5 d q + evalMDS5 minDeg u1 u2 u3 u4 u5 d q =
    evalS5 u1 u2 u3 u4 u5 q := fun d q => by
    unfold evalLtS5 evalMDS5; rw [evalLMD_add, evalLMD_congr_ev h4, evalLMD_const_ev, pow_zero,
      one_mul]; rfl
  unfold evalLtS6 evalMDS6; rw [evalLMD_add, evalLMD_congr_ev h5, evalLMD_const_ev, pow_zero,
    one_mul]; rfl

/-! ## 3. On-the-Fly `w`-Scaled `sumW6` Lower Bound -/

private theorem sumW1_acc (minDeg w5 : Nat) (xs : S1) : ∀ (deg : Nat) (ev curEv : Bool) (wp acc :
  Nat),
    sumW1 minDeg w5 xs deg ev curEv wp acc = acc + sumW1 minDeg w5 xs deg ev curEv wp 0 := by
  induction xs with
  | nil => intro _ _ _ _ acc; simp [sumW1]
  | cons v vs ih =>
      intro deg ev curEv wp acc
      cases vs with
      | nil =>
        simp only [sumW1, nat_add_eq]
        split_ifs <;> try omega
        cases v <;> (dsimp only; omega)
      | cons w bs =>
        change sumW1 minDeg w5 (w :: bs) (Nat.add deg 1) ev (!curEv) (mulCeil48 wp w5)
            (if Nat.blt deg minDeg then acc else if ev && curEv then match v with | .pos _ => acc |
              .neg m => Nat.add acc (mulCeil48 m wp) else Nat.add acc (mulCeil48 (snAbs v) wp)) =
          acc + sumW1 minDeg w5 (w :: bs) (Nat.add deg 1) ev (!curEv) (mulCeil48 wp w5)
            (if Nat.blt deg minDeg then 0 else if ev && curEv then match v with | .pos _ => 0 | .neg
              m => Nat.add 0 (mulCeil48 m wp) else Nat.add 0 (mulCeil48 (snAbs v) wp))
        rw [ih, ih (Nat.add deg 1) ev (!curEv) (mulCeil48 wp w5) (if Nat.blt deg minDeg then 0 else
          _)]
        simp only [nat_add_eq]
        split_ifs <;> try omega
        cases v <;> (dsimp only; omega)

private theorem sumW_lift_acc {α} {sub : α → Nat → Bool → Bool → Nat → Nat → Nat} (w : Nat)
    (hsub : ∀ a deg ev curEv wp acc, sub a deg ev curEv wp acc = acc + sub a deg ev curEv wp 0)
    (sw : List α → Nat → Bool → Bool → Nat → Nat → Nat)
    (hnil : ∀ deg ev curEv wp acc, sw [] deg ev curEv wp acc = acc)
    (hone : ∀ a deg ev curEv wp acc, sw [a] deg ev curEv wp acc = sub a deg (ev && curEv) true wp
      acc)
    (hcons : ∀ a b ps deg ev curEv wp acc, sw (a :: b :: ps) deg ev curEv wp acc =
      sw (b :: ps) (Nat.add deg 1) ev (!curEv) (mulCeil48 wp w) (sub a deg (ev && curEv) true wp
        acc))
    (xs : List α) :
    ∀ (deg : Nat) (ev curEv : Bool) (wp acc : Nat),
      sw xs deg ev curEv wp acc = acc + sw xs deg ev curEv wp 0 := by
  induction xs with
  | nil => intro deg ev curEv wp acc; rw [hnil, hnil]; omega
  | cons a ps ih =>
      intro deg ev curEv wp acc
      cases ps with
      | nil => rw [hone, hone, hsub]
      | cons b qs =>
        rw [hcons, hcons, ih, ih (Nat.add deg 1) ev (!curEv) (mulCeil48 wp w) (sub a deg (ev &&
          curEv) true wp 0), hsub]; omega

private theorem pow_nonneg_of_even_bool (u : ℝ) : ∀ k : Nat, (k % 2 == 0) = true → 0 ≤ u ^ k := by
  intro k hk
  have h0 : k % 2 = 0 := beq_iff_eq.mp hk
  have h2 : k = 2 * (k / 2) := by omega
  rw [h2, pow_mul]; exact pow_nonneg (sq_nonneg u) _

private theorem even_bool_succ (k : Nat) : (!(k % 2 == 0)) = ((k + 1) % 2 == 0) := by
  rcases Nat.mod_two_eq_zero_or_one k with h | h
  · have h1 : (k + 1) % 2 = 1 := by omega
    simp [h, h1]
  · have h1 : (k + 1) % 2 = 0 := by omega
    simp [h, h1]

private theorem sumW1_single_bound (minDeg w5 : Nat) {u5 : ℝ} (v : SN) (d k : Nat) (ev : Bool) (wp :
  Nat) (m : ℝ)
    (hmw : |m * u5 ^ k| ≤ (wp : ℝ) / (pS48N : ℝ)) (hme : ev = true → 0 ≤ m) :
    -((sumW1 minDeg w5 [v] (d + k) ev (k % 2 == 0) wp 0 : Nat) : ℝ) / (pS48N : ℝ) ≤ evalMDS0 minDeg
      (d + k) v * u5 ^ k * m := by
  simp only [sumW1, nat_add_eq]
  have hrew : evalMDS0 minDeg (d + k) v * u5 ^ k * m = evalMDS0 minDeg (d + k) v * (m * u5 ^ k) :=
    by ring
  rw [hrew]; unfold evalMDS0
  by_cases hlt : d + k < minDeg
  · have hblt : Nat.blt (d + k) minDeg = true := Nat.blt_eq.mpr hlt
    simp [hlt, hblt]
  · have hblt : Nat.blt (d + k) minDeg = false := by
      cases hb : Nat.blt (d + k) minDeg with
      | false => rfl | true => exact absurd (Nat.blt_eq.mp hb) hlt
    simp only [hlt, hblt, ↓reduceIte, Bool.false_eq_true]
    by_cases hev : (ev && (k % 2 == 0)) = true
    · simp only [hev, ↓reduceIte]
      simp only [Bool.and_eq_true] at hev
      have hm_nn : 0 ≤ m * u5 ^ k := mul_nonneg (hme hev.1) (pow_nonneg_of_even_bool u5 k hev.2)
      cases v with
      | pos n =>
          simp only [Nat.cast_zero, neg_zero, zero_div, snVal]
          exact mul_nonneg (div_nonneg (Nat.cast_nonneg n) (le_of_lt pS48_pos)) hm_nn
      | neg n =>
          simp only [Nat.zero_add, snVal]
          have hle : m * u5 ^ k ≤ (wp : ℝ) / (pS48N : ℝ) := (abs_le.mp hmw).2
          have h1 : (n : ℝ) / (pS48N : ℝ) * (m * u5 ^ k) ≤ (mulCeil48 n wp : ℝ) / (pS48N : ℝ) :=
            le_trans (mul_le_mul_of_nonneg_left hle (div_nonneg (Nat.cast_nonneg n) (le_of_lt
              pS48_pos))) (le_mulCeil48 n wp)
          have hneg : -(n : ℝ) / (pS48N : ℝ) * (m * u5 ^ k) = -((n : ℝ) / (pS48N : ℝ) * (m * u5 ^
            k)) := by ring
          rw [neg_div]; linarith
    · simp only [hev, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
      have h1 : |snVal v * (m * u5 ^ k)| ≤ (mulCeil48 (snAbs v) wp : ℝ) / (pS48N : ℝ) := by
        rw [abs_mul, snVal_abs]
        exact le_trans (mul_le_mul_of_nonneg_left hmw (div_nonneg (Nat.cast_nonneg _) (le_of_lt
          pS48_pos))) (le_mulCeil48 (snAbs v) wp)
      rw [neg_div]; linarith [(abs_le.mp h1).1]

private theorem sumW1_bound (minDeg w5 : Nat) {u5 : ℝ} (hu5 : |u5| ≤ (w5 : ℝ) / (pS48N : ℝ)) (xs :
  S1) :
    ∀ (d k : Nat) (ev : Bool) (wp : Nat) (m : ℝ),
      |m * u5 ^ k| ≤ (wp : ℝ) / (pS48N : ℝ) →
      (ev = true → 0 ≤ m) →
      -((sumW1 minDeg w5 xs (d + k) ev (k % 2 == 0) wp 0 : Nat) : ℝ) / (pS48N : ℝ) ≤ evalLMD
        (evalMDS0 minDeg) d u5 k xs * m := by
  induction xs with
  | nil => intro _ _ _ _ _ _ _; simp [sumW1, evalLMD]
  | cons v vs ih =>
      intro d k ev wp m hmw hme
      cases vs with
      | nil =>
        simp only [evalLMD, add_zero]
        exact sumW1_single_bound minDeg w5 v d k ev wp m hmw hme
      | cons w bs =>
        have hhead := sumW1_single_bound minDeg w5 v d k ev wp m hmw hme
        have hmw' : |m * u5 ^ (k + 1)| ≤ (mulCeil48 wp w5 : ℝ) / (pS48N : ℝ) := by
          rw [pow_succ, ← mul_assoc, abs_mul]
          exact le_trans (mul_le_mul hmw hu5 (abs_nonneg _) (div_nonneg (Nat.cast_nonneg _)
            (le_of_lt pS48_pos))) (le_mulCeil48 wp w5)
        have htail := ih d (k + 1) ev (mulCeil48 wp w5) m hmw' hme
        have hstep_sum : sumW1 minDeg w5 (v :: w :: bs) (d + k) ev (k % 2 == 0) wp 0 =
            sumW1 minDeg w5 [v] (d + k) ev (k % 2 == 0) wp 0 +
            sumW1 minDeg w5 (w :: bs) (d + (k + 1)) ev ((k + 1) % 2 == 0) (mulCeil48 wp w5) 0 := by
          change sumW1 minDeg w5 (w :: bs) (Nat.add (d + k) 1) ev (!(k % 2 == 0)) (mulCeil48 wp w5)
              (sumW1 minDeg w5 [v] (d + k) ev (k % 2 == 0) wp 0) = _
          rw [sumW1_acc minDeg w5 (w :: bs), nat_add_eq, even_bool_succ k, show d + k + 1 = d + (k +
            1) by omega]
        have hstep_ev : evalLMD (evalMDS0 minDeg) d u5 k (v :: w :: bs) * m =
            evalMDS0 minDeg (d + k) v * u5 ^ k * m + evalLMD (evalMDS0 minDeg) d u5 (k + 1) (w ::
              bs) * m := by
          change (evalMDS0 minDeg (d + k) v * u5 ^ k + evalLMD (evalMDS0 minDeg) d u5 (k + 1) (w ::
            bs)) * m = _
          ring
        rw [hstep_sum, hstep_ev]; push_cast; rw [neg_add, add_div]; linarith

private theorem sumW_lift_bound {α} {goR : Nat → α → ℝ} {sub : α → Nat → Bool → Bool → Nat → Nat →
  Nat}
    (w : Nat) {u : ℝ} (hu : |u| ≤ (w : ℝ) / (pS48N : ℝ))
    (hsub_acc : ∀ a deg ev curEv wp acc, sub a deg ev curEv wp acc = acc + sub a deg ev curEv wp 0)
    (hsub_bnd : ∀ (a : α) (d : Nat) (ev : Bool) (wp : Nat) (m : ℝ),
      |m| ≤ (wp : ℝ) / (pS48N : ℝ) → (ev = true → 0 ≤ m) →
      -((sub a d ev true wp 0 : Nat) : ℝ) / (pS48N : ℝ) ≤ goR d a * m)
    (sw : List α → Nat → Bool → Bool → Nat → Nat → Nat)
    (hnil : ∀ deg ev curEv wp acc, sw [] deg ev curEv wp acc = acc)
    (hone : ∀ a deg ev curEv wp acc, sw [a] deg ev curEv wp acc = sub a deg (ev && curEv) true wp
      acc)
    (hcons : ∀ a b ps deg ev curEv wp acc, sw (a :: b :: ps) deg ev curEv wp acc =
      sw (b :: ps) (Nat.add deg 1) ev (!curEv) (mulCeil48 wp w) (sub a deg (ev && curEv) true wp
        acc))
    (xs : List α) :
    ∀ (d k : Nat) (ev : Bool) (wp : Nat) (m : ℝ),
      |m * u ^ k| ≤ (wp : ℝ) / (pS48N : ℝ) → (ev = true → 0 ≤ m) →
      -((sw xs (d + k) ev (k % 2 == 0) wp 0 : Nat) : ℝ) / (pS48N : ℝ) ≤ evalLMD goR d u k xs * m :=
        by
  induction xs with
  | nil => intro _ _ _ _ _ _ _; rw [hnil]; simp [evalLMD]
  | cons a ps ih =>
      intro d k ev wp m hmw hme
      cases ps with
      | nil =>
        rw [hone]; simp only [evalLMD, add_zero]
        have hrew : goR (d + k) a * u ^ k * m = goR (d + k) a * (m * u ^ k) := by ring
        rw [hrew]
        refine hsub_bnd a (d + k) (ev && (k % 2 == 0)) wp (m * u ^ k) hmw (fun h => ?_)
        simp only [Bool.and_eq_true] at h
        exact mul_nonneg (hme h.1) (pow_nonneg_of_even_bool u k h.2)
      | cons b qs =>
        have hhead : -((sub a (d + k) (ev && (k % 2 == 0)) true wp 0 : Nat) : ℝ) / (pS48N : ℝ) ≤ goR
          (d + k) a * u ^ k * m := by
          have hrew : goR (d + k) a * u ^ k * m = goR (d + k) a * (m * u ^ k) := by ring
          rw [hrew]
          refine hsub_bnd a (d + k) (ev && (k % 2 == 0)) wp (m * u ^ k) hmw (fun h => ?_)
          simp only [Bool.and_eq_true] at h
          exact mul_nonneg (hme h.1) (pow_nonneg_of_even_bool u k h.2)
        have hmw' : |m * u ^ (k + 1)| ≤ (mulCeil48 wp w : ℝ) / (pS48N : ℝ) := by
          rw [pow_succ, ← mul_assoc, abs_mul]
          exact le_trans (mul_le_mul hmw hu (abs_nonneg _) (div_nonneg (Nat.cast_nonneg _) (le_of_lt
            pS48_pos))) (le_mulCeil48 wp w)
        have htail := ih d (k + 1) ev (mulCeil48 wp w) m hmw' hme
        have hstep_sum : sw (a :: b :: qs) (d + k) ev (k % 2 == 0) wp 0 =
            sub a (d + k) (ev && (k % 2 == 0)) true wp 0 +
            sw (b :: qs) (d + (k + 1)) ev ((k + 1) % 2 == 0) (mulCeil48 wp w) 0 := by
          rw [hcons, nat_add_eq, sumW_lift_acc w hsub_acc sw hnil hone hcons (b :: qs),
            even_bool_succ k, show d + k + 1 = d + (k + 1) by omega]
        have hstep_ev : evalLMD goR d u k (a :: b :: qs) * m =
            goR (d + k) a * u ^ k * m + evalLMD goR d u (k + 1) (b :: qs) * m := by
          change (goR (d + k) a * u ^ k + evalLMD goR d u (k + 1) (b :: qs)) * m = _
          ring
        rw [hstep_sum, hstep_ev]; push_cast; rw [neg_add, add_div]; linarith

private theorem sumW6_sound (minDeg w0 w1 w2 w3 w4 w5 : Nat) {u0 u1 u2 u3 u4 u5 : ℝ}
    (h0 : |u0| ≤ (w0 : ℝ) / (pS48N : ℝ)) (h1 : |u1| ≤ (w1 : ℝ) / (pS48N : ℝ))
    (h2 : |u2| ≤ (w2 : ℝ) / (pS48N : ℝ)) (h3 : |u3| ≤ (w3 : ℝ) / (pS48N : ℝ))
    (h4 : |u4| ≤ (w4 : ℝ) / (pS48N : ℝ)) (h5 : |u5| ≤ (w5 : ℝ) / (pS48N : ℝ)) (p : S6) :
    -((sumW6 minDeg w0 w1 w2 w3 w4 w5 p 0 true true pS48N 0 : Nat) : ℝ) / (pS48N : ℝ) ≤
      evalMDS6 minDeg u0 u1 u2 u3 u4 u5 p := by
  have ha1 := sumW1_acc minDeg w5
  have ha2 := sumW_lift_acc w4 ha1 (sumW2 minDeg w4 w5) (fun _ _ _ _ _ => rfl) (fun _ _ _ _ _ _ =>
    rfl) (fun _ _ _ _ _ _ _ _ => rfl)
  have ha3 := sumW_lift_acc w3 ha2 (sumW3 minDeg w3 w4 w5) (fun _ _ _ _ _ => rfl) (fun _ _ _ _ _ _
    => rfl) (fun _ _ _ _ _ _ _ _ => rfl)
  have ha4 := sumW_lift_acc w2 ha3 (sumW4 minDeg w2 w3 w4 w5) (fun _ _ _ _ _ => rfl) (fun _ _ _ _ _
    _ => rfl) (fun _ _ _ _ _ _ _ _ => rfl)
  have ha5 := sumW_lift_acc w1 ha4 (sumW5 minDeg w1 w2 w3 w4 w5) (fun _ _ _ _ _ => rfl) (fun _ _ _ _
    _ _ => rfl) (fun _ _ _ _ _ _ _ _ => rfl)
  have hb1 : ∀ (a : S1) (d : Nat) (ev : Bool) (wp : Nat) (m : ℝ), |m| ≤ (wp : ℝ) / (pS48N : ℝ) → (ev
    = true → 0 ≤ m) →
      -((sumW1 minDeg w5 a d ev true wp 0 : Nat) : ℝ) / (pS48N : ℝ) ≤ evalMDS1 minDeg u5 d a * m :=
    fun a d ev wp m hm hme => by simpa [evalMDS1] using sumW1_bound minDeg w5 h5 a d 0 ev wp m (by
      simpa using hm) hme
  have hb2 : ∀ (a : S2) (d : Nat) (ev : Bool) (wp : Nat) (m : ℝ), |m| ≤ (wp : ℝ) / (pS48N : ℝ) → (ev
    = true → 0 ≤ m) →
      -((sumW2 minDeg w4 w5 a d ev true wp 0 : Nat) : ℝ) / (pS48N : ℝ) ≤ evalMDS2 minDeg u4 u5 d a *
        m :=
    fun a d ev wp m hm hme => by
      simpa [evalMDS2] using sumW_lift_bound w4 h4 ha1 hb1 (sumW2 minDeg w4 w5) (fun _ _ _ _ _ =>
        rfl) (fun _ _ _ _ _ _ => rfl) (fun _ _ _ _ _ _ _ _ => rfl) a d 0 ev wp m (by simpa using hm)
        hme
  have hb3 : ∀ (a : S3) (d : Nat) (ev : Bool) (wp : Nat) (m : ℝ), |m| ≤ (wp : ℝ) / (pS48N : ℝ) → (ev
    = true → 0 ≤ m) →
      -((sumW3 minDeg w3 w4 w5 a d ev true wp 0 : Nat) : ℝ) / (pS48N : ℝ) ≤ evalMDS3 minDeg u3 u4 u5
        d a * m :=
    fun a d ev wp m hm hme => by
      simpa [evalMDS3] using sumW_lift_bound w3 h3 ha2 hb2 (sumW3 minDeg w3 w4 w5) (fun _ _ _ _ _ =>
        rfl) (fun _ _ _ _ _ _ => rfl) (fun _ _ _ _ _ _ _ _ => rfl) a d 0 ev wp m (by simpa using hm)
        hme
  have hb4 : ∀ (a : S4) (d : Nat) (ev : Bool) (wp : Nat) (m : ℝ), |m| ≤ (wp : ℝ) / (pS48N : ℝ) → (ev
    = true → 0 ≤ m) →
      -((sumW4 minDeg w2 w3 w4 w5 a d ev true wp 0 : Nat) : ℝ) / (pS48N : ℝ) ≤ evalMDS4 minDeg u2 u3
        u4 u5 d a * m :=
    fun a d ev wp m hm hme => by
      simpa [evalMDS4] using sumW_lift_bound w2 h2 ha3 hb3 (sumW4 minDeg w2 w3 w4 w5) (fun _ _ _ _ _
        => rfl) (fun _ _ _ _ _ _ => rfl) (fun _ _ _ _ _ _ _ _ => rfl) a d 0 ev wp m (by simpa using
        hm) hme
  have hb5 : ∀ (a : S5) (d : Nat) (ev : Bool) (wp : Nat) (m : ℝ), |m| ≤ (wp : ℝ) / (pS48N : ℝ) → (ev
    = true → 0 ≤ m) →
      -((sumW5 minDeg w1 w2 w3 w4 w5 a d ev true wp 0 : Nat) : ℝ) / (pS48N : ℝ) ≤ evalMDS5 minDeg u1
        u2 u3 u4 u5 d a * m :=
    fun a d ev wp m hm hme => by
      simpa [evalMDS5] using sumW_lift_bound w1 h1 ha4 hb4 (sumW5 minDeg w1 w2 w3 w4 w5) (fun _ _ _
        _ _ => rfl) (fun _ _ _ _ _ _ => rfl) (fun _ _ _ _ _ _ _ _ => rfl) a d 0 ev wp m (by simpa
        using hm) hme
  have hb6 := sumW_lift_bound w0 h0 ha5 hb5 (sumW6 minDeg w0 w1 w2 w3 w4 w5) (fun _ _ _ _ _ => rfl)
    (fun _ _ _ _ _ _ => rfl) (fun _ _ _ _ _ _ _ _ => rfl)
    p 0 0 true pS48N 1 (by simp [div_self (ne_of_gt pS48_pos)]) (fun _ => zero_le_one)
  simpa [evalMDS6] using hb6

/-! ## 4. Low-Degree Extraction (`evalLtS6_one`, `evalLtS6_three`) & `checkBound0S6_sound` -/

private theorem evalLMD_eq_zero_of_ge {α} {ev : Nat → α → ℝ} {M d : Nat} (z : ℝ)
    (h0 : ∀ n a, M ≤ n → ev n a = 0) (hd : M ≤ d) (xs : List α) : evalLMD ev d z 0 xs = 0 :=
  evalLMD_of_zero ev d z xs 0 (fun n a hn => h0 n a (by omega))

private theorem evalLMD_deg1 {α} {ev : Nat → α → ℝ} {z0 : α} {M : Nat} (z : ℝ)
    (h0 : ∀ n a, M ≤ n → ev n a = 0) (h0z : ∀ n, ev n z0 = 0) (d : Nat) (hd : M = d + 1) (xs : List
      α) :
    evalLMD ev d z 0 xs = ev d (getSL z0 0 xs) := by
  cases xs with
  | nil => simp [evalLMD, getSL, h0z]
  | cons a t => simp only [evalLMD, Nat.add_zero, pow_zero, mul_one, getSL]; rw [evalLMD_of_zero ev
    d z t 1 (fun n b hn => h0 n b (by omega)), add_zero]

private theorem evalLMD_deg2 {α} {ev : Nat → α → ℝ} {z0 : α} {M : Nat} (z : ℝ)
    (h0 : ∀ n a, M ≤ n → ev n a = 0) (h0z : ∀ n, ev n z0 = 0) (d : Nat) (hd : M = d + 2) (xs : List
      α) :
    evalLMD ev d z 0 xs = ev d (getSL z0 0 xs) + ev (d + 1) (getSL z0 1 xs) * z := by
  cases xs with
  | nil => simp [evalLMD, getSL, h0z]
  | cons a t => cases t with
    | nil => simp [evalLMD, getSL, h0z]
    | cons b u => simp only [evalLMD, Nat.add_zero, pow_zero, mul_one, getSL]; rw [evalLMD_of_zero
      ev d z u 2 (fun n c hn => h0 n c (by omega))]; ring

private theorem evalLMD_deg3 {α} {ev : Nat → α → ℝ} {z0 : α} {M : Nat} (z : ℝ)
    (h0 : ∀ n a, M ≤ n → ev n a = 0) (h0z : ∀ n, ev n z0 = 0) (d : Nat) (hd : M = d + 3) (xs : List
      α) :
    evalLMD ev d z 0 xs = ev d (getSL z0 0 xs) + ev (d + 1) (getSL z0 1 xs) * z + ev (d + 2) (getSL
      z0 2 xs) * z ^ 2 := by
  cases xs with
  | nil => simp [evalLMD, getSL, h0z]
  | cons a t => cases t with
    | nil => simp [evalLMD, getSL, h0z]
    | cons b u => cases u with
      | nil => simp [evalLMD, getSL, h0z]
      | cons c v => simp only [evalLMD, Nat.add_zero, pow_zero, mul_one, getSL]; rw [evalLMD_of_zero
        ev d z v 3 (fun n w hn => h0 n w (by omega))]; ring

private theorem evalLtS0_ge (M n : Nat) (a : SN) (hn : M ≤ n) : evalLtS0 M n a = 0 := by unfold
  evalLtS0; split_ifs with h; omega; rfl
private theorem evalLtS0_nil (M n : Nat) : evalLtS0 M n sn0 = 0 := by unfold evalLtS0; split_ifs <;>
  simp [snVal_zero]
private theorem evalLtS1_ge (M : Nat) (z5 : ℝ) (n : Nat) (a : S1) (hn : M ≤ n) : evalLtS1 M z5 n a =
  0 := evalLMD_eq_zero_of_ge z5 (evalLtS0_ge M) hn a
private theorem evalLtS2_ge (M : Nat) (z4 z5 : ℝ) (n : Nat) (a : S2) (hn : M ≤ n) : evalLtS2 M z4 z5
  n a = 0 := evalLMD_eq_zero_of_ge z4 (evalLtS1_ge M z5) hn a
private theorem evalLtS3_ge (M : Nat) (z3 z4 z5 : ℝ) (n : Nat) (a : S3) (hn : M ≤ n) : evalLtS3 M z3
  z4 z5 n a = 0 := evalLMD_eq_zero_of_ge z3 (evalLtS2_ge M z4 z5) hn a
private theorem evalLtS4_ge (M : Nat) (z2 z3 z4 z5 : ℝ) (n : Nat) (a : S4) (hn : M ≤ n) : evalLtS4 M
  z2 z3 z4 z5 n a = 0 := evalLMD_eq_zero_of_ge z2 (evalLtS3_ge M z3 z4 z5) hn a
private theorem evalLtS5_ge (M : Nat) (z1 z2 z3 z4 z5 : ℝ) (n : Nat) (a : S5) (hn : M ≤ n) :
  evalLtS5 M z1 z2 z3 z4 z5 n a = 0 := evalLMD_eq_zero_of_ge z1 (evalLtS4_ge M z2 z3 z4 z5) hn a

private theorem evalLtS6_one (u0 u1 u2 u3 u4 u5 : ℝ) (p : S6) :
    evalLtS6 1 u0 u1 u2 u3 u4 u5 p = snVal (getCoefS6 p 0 0 0 0 0 0) := by
  unfold evalLtS6 getCoefS6
  rw [evalLMD_deg1 (z0 := []) u0 (evalLtS5_ge 1 u1 u2 u3 u4 u5) (fun _ => rfl) 0 rfl]
  unfold evalLtS5; rw [evalLMD_deg1 (z0 := []) u1 (evalLtS4_ge 1 u2 u3 u4 u5) (fun _ => rfl) 0 rfl]
  unfold evalLtS4; rw [evalLMD_deg1 (z0 := []) u2 (evalLtS3_ge 1 u3 u4 u5) (fun _ => rfl) 0 rfl]
  unfold evalLtS3; rw [evalLMD_deg1 (z0 := []) u3 (evalLtS2_ge 1 u4 u5) (fun _ => rfl) 0 rfl]
  unfold evalLtS2; rw [evalLMD_deg1 (z0 := []) u4 (evalLtS1_ge 1 u5) (fun _ => rfl) 0 rfl]
  unfold evalLtS1; rw [evalLMD_deg1 (z0 := sn0) u5 (evalLtS0_ge 1) (evalLtS0_nil 1) 0 rfl]
  simp [evalLtS0]

theorem checkBound0S6_sound {epsErr w0 w1 w2 w3 w4 w5 : Nat} {p : S6}
    (hchk : checkBound0S6 epsErr w0 w1 w2 w3 w4 w5 p = true)
    {u0 u1 u2 u3 u4 u5 : ℝ}
    (h0 : |u0| ≤ (w0 : ℝ) / (pS48N : ℝ)) (h1 : |u1| ≤ (w1 : ℝ) / (pS48N : ℝ))
    (h2 : |u2| ≤ (w2 : ℝ) / (pS48N : ℝ)) (h3 : |u3| ≤ (w3 : ℝ) / (pS48N : ℝ))
    (h4 : |u4| ≤ (w4 : ℝ) / (pS48N : ℝ)) (h5 : |u5| ≤ (w5 : ℝ) / (pS48N : ℝ)) :
    (epsErr : ℝ) / (pS48N : ℝ) < evalS6 u0 u1 u2 u3 u4 u5 p := by
  unfold checkBound0S6 at hchk
  cases ha0 : getCoefS6 p 0 0 0 0 0 0 with
  | neg _ => simp [ha0] at hchk
  | pos a0 =>
      simp only [ha0, nat_add_eq] at hchk
      have hltN : sumW6 1 w0 w1 w2 w3 w4 w5 p 0 true true pS48N 0 + epsErr < a0 := Nat.blt_eq.mp
        hchk
      have hrem := sumW6_sound 1 w0 w1 w2 w3 w4 w5 h0 h1 h2 h3 h4 h5 p
      have hsplit := evalLt_add_MDS6 1 u0 u1 u2 u3 u4 u5 p
      rw [evalLtS6_one, ha0] at hsplit
      have hltR : ((sumW6 1 w0 w1 w2 w3 w4 w5 p 0 true true pS48N 0 : ℝ) + (epsErr : ℝ)) / (pS48N :
        ℝ) < (a0 : ℝ) / (pS48N : ℝ) :=
        div_lt_div_of_pos_right (by exact_mod_cast hltN) pS48_pos
      simp only [snVal] at hsplit; rw [add_div] at hltR; rw [neg_div] at hrem; linarith

/-! ## 5. Order-2 Gershgorin `checkQuadS6_sound` -/

private theorem evalLtS6_three (u0 u1 u2 u3 u4 u5 : ℝ) (p : S6) :
    evalLtS6 3 u0 u1 u2 u3 u4 u5 p =
      snVal (getCoefS6 p 0 0 0 0 0 0) +
      (snVal (getCoefS6 p 1 0 0 0 0 0) * u0 + snVal (getCoefS6 p 0 1 0 0 0 0) * u1 +
       snVal (getCoefS6 p 0 0 1 0 0 0) * u2 + snVal (getCoefS6 p 0 0 0 1 0 0) * u3 +
       snVal (getCoefS6 p 0 0 0 0 1 0) * u4 + snVal (getCoefS6 p 0 0 0 0 0 1) * u5) +
      (snVal (getCoefS6 p 2 0 0 0 0 0) * u0 ^ 2 + snVal (getCoefS6 p 0 2 0 0 0 0) * u1 ^ 2 +
       snVal (getCoefS6 p 0 0 2 0 0 0) * u2 ^ 2 + snVal (getCoefS6 p 0 0 0 2 0 0) * u3 ^ 2 +
       snVal (getCoefS6 p 0 0 0 0 2 0) * u4 ^ 2 + snVal (getCoefS6 p 0 0 0 0 0 2) * u5 ^ 2) +
      (snVal (getCoefS6 p 1 1 0 0 0 0) * (u0 * u1) + snVal (getCoefS6 p 1 0 1 0 0 0) * (u0 * u2) +
       snVal (getCoefS6 p 1 0 0 1 0 0) * (u0 * u3) + snVal (getCoefS6 p 1 0 0 0 1 0) * (u0 * u4) +
       snVal (getCoefS6 p 1 0 0 0 0 1) * (u0 * u5) +
       snVal (getCoefS6 p 0 1 1 0 0 0) * (u1 * u2) + snVal (getCoefS6 p 0 1 0 1 0 0) * (u1 * u3) +
       snVal (getCoefS6 p 0 1 0 0 1 0) * (u1 * u4) + snVal (getCoefS6 p 0 1 0 0 0 1) * (u1 * u5) +
       snVal (getCoefS6 p 0 0 1 1 0 0) * (u2 * u3) + snVal (getCoefS6 p 0 0 1 0 1 0) * (u2 * u4) +
       snVal (getCoefS6 p 0 0 1 0 0 1) * (u2 * u5) +
       snVal (getCoefS6 p 0 0 0 1 1 0) * (u3 * u4) + snVal (getCoefS6 p 0 0 0 1 0 1) * (u3 * u5) +
       snVal (getCoefS6 p 0 0 0 0 1 1) * (u4 * u5)) := by
  have h1_0 (r : S1) : evalLtS1 3 u5 0 r = snVal (getSL sn0 0 r) + snVal (getSL sn0 1 r) * u5 +
    snVal (getSL sn0 2 r) * u5 ^ 2 := by
    unfold evalLtS1; rw [evalLMD_deg3 u5 (evalLtS0_ge 3) (evalLtS0_nil 3) 0 rfl]; simp [evalLtS0]
  have h1_1 (r : S1) : evalLtS1 3 u5 1 r = snVal (getSL sn0 0 r) + snVal (getSL sn0 1 r) * u5 := by
    unfold evalLtS1; rw [evalLMD_deg2 u5 (evalLtS0_ge 3) (evalLtS0_nil 3) 1 rfl]; simp [evalLtS0]
  have h1_2 (r : S1) : evalLtS1 3 u5 2 r = snVal (getSL sn0 0 r) := by
    unfold evalLtS1; rw [evalLMD_deg1 u5 (evalLtS0_ge 3) (evalLtS0_nil 3) 2 rfl]; simp [evalLtS0]
  have h2_0 (r : S2) := evalLMD_deg3 (z0 := []) u4 (evalLtS1_ge 3 u5) (fun _ => rfl) 0 rfl r
  have h2_1 (r : S2) := evalLMD_deg2 (z0 := []) u4 (evalLtS1_ge 3 u5) (fun _ => rfl) 1 rfl r
  have h2_2 (r : S2) := evalLMD_deg1 (z0 := []) u4 (evalLtS1_ge 3 u5) (fun _ => rfl) 2 rfl r
  have h3_0 (r : S3) := evalLMD_deg3 (z0 := []) u3 (evalLtS2_ge 3 u4 u5) (fun _ => rfl) 0 rfl r
  have h3_1 (r : S3) := evalLMD_deg2 (z0 := []) u3 (evalLtS2_ge 3 u4 u5) (fun _ => rfl) 1 rfl r
  have h3_2 (r : S3) := evalLMD_deg1 (z0 := []) u3 (evalLtS2_ge 3 u4 u5) (fun _ => rfl) 2 rfl r
  have h4_0 (r : S4) := evalLMD_deg3 (z0 := []) u2 (evalLtS3_ge 3 u3 u4 u5) (fun _ => rfl) 0 rfl r
  have h4_1 (r : S4) := evalLMD_deg2 (z0 := []) u2 (evalLtS3_ge 3 u3 u4 u5) (fun _ => rfl) 1 rfl r
  have h4_2 (r : S4) := evalLMD_deg1 (z0 := []) u2 (evalLtS3_ge 3 u3 u4 u5) (fun _ => rfl) 2 rfl r
  have h5_0 (r : S5) := evalLMD_deg3 (z0 := []) u1 (evalLtS4_ge 3 u2 u3 u4 u5) (fun _ => rfl) 0 rfl
    r
  have h5_1 (r : S5) := evalLMD_deg2 (z0 := []) u1 (evalLtS4_ge 3 u2 u3 u4 u5) (fun _ => rfl) 1 rfl
    r
  have h5_2 (r : S5) := evalLMD_deg1 (z0 := []) u1 (evalLtS4_ge 3 u2 u3 u4 u5) (fun _ => rfl) 2 rfl
    r
  unfold evalLtS6
  rw [evalLMD_deg3 (z0 := []) u0 (evalLtS5_ge 3 u1 u2 u3 u4 u5) (fun _ => rfl) 0 rfl]
  simp only [evalLtS5, evalLtS4, evalLtS3, evalLtS2, h5_0, h5_1, h5_2, h4_0, h4_1, h4_2, h3_0, h3_1,
    h3_2, h2_0, h2_1, h2_2, h1_0, h1_1, h1_2, getCoefS6]
  ring

private theorem quadCostCoord_bound48 {gi di : Int} {g z : ℝ}
    (hgi : |g| ≤ (gi : ℝ) / (pS48N : ℝ)) (hz : |z| ≤ 1) :
    -((if 0 < di && gi ≤ di then iClDiv (gi * gi) (2 * di) else gi - iFlDiv di 2 : Int) : ℝ) /
      (pS48N : ℝ) ≤
      g * z + ((di : ℝ) / (pS48N : ℝ)) / 2 * z ^ 2 := by
  have hp := pS48_pos
  have hgz : -((gi : ℝ) / (pS48N : ℝ)) * |z| ≤ g * z := by
    have h1 : |g * z| ≤ (gi : ℝ) / (pS48N : ℝ) * |z| := by rw [abs_mul]; exact
      mul_le_mul_of_nonneg_right hgi (abs_nonneg z)
    linarith [(abs_le.mp h1).1]
  have hz2 : z ^ 2 = |z| ^ 2 := (sq_abs z).symm
  set t := |z|; have ht0 : 0 ≤ t := abs_nonneg z; have ht1 : t ≤ 1 := hz; rw [hz2]
  split_ifs with hc
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    have hcl := le_iClDiv (gi * gi) (2 * di) (by omega); push_cast at hcl
    have hdi_r : (0 : ℝ) < (di : ℝ) := Int.cast_pos.mpr hc.1
    have hsq : 0 ≤ ((di : ℝ) * t - (gi : ℝ)) ^ 2 := sq_nonneg _
    have hmain : -((gi : ℝ) * (gi : ℝ) / (2 * (di : ℝ))) ≤ -(gi : ℝ) * t + (di : ℝ) / 2 * t ^ 2 :=
      by
      rw [← neg_div, div_le_iff₀ (by linarith : (0 : ℝ) < 2 * (di : ℝ))]; nlinarith
    have hdiv := div_le_div_of_nonneg_right (le_trans (neg_le_neg hcl) hmain) (le_of_lt hp)
    have hrew : (-(gi : ℝ) * t + (di : ℝ) / 2 * t ^ 2) / (pS48N : ℝ) = -((gi : ℝ) / (pS48N : ℝ)) * t
      + ((di : ℝ) / (pS48N : ℝ)) / 2 * t ^ 2 := by ring
    have hneg : -((iClDiv (gi * gi) (2 * di) : Int) : ℝ) / (pS48N : ℝ) = (-(iClDiv (gi * gi) (2 *
      di) : ℝ)) / (pS48N : ℝ) := by ring
    linarith
  · have hfl := iFlDiv_le di 2 (by decide); push_cast at hfl
    have hcase : (di : ℝ) ≤ 0 ∨ (di : ℝ) < (gi : ℝ) := by
      simp only [Bool.and_eq_true, decide_eq_true_eq, not_and_or, not_lt, not_le] at hc
      rcases hc with h | h
      · exact Or.inl (by exact_mod_cast h)
      · exact Or.inr (by exact_mod_cast h)
    have hmain : -((gi : ℝ) - (di : ℝ) / 2) ≤ -(gi : ℝ) * t + (di : ℝ) / 2 * t ^ 2 := by
      have hfac : (-(gi : ℝ) * t + (di : ℝ) / 2 * t ^ 2) - (-((gi : ℝ) - (di : ℝ) / 2)) = (1 - t) *
        ((gi : ℝ) - (di : ℝ) / 2 * (1 + t)) := by ring
      have hgi_nn : (0 : ℝ) ≤ (gi : ℝ) := by
        have : (0 : ℝ) ≤ (gi : ℝ) / (pS48N : ℝ) := le_trans (abs_nonneg g) hgi
        exact (div_nonneg_iff.mp this).elim (fun h => h.1) (fun h => by linarith)
      rcases hcase with hle | hlt
      · have := mul_nonneg (show 0 ≤ 1 - t by linarith) (show 0 ≤ (gi : ℝ) - (di : ℝ) / 2 * (1 + t)
        by nlinarith); linarith
      · have := mul_nonneg (show 0 ≤ 1 - t by linarith) (show 0 ≤ (gi : ℝ) - (di : ℝ) / 2 * (1 + t)
        by nlinarith); linarith
    have h1 : -((gi - iFlDiv di 2 : Int) : ℝ) ≤ -((gi : ℝ) - (di : ℝ) / 2) := by push_cast; linarith
    have hdiv := div_le_div_of_nonneg_right (le_trans h1 hmain) (le_of_lt hp)
    have hrew : (-(gi : ℝ) * t + (di : ℝ) / 2 * t ^ 2) / (pS48N : ℝ) = -((gi : ℝ) / (pS48N : ℝ)) * t
      + ((di : ℝ) / (pS48N : ℝ)) / 2 * t ^ 2 := by ring
    linarith

private theorem off_pair_bound48 {hN : Nat} {h za zb : ℝ} (hh : |h| ≤ (hN : ℝ) / (pS48N : ℝ)) :
    -((hN : ℝ) / (pS48N : ℝ)) / 2 * za ^ 2 - ((hN : ℝ) / (pS48N : ℝ)) / 2 * zb ^ 2 ≤ h * (za * zb)
      := by
  have ha0 : 0 ≤ (hN : ℝ) / (pS48N : ℝ) := div_nonneg (Nat.cast_nonneg _) (le_of_lt pS48_pos)
  have h1 : |h * (za * zb)| ≤ ((hN : ℝ) / (pS48N : ℝ)) * |za * zb| := by rw [abs_mul]; exact
    mul_le_mul_of_nonneg_right hh (abs_nonneg _)
  have h2 : 2 * |za * zb| ≤ za ^ 2 + zb ^ 2 := by rw [abs_mul]; nlinarith [sq_nonneg (|za| - |zb|),
    sq_abs za, sq_abs zb]
  have h3 : -((hN : ℝ) / (pS48N : ℝ)) * |za * zb| ≤ h * (za * zb) := by linarith [(abs_le.mp h1).1]
  nlinarith

private theorem u_eq_w_mul_z {u : ℝ} {w : Nat} (hu : |u| ≤ (w : ℝ) / (pS48N : ℝ)) :
    ∃ z : ℝ, |z| ≤ 1 ∧ u = ((w : ℝ) / (pS48N : ℝ)) * z := by
  by_cases hw : w = 0
  · subst hw; simp only [Nat.cast_zero, zero_div] at hu ⊢
    refine ⟨0, by norm_num, ?_⟩; simp [abs_nonpos_iff.mp hu]
  · have hwp : (0 : ℝ) < (w : ℝ) / (pS48N : ℝ) := div_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hw))
    pS48_pos
    refine ⟨u / ((w : ℝ) / (pS48N : ℝ)), ?_, by field_simp [ne_of_gt hwp, ne_of_gt pS48_pos]⟩
    rw [abs_div, abs_of_pos hwp, div_le_one hwp]; exact hu

private theorem sn_mul_w_abs (v : SN) (w : Nat) :
    |snVal v * ((w : ℝ) / (pS48N : ℝ))| ≤ (mulCeil48 (snAbs v) w : ℝ) / (pS48N : ℝ) := by
  rw [abs_mul, snVal_abs, abs_of_nonneg (div_nonneg (Nat.cast_nonneg w) (le_of_lt pS48_pos))]
  exact le_mulCeil48 (snAbs v) w

private theorem sn_mul_ww_abs (v : SN) (wi wj : Nat) :
    |snVal v * (((wi : ℝ) / (pS48N : ℝ)) * ((wj : ℝ) / (pS48N : ℝ)))| ≤
      (mulCeil48 (snAbs v) (mulCeil48 wi wj) : ℝ) / (pS48N : ℝ) := by
  rw [abs_mul, snVal_abs, abs_of_nonneg (mul_nonneg (div_nonneg (Nat.cast_nonneg wi) (le_of_lt
    pS48_pos)) (div_nonneg (Nat.cast_nonneg wj) (le_of_lt pS48_pos)))]
  exact le_trans (mul_le_mul_of_nonneg_left (le_mulCeil48 wi wj) (div_nonneg (Nat.cast_nonneg _)
    (le_of_lt pS48_pos))) (le_mulCeil48 (snAbs v) (mulCeil48 wi wj))

private theorem sn_qdiag_lo (v : SN) (w : Nat) :
    ((match v with | .pos m => (mulFl48 m (mulFl48 w w) : Int) | .neg m => -(mulCeil48 m (mulCeil48
      w w) : Int) : Int) : ℝ) / (pS48N : ℝ) ≤
      snVal v * ((w : ℝ) / (pS48N : ℝ)) ^ 2 := by
  cases v with
  | pos m =>
      simp only [Int.cast_natCast, snVal, sq]
      exact le_trans (mulFl48_le m (mulFl48 w w))
        (mul_le_mul_of_nonneg_left (mulFl48_le w w) (div_nonneg (Nat.cast_nonneg m) (le_of_lt
          pS48_pos)))
  | neg m =>
      simp only [Int.cast_neg, Int.cast_natCast, snVal, sq]
      have h1 : ((m : ℝ) / (pS48N : ℝ)) * (((w : ℝ) / (pS48N : ℝ)) * ((w : ℝ) / (pS48N : ℝ))) ≤
        (mulCeil48 m (mulCeil48 w w) : ℝ) / (pS48N : ℝ) :=
        le_trans (mul_le_mul_of_nonneg_left (le_mulCeil48 w w) (div_nonneg (Nat.cast_nonneg m)
          (le_of_lt pS48_pos))) (le_mulCeil48 m (mulCeil48 w w))
      have hrew : -((m : ℝ)) / (pS48N : ℝ) * (((w : ℝ) / (pS48N : ℝ)) * ((w : ℝ) / (pS48N : ℝ))) =
          -(((m : ℝ) / (pS48N : ℝ)) * (((w : ℝ) / (pS48N : ℝ)) * ((w : ℝ) / (pS48N : ℝ)))) := by
            ring
      rw [hrew, neg_div]; linarith

theorem checkQuadS6_sound {epsErr w0 w1 w2 w3 w4 w5 : Nat} {p : S6}
    (hchk : checkQuadS6 epsErr w0 w1 w2 w3 w4 w5 p = true)
    {u0 u1 u2 u3 u4 u5 : ℝ}
    (h0 : |u0| ≤ (w0 : ℝ) / (pS48N : ℝ)) (h1 : |u1| ≤ (w1 : ℝ) / (pS48N : ℝ))
    (h2 : |u2| ≤ (w2 : ℝ) / (pS48N : ℝ)) (h3 : |u3| ≤ (w3 : ℝ) / (pS48N : ℝ))
    (h4 : |u4| ≤ (w4 : ℝ) / (pS48N : ℝ)) (h5 : |u5| ≤ (w5 : ℝ) / (pS48N : ℝ)) :
    (epsErr : ℝ) / (pS48N : ℝ) < evalS6 u0 u1 u2 u3 u4 u5 p := by
  unfold checkQuadS6 at hchk
  cases ha0 : getCoefS6 p 0 0 0 0 0 0 with
  | neg _ => simp [ha0] at hchk
  | pos a0 =>
      simp only [ha0, decide_eq_true_eq] at hchk
      obtain ⟨z0, hz0, hu0⟩ := u_eq_w_mul_z h0
      obtain ⟨z1, hz1, hu1⟩ := u_eq_w_mul_z h1
      obtain ⟨z2, hz2, hu2⟩ := u_eq_w_mul_z h2
      obtain ⟨z3, hz3, hu3⟩ := u_eq_w_mul_z h3
      obtain ⟨z4, hz4, hu4⟩ := u_eq_w_mul_z h4
      obtain ⟨z5, hz5, hu5⟩ := u_eq_w_mul_z h5
      have hrem := sumW6_sound 3 w0 w1 w2 w3 w4 w5 h0 h1 h2 h3 h4 h5 p
      have hsplit := evalLt_add_MDS6 3 u0 u1 u2 u3 u4 u5 p
      rw [evalLtS6_three, ha0] at hsplit
      have hfr : List.finRange 6 = [0, 1, 2, 3, 4, 5] := by decide
      rw [hfr] at hchk
      simp only [List.foldl_cons, List.foldl_nil, zero_add] at hchk
      have hq_unfold : ∀ i : Fin 6, quadCostCoordS6 w0 w1 w2 w3 w4 w5 p i =
          let wi := getW6 w0 w1 w2 w3 w4 w5 i
          let gi : Int := (mulCeil48 (snAbs (getGS6 p i)) wi : Int)
          let off : Nat := ([0, 1, 2, 3, 4, 5] : List (Fin 6)).foldl (fun acc j =>
            if j == i then acc else Nat.add acc (mulCeil48 (snAbs (getHOffS6 p i j)) (mulCeil48 wi
              (getW6 w0 w1 w2 w3 w4 w5 j)))) 0
          let qlo : Int := match getQDiagS6 p i with | .pos m => (mulFl48 m (mulFl48 wi wi) : Int) |
            .neg m => -(mulCeil48 m (mulCeil48 wi wi) : Int)
          let di : Int := 2 * qlo - (off : Int)
          if 0 < di && gi ≤ di then iClDiv (gi * gi) (2 * di) else gi - iFlDiv di 2 := by
        intro i; unfold quadCostCoordS6; rw [hfr]
        rfl
      have hc0 := quadCostCoord_bound48 (di := 2 * (match getQDiagS6 p 0 with | .pos m => (mulFl48 m
        (mulFl48 w0 w0) : Int) | .neg m => -(mulCeil48 m (mulCeil48 w0 w0) : Int)) -
        ((mulCeil48 (snAbs (getCoefS6 p 1 1 0 0 0 0)) (mulCeil48 w0 w1) + mulCeil48 (snAbs
          (getCoefS6 p 1 0 1 0 0 0)) (mulCeil48 w0 w2) +
          mulCeil48 (snAbs (getCoefS6 p 1 0 0 1 0 0)) (mulCeil48 w0 w3) + mulCeil48 (snAbs
            (getCoefS6 p 1 0 0 0 1 0)) (mulCeil48 w0 w4) +
          mulCeil48 (snAbs (getCoefS6 p 1 0 0 0 0 1)) (mulCeil48 w0 w5) : Nat) : Int)) (sn_mul_w_abs
            (getCoefS6 p 1 0 0 0 0 0) w0) hz0
      have hc1 := quadCostCoord_bound48 (di := 2 * (match getQDiagS6 p 1 with | .pos m => (mulFl48 m
        (mulFl48 w1 w1) : Int) | .neg m => -(mulCeil48 m (mulCeil48 w1 w1) : Int)) -
        ((mulCeil48 (snAbs (getCoefS6 p 1 1 0 0 0 0)) (mulCeil48 w1 w0) + mulCeil48 (snAbs
          (getCoefS6 p 0 1 1 0 0 0)) (mulCeil48 w1 w2) +
          mulCeil48 (snAbs (getCoefS6 p 0 1 0 1 0 0)) (mulCeil48 w1 w3) + mulCeil48 (snAbs
            (getCoefS6 p 0 1 0 0 1 0)) (mulCeil48 w1 w4) +
          mulCeil48 (snAbs (getCoefS6 p 0 1 0 0 0 1)) (mulCeil48 w1 w5) : Nat) : Int)) (sn_mul_w_abs
            (getCoefS6 p 0 1 0 0 0 0) w1) hz1
      have hc2 := quadCostCoord_bound48 (di := 2 * (match getQDiagS6 p 2 with | .pos m => (mulFl48 m
        (mulFl48 w2 w2) : Int) | .neg m => -(mulCeil48 m (mulCeil48 w2 w2) : Int)) -
        ((mulCeil48 (snAbs (getCoefS6 p 1 0 1 0 0 0)) (mulCeil48 w2 w0) + mulCeil48 (snAbs
          (getCoefS6 p 0 1 1 0 0 0)) (mulCeil48 w2 w1) +
          mulCeil48 (snAbs (getCoefS6 p 0 0 1 1 0 0)) (mulCeil48 w2 w3) + mulCeil48 (snAbs
            (getCoefS6 p 0 0 1 0 1 0)) (mulCeil48 w2 w4) +
          mulCeil48 (snAbs (getCoefS6 p 0 0 1 0 0 1)) (mulCeil48 w2 w5) : Nat) : Int)) (sn_mul_w_abs
            (getCoefS6 p 0 0 1 0 0 0) w2) hz2
      have hc3 := quadCostCoord_bound48 (di := 2 * (match getQDiagS6 p 3 with | .pos m => (mulFl48 m
        (mulFl48 w3 w3) : Int) | .neg m => -(mulCeil48 m (mulCeil48 w3 w3) : Int)) -
        ((mulCeil48 (snAbs (getCoefS6 p 1 0 0 1 0 0)) (mulCeil48 w3 w0) + mulCeil48 (snAbs
          (getCoefS6 p 0 1 0 1 0 0)) (mulCeil48 w3 w1) +
          mulCeil48 (snAbs (getCoefS6 p 0 0 1 1 0 0)) (mulCeil48 w3 w2) + mulCeil48 (snAbs
            (getCoefS6 p 0 0 0 1 1 0)) (mulCeil48 w3 w4) +
          mulCeil48 (snAbs (getCoefS6 p 0 0 0 1 0 1)) (mulCeil48 w3 w5) : Nat) : Int)) (sn_mul_w_abs
            (getCoefS6 p 0 0 0 1 0 0) w3) hz3
      have hc4 := quadCostCoord_bound48 (di := 2 * (match getQDiagS6 p 4 with | .pos m => (mulFl48 m
        (mulFl48 w4 w4) : Int) | .neg m => -(mulCeil48 m (mulCeil48 w4 w4) : Int)) -
        ((mulCeil48 (snAbs (getCoefS6 p 1 0 0 0 1 0)) (mulCeil48 w4 w0) + mulCeil48 (snAbs
          (getCoefS6 p 0 1 0 0 1 0)) (mulCeil48 w4 w1) +
          mulCeil48 (snAbs (getCoefS6 p 0 0 1 0 1 0)) (mulCeil48 w4 w2) + mulCeil48 (snAbs
            (getCoefS6 p 0 0 0 1 1 0)) (mulCeil48 w4 w3) +
          mulCeil48 (snAbs (getCoefS6 p 0 0 0 0 1 1)) (mulCeil48 w4 w5) : Nat) : Int)) (sn_mul_w_abs
            (getCoefS6 p 0 0 0 0 1 0) w4) hz4
      have hc5 := quadCostCoord_bound48 (di := 2 * (match getQDiagS6 p 5 with | .pos m => (mulFl48 m
        (mulFl48 w5 w5) : Int) | .neg m => -(mulCeil48 m (mulCeil48 w5 w5) : Int)) -
        ((mulCeil48 (snAbs (getCoefS6 p 1 0 0 0 0 1)) (mulCeil48 w5 w0) + mulCeil48 (snAbs
          (getCoefS6 p 0 1 0 0 0 1)) (mulCeil48 w5 w1) +
          mulCeil48 (snAbs (getCoefS6 p 0 0 1 0 0 1)) (mulCeil48 w5 w2) + mulCeil48 (snAbs
            (getCoefS6 p 0 0 0 1 0 1)) (mulCeil48 w5 w3) +
          mulCeil48 (snAbs (getCoefS6 p 0 0 0 0 1 1)) (mulCeil48 w5 w4) : Nat) : Int)) (sn_mul_w_abs
            (getCoefS6 p 0 0 0 0 0 1) w5) hz5
      have hcomm : ∀ a b : Nat, mulCeil48 a b = mulCeil48 b a := fun a b => by
        unfold mulCeil48; simp only [nat_add_eq, nat_mul_eq, nat_div_eq]; rw [Nat.mul_comm]
      have ho01 := off_pair_bound48 (za := z0) (zb := z1) (sn_mul_ww_abs (getCoefS6 p 1 1 0 0 0 0)
        w0 w1)
      have ho02 := off_pair_bound48 (za := z0) (zb := z2) (sn_mul_ww_abs (getCoefS6 p 1 0 1 0 0 0)
        w0 w2)
      have ho03 := off_pair_bound48 (za := z0) (zb := z3) (sn_mul_ww_abs (getCoefS6 p 1 0 0 1 0 0)
        w0 w3)
      have ho04 := off_pair_bound48 (za := z0) (zb := z4) (sn_mul_ww_abs (getCoefS6 p 1 0 0 0 1 0)
        w0 w4)
      have ho05 := off_pair_bound48 (za := z0) (zb := z5) (sn_mul_ww_abs (getCoefS6 p 1 0 0 0 0 1)
        w0 w5)
      have ho12 := off_pair_bound48 (za := z1) (zb := z2) (sn_mul_ww_abs (getCoefS6 p 0 1 1 0 0 0)
        w1 w2)
      have ho13 := off_pair_bound48 (za := z1) (zb := z3) (sn_mul_ww_abs (getCoefS6 p 0 1 0 1 0 0)
        w1 w3)
      have ho14 := off_pair_bound48 (za := z1) (zb := z4) (sn_mul_ww_abs (getCoefS6 p 0 1 0 0 1 0)
        w1 w4)
      have ho15 := off_pair_bound48 (za := z1) (zb := z5) (sn_mul_ww_abs (getCoefS6 p 0 1 0 0 0 1)
        w1 w5)
      have ho23 := off_pair_bound48 (za := z2) (zb := z3) (sn_mul_ww_abs (getCoefS6 p 0 0 1 1 0 0)
        w2 w3)
      have ho24 := off_pair_bound48 (za := z2) (zb := z4) (sn_mul_ww_abs (getCoefS6 p 0 0 1 0 1 0)
        w2 w4)
      have ho25 := off_pair_bound48 (za := z2) (zb := z5) (sn_mul_ww_abs (getCoefS6 p 0 0 1 0 0 1)
        w2 w5)
      have ho34 := off_pair_bound48 (za := z3) (zb := z4) (sn_mul_ww_abs (getCoefS6 p 0 0 0 1 1 0)
        w3 w4)
      have ho35 := off_pair_bound48 (za := z3) (zb := z5) (sn_mul_ww_abs (getCoefS6 p 0 0 0 1 0 1)
        w3 w5)
      have ho45 := off_pair_bound48 (za := z4) (zb := z5) (sn_mul_ww_abs (getCoefS6 p 0 0 0 0 1 1)
        w4 w5)
      have hqd0 := mul_le_mul_of_nonneg_right (sn_qdiag_lo (getCoefS6 p 2 0 0 0 0 0) w0) (sq_nonneg
        z0)
      have hqd1 := mul_le_mul_of_nonneg_right (sn_qdiag_lo (getCoefS6 p 0 2 0 0 0 0) w1) (sq_nonneg
        z1)
      have hqd2 := mul_le_mul_of_nonneg_right (sn_qdiag_lo (getCoefS6 p 0 0 2 0 0 0) w2) (sq_nonneg
        z2)
      have hqd3 := mul_le_mul_of_nonneg_right (sn_qdiag_lo (getCoefS6 p 0 0 0 2 0 0) w3) (sq_nonneg
        z3)
      have hqd4 := mul_le_mul_of_nonneg_right (sn_qdiag_lo (getCoefS6 p 0 0 0 0 2 0) w4) (sq_nonneg
        z4)
      have hqd5 := mul_le_mul_of_nonneg_right (sn_qdiag_lo (getCoefS6 p 0 0 0 0 0 2) w5) (sq_nonneg
        z5)
      have hchkR : (((sumW6 3 w0 w1 w2 w3 w4 w5 p 0 true true pS48N 0 : Int) +
          (quadCostCoordS6 w0 w1 w2 w3 w4 w5 p 0 + quadCostCoordS6 w0 w1 w2 w3 w4 w5 p 1 +
           quadCostCoordS6 w0 w1 w2 w3 w4 w5 p 2 + quadCostCoordS6 w0 w1 w2 w3 w4 w5 p 3 +
           quadCostCoordS6 w0 w1 w2 w3 w4 w5 p 4 + quadCostCoordS6 w0 w1 w2 w3 w4 w5 p 5) + (epsErr
             : Int) : Int) : ℝ) / (pS48N : ℝ) <
          (a0 : ℝ) / (pS48N : ℝ) := div_lt_div_of_pos_right (by exact_mod_cast hchk) pS48_pos
      simp only [hq_unfold, getW6, getGS6, getQDiagS6, getHOffS6, List.foldl_cons, List.foldl_nil,
        nat_add_eq,
        Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Fin 6).val = 3 from rfl, show (4 : Fin
          6).val = 4 from rfl,
        show (5 : Fin 6).val = 5 from rfl, beq_self_eq_true, ↓reduceIte,
        show ((0 : Fin 6) == 1) = false from rfl, show ((0 : Fin 6) == 2) = false from rfl, show ((0
          : Fin 6) == 3) = false from rfl, show ((0 : Fin 6) == 4) = false from rfl, show ((0 : Fin
          6) == 5) = false from rfl,
        show ((1 : Fin 6) == 0) = false from rfl, show ((1 : Fin 6) == 2) = false from rfl, show ((1
          : Fin 6) == 3) = false from rfl, show ((1 : Fin 6) == 4) = false from rfl, show ((1 : Fin
          6) == 5) = false from rfl,
        show ((2 : Fin 6) == 0) = false from rfl, show ((2 : Fin 6) == 1) = false from rfl, show ((2
          : Fin 6) == 3) = false from rfl, show ((2 : Fin 6) == 4) = false from rfl, show ((2 : Fin
          6) == 5) = false from rfl,
        show ((3 : Fin 6) == 0) = false from rfl, show ((3 : Fin 6) == 1) = false from rfl, show ((3
          : Fin 6) == 2) = false from rfl, show ((3 : Fin 6) == 4) = false from rfl, show ((3 : Fin
          6) == 5) = false from rfl,
        show ((4 : Fin 6) == 0) = false from rfl, show ((4 : Fin 6) == 1) = false from rfl, show ((4
          : Fin 6) == 2) = false from rfl, show ((4 : Fin 6) == 3) = false from rfl, show ((4 : Fin
          6) == 5) = false from rfl,
        show ((5 : Fin 6) == 0) = false from rfl, show ((5 : Fin 6) == 1) = false from rfl, show ((5
          : Fin 6) == 2) = false from rfl, show ((5 : Fin 6) == 3) = false from rfl, show ((5 : Fin
          6) == 4) = false from rfl,
        Nat.zero_add, Bool.false_eq_true] at hchkR hc0 hc1 hc2 hc3 hc4 hc5
      simp only [hcomm w1 w0, hcomm w2 w0, hcomm w2 w1, hcomm w3 w0, hcomm w3 w1, hcomm w3 w2,
          hcomm w4 w0, hcomm w4 w1, hcomm w4 w2, hcomm w4 w3,
          hcomm w5 w0, hcomm w5 w1, hcomm w5 w2, hcomm w5 w3, hcomm w5 w4] at hc1 hc2 hc3 hc4 hc5
            hchkR
      rw [hu0, hu1, hu2, hu3, hu4, hu5] at hsplit hrem ⊢
      rw [show snVal (SN.pos a0) = (a0 : ℝ) / (pS48N : ℝ) from rfl] at hsplit
      have hreassoc :
          (snVal (getCoefS6 p 1 0 0 0 0 0) * ((w0 : ℝ) / (pS48N : ℝ) * z0) +
           snVal (getCoefS6 p 0 1 0 0 0 0) * ((w1 : ℝ) / (pS48N : ℝ) * z1) +
           snVal (getCoefS6 p 0 0 1 0 0 0) * ((w2 : ℝ) / (pS48N : ℝ) * z2) +
           snVal (getCoefS6 p 0 0 0 1 0 0) * ((w3 : ℝ) / (pS48N : ℝ) * z3) +
           snVal (getCoefS6 p 0 0 0 0 1 0) * ((w4 : ℝ) / (pS48N : ℝ) * z4) +
           snVal (getCoefS6 p 0 0 0 0 0 1) * ((w5 : ℝ) / (pS48N : ℝ) * z5)) +
          (snVal (getCoefS6 p 2 0 0 0 0 0) * ((w0 : ℝ) / (pS48N : ℝ) * z0) ^ 2 +
           snVal (getCoefS6 p 0 2 0 0 0 0) * ((w1 : ℝ) / (pS48N : ℝ) * z1) ^ 2 +
           snVal (getCoefS6 p 0 0 2 0 0 0) * ((w2 : ℝ) / (pS48N : ℝ) * z2) ^ 2 +
           snVal (getCoefS6 p 0 0 0 2 0 0) * ((w3 : ℝ) / (pS48N : ℝ) * z3) ^ 2 +
           snVal (getCoefS6 p 0 0 0 0 2 0) * ((w4 : ℝ) / (pS48N : ℝ) * z4) ^ 2 +
           snVal (getCoefS6 p 0 0 0 0 0 2) * ((w5 : ℝ) / (pS48N : ℝ) * z5) ^ 2) +
          (snVal (getCoefS6 p 1 1 0 0 0 0) * ((w0 : ℝ) / (pS48N : ℝ) * z0 * ((w1 : ℝ) / (pS48N : ℝ)
            * z1)) +
           snVal (getCoefS6 p 1 0 1 0 0 0) * ((w0 : ℝ) / (pS48N : ℝ) * z0 * ((w2 : ℝ) / (pS48N : ℝ)
             * z2)) +
           snVal (getCoefS6 p 1 0 0 1 0 0) * ((w0 : ℝ) / (pS48N : ℝ) * z0 * ((w3 : ℝ) / (pS48N : ℝ)
             * z3)) +
           snVal (getCoefS6 p 1 0 0 0 1 0) * ((w0 : ℝ) / (pS48N : ℝ) * z0 * ((w4 : ℝ) / (pS48N : ℝ)
             * z4)) +
           snVal (getCoefS6 p 1 0 0 0 0 1) * ((w0 : ℝ) / (pS48N : ℝ) * z0 * ((w5 : ℝ) / (pS48N : ℝ)
             * z5)) +
           snVal (getCoefS6 p 0 1 1 0 0 0) * ((w1 : ℝ) / (pS48N : ℝ) * z1 * ((w2 : ℝ) / (pS48N : ℝ)
             * z2)) +
           snVal (getCoefS6 p 0 1 0 1 0 0) * ((w1 : ℝ) / (pS48N : ℝ) * z1 * ((w3 : ℝ) / (pS48N : ℝ)
             * z3)) +
           snVal (getCoefS6 p 0 1 0 0 1 0) * ((w1 : ℝ) / (pS48N : ℝ) * z1 * ((w4 : ℝ) / (pS48N : ℝ)
             * z4)) +
           snVal (getCoefS6 p 0 1 0 0 0 1) * ((w1 : ℝ) / (pS48N : ℝ) * z1 * ((w5 : ℝ) / (pS48N : ℝ)
             * z5)) +
           snVal (getCoefS6 p 0 0 1 1 0 0) * ((w2 : ℝ) / (pS48N : ℝ) * z2 * ((w3 : ℝ) / (pS48N : ℝ)
             * z3)) +
           snVal (getCoefS6 p 0 0 1 0 1 0) * ((w2 : ℝ) / (pS48N : ℝ) * z2 * ((w4 : ℝ) / (pS48N : ℝ)
             * z4)) +
           snVal (getCoefS6 p 0 0 1 0 0 1) * ((w2 : ℝ) / (pS48N : ℝ) * z2 * ((w5 : ℝ) / (pS48N : ℝ)
             * z5)) +
           snVal (getCoefS6 p 0 0 0 1 1 0) * ((w3 : ℝ) / (pS48N : ℝ) * z3 * ((w4 : ℝ) / (pS48N : ℝ)
             * z4)) +
           snVal (getCoefS6 p 0 0 0 1 0 1) * ((w3 : ℝ) / (pS48N : ℝ) * z3 * ((w5 : ℝ) / (pS48N : ℝ)
             * z5)) +
           snVal (getCoefS6 p 0 0 0 0 1 1) * ((w4 : ℝ) / (pS48N : ℝ) * z4 * ((w5 : ℝ) / (pS48N : ℝ)
             * z5))) =
          (snVal (getCoefS6 p 1 0 0 0 0 0) * ((w0 : ℝ) / (pS48N : ℝ)) * z0 +
           snVal (getCoefS6 p 0 1 0 0 0 0) * ((w1 : ℝ) / (pS48N : ℝ)) * z1 +
           snVal (getCoefS6 p 0 0 1 0 0 0) * ((w2 : ℝ) / (pS48N : ℝ)) * z2 +
           snVal (getCoefS6 p 0 0 0 1 0 0) * ((w3 : ℝ) / (pS48N : ℝ)) * z3 +
           snVal (getCoefS6 p 0 0 0 0 1 0) * ((w4 : ℝ) / (pS48N : ℝ)) * z4 +
           snVal (getCoefS6 p 0 0 0 0 0 1) * ((w5 : ℝ) / (pS48N : ℝ)) * z5) +
          (snVal (getCoefS6 p 2 0 0 0 0 0) * ((w0 : ℝ) / (pS48N : ℝ)) ^ 2 * z0 ^ 2 +
           snVal (getCoefS6 p 0 2 0 0 0 0) * ((w1 : ℝ) / (pS48N : ℝ)) ^ 2 * z1 ^ 2 +
           snVal (getCoefS6 p 0 0 2 0 0 0) * ((w2 : ℝ) / (pS48N : ℝ)) ^ 2 * z2 ^ 2 +
           snVal (getCoefS6 p 0 0 0 2 0 0) * ((w3 : ℝ) / (pS48N : ℝ)) ^ 2 * z3 ^ 2 +
           snVal (getCoefS6 p 0 0 0 0 2 0) * ((w4 : ℝ) / (pS48N : ℝ)) ^ 2 * z4 ^ 2 +
           snVal (getCoefS6 p 0 0 0 0 0 2) * ((w5 : ℝ) / (pS48N : ℝ)) ^ 2 * z5 ^ 2) +
          (snVal (getCoefS6 p 1 1 0 0 0 0) * (((w0 : ℝ) / (pS48N : ℝ)) * ((w1 : ℝ) / (pS48N : ℝ))) *
            (z0 * z1) +
           snVal (getCoefS6 p 1 0 1 0 0 0) * (((w0 : ℝ) / (pS48N : ℝ)) * ((w2 : ℝ) / (pS48N : ℝ))) *
             (z0 * z2) +
           snVal (getCoefS6 p 1 0 0 1 0 0) * (((w0 : ℝ) / (pS48N : ℝ)) * ((w3 : ℝ) / (pS48N : ℝ))) *
             (z0 * z3) +
           snVal (getCoefS6 p 1 0 0 0 1 0) * (((w0 : ℝ) / (pS48N : ℝ)) * ((w4 : ℝ) / (pS48N : ℝ))) *
             (z0 * z4) +
           snVal (getCoefS6 p 1 0 0 0 0 1) * (((w0 : ℝ) / (pS48N : ℝ)) * ((w5 : ℝ) / (pS48N : ℝ))) *
             (z0 * z5) +
           snVal (getCoefS6 p 0 1 1 0 0 0) * (((w1 : ℝ) / (pS48N : ℝ)) * ((w2 : ℝ) / (pS48N : ℝ))) *
             (z1 * z2) +
           snVal (getCoefS6 p 0 1 0 1 0 0) * (((w1 : ℝ) / (pS48N : ℝ)) * ((w3 : ℝ) / (pS48N : ℝ))) *
             (z1 * z3) +
           snVal (getCoefS6 p 0 1 0 0 1 0) * (((w1 : ℝ) / (pS48N : ℝ)) * ((w4 : ℝ) / (pS48N : ℝ))) *
             (z1 * z4) +
           snVal (getCoefS6 p 0 1 0 0 0 1) * (((w1 : ℝ) / (pS48N : ℝ)) * ((w5 : ℝ) / (pS48N : ℝ))) *
             (z1 * z5) +
           snVal (getCoefS6 p 0 0 1 1 0 0) * (((w2 : ℝ) / (pS48N : ℝ)) * ((w3 : ℝ) / (pS48N : ℝ))) *
             (z2 * z3) +
           snVal (getCoefS6 p 0 0 1 0 1 0) * (((w2 : ℝ) / (pS48N : ℝ)) * ((w4 : ℝ) / (pS48N : ℝ))) *
             (z2 * z4) +
           snVal (getCoefS6 p 0 0 1 0 0 1) * (((w2 : ℝ) / (pS48N : ℝ)) * ((w5 : ℝ) / (pS48N : ℝ))) *
             (z2 * z5) +
           snVal (getCoefS6 p 0 0 0 1 1 0) * (((w3 : ℝ) / (pS48N : ℝ)) * ((w4 : ℝ) / (pS48N : ℝ))) *
             (z3 * z4) +
           snVal (getCoefS6 p 0 0 0 1 0 1) * (((w3 : ℝ) / (pS48N : ℝ)) * ((w5 : ℝ) / (pS48N : ℝ))) *
             (z3 * z5) +
           snVal (getCoefS6 p 0 0 0 0 1 1) * (((w4 : ℝ) / (pS48N : ℝ)) * ((w5 : ℝ) / (pS48N : ℝ))) *
             (z4 * z5)) := by ring
      push_cast at hchkR hc0 hc1 hc2 hc3 hc4 hc5
      simp only [add_div, sub_div, neg_div] at hchkR hc0 hc1 hc2 hc3 hc4 hc5 hrem
      have hmul_z : ∀ (q s0 s1 s2 s3 s4 z2 : ℝ),
          (2 * q / (pS48N : ℝ) / 2 - (s0 + s1 + s2 + s3 + s4)) * z2 =
            q / (pS48N : ℝ) * z2 - s0 * z2 - s1 * z2 - s2 * z2 - s3 * z2 - s4 * z2 := fun _ _ _ _ _
              _ _ => by ring
      rw [hmul_z] at hc0 hc1 hc2 hc3 hc4 hc5
      linarith [hreassoc]

end Kepler.Nli.Engines.FermatPoly
