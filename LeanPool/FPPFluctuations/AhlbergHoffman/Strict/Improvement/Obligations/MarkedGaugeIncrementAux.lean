/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.MarkedGaugeIncrementAuxGeometry

/-! # Reduction to transverse comparisons and summation along a nominal segment. -/

@[expose] public section

open MeasureTheory
open scoped NNReal ENNReal

namespace AhlbergHoffman.Strict.Improvement.MarkedGaugeIncrementAux

variable {P : Measure Config} [IsProbabilityMeasure P] {μ : PlaneNorm} {f : FlatFace μ}
  {g : RoadGeometry f} {n : ℕ+} {Λ : Type}

theorem transverse_either (π : RoadPair P g n) (B : ℝ≥0∞)
    (hTr : ∀ {L : Type} (a b : RoadCopy L) (i j : ℤ),
      a.isB = false → b.isB = true → a.label ≠ b.label →
      ‖abCoord g (copyNominal g n b j - copyNominal g n a i)‖ ≤ 4 →
      distance π a b i j ≤ B)
    (a b : RoadCopy Λ) (i j : ℤ) (ht : a.isB ≠ b.isB) (hl : a.label ≠ b.label)
    (hn : ‖abCoord g (copyNominal g n b j - copyNominal g n a i)‖ ≤ 4) :
    distance π a b i j ≤ B := by
  cases ha : a.isB <;> cases hb : b.isB
  · exact False.elim (ht (ha.trans hb.symm))
  · exact hTr a b i j ha hb hl hn
  · rw [distance_symm]
    exact hTr b a j i hb ha (Ne.symm hl) ((nominal_symm g _ _).trans_le hn)
  · exact False.elim (ht (ha.trans hb.symm))

theorem nearby (π : RoadPair P g n) (hn : 8 * latticeConstant g ≤ (n : ℝ)) (B : ℝ≥0∞)
    (hTr : ∀ {L : Type} (a b : RoadCopy L) (i j : ℤ),
      a.isB = false → b.isB = true → a.label ≠ b.label →
      ‖abCoord g (copyNominal g n b j - copyNominal g n a i)‖ ≤ 4 →
      distance π a b i j ≤ B)
    (c d : RoadCopy Λ) (i j : ℤ)
    (hnear : ‖abCoord g (copyNominal g n d j - copyNominal g n c i)‖ ≤ 2) :
    distance π c d i j ≤ 3 * B := by
  let a : RoadCopy (Sum Λ Bool) := relabel Sum.inl c
  let b : RoadCopy (Sum Λ Bool) := relabel Sum.inl d
  let u := rounded g n (!c.isB) (Sum.inr false : Sum Λ Bool) (copyNominal g n c i)
  let v := rounded g n c.isB (Sum.inr true : Sum Λ Bool) (copyNominal g n d j)
  have hau : ‖abCoord g (copyNominal g n u 0 - copyNominal g n a i)‖ ≤ 1 / 2 :=
    rounded_near g n hn _ _ _
  have hbv : ‖abCoord g (copyNominal g n v 0 - copyNominal g n b j)‖ ≤ 1 / 2 :=
    rounded_near g n hn _ _ _
  have hab : ‖abCoord g (copyNominal g n b j - copyNominal g n a i)‖ ≤ 2 := hnear
  have hub : ‖abCoord g (copyNominal g n b j - copyNominal g n u 0)‖ ≤ 4 := by
    have ht := nominal_triangle g (copyNominal g n u 0) (copyNominal g n a i) (copyNominal g n b j)
    rw [nominal_symm g (copyNominal g n u 0) (copyNominal g n a i)] at ht
    linarith only [ht, hau, hab]
  have huv : ‖abCoord g (copyNominal g n v 0 - copyNominal g n u 0)‖ ≤ 4 := by
    have ht1 := nominal_triangle g (copyNominal g n u 0) (copyNominal g n a i) (copyNominal g n b j)
    rw [nominal_symm g (copyNominal g n u 0) (copyNominal g n a i)] at ht1
    have ht2 := nominal_triangle g (copyNominal g n u 0) (copyNominal g n b j) (copyNominal g n v 0)
    linarith only [ht1, ht2, hau, hab, hbv]
  have h1 : distance π a u i 0 ≤ B := transverse_either π B hTr a u i 0
    (by cases hc : c.isB <;> simp [a, u, relabel, rounded, hc])
    (by simp [a, u, relabel, rounded]) (by simpa only [Int.cast_zero] using hau.trans (by norm_num
      : (1 / 2 : ℝ) ≤ 4))
  have he : distance π a b i j = distance π c d i j :=
    distance_relabel π Sum.inl Sum.inl_injective c d i j
  rw [← he]
  by_cases hcd : c.isB = d.isB
  · have h2 : distance π u b 0 j ≤ B := transverse_either π B hTr u b 0 j
      (by cases hc : c.isB <;> simp [u, b, rounded, relabel, ← hcd, hc])
      (by simp [u, b, rounded, relabel]) (by simpa only [Int.cast_zero] using hub)
    calc
      _ ≤ distance π a u i 0 + distance π u b 0 j := distance_triangle π a u b i 0 j
      _ ≤ B + B := add_le_add h1 h2
      _ ≤ 3 * B := by
        rw [show (3 : ℝ≥0∞) = 1 + 1 + 1 by norm_num, add_mul, add_mul, one_mul]
        exact le_self_add
  · have h2 : distance π u v 0 0 ≤ B := transverse_either π B hTr u v 0 0
      (by cases hc : c.isB <;> simp [u, v, rounded, hc])
      (by simp [u, v, rounded]) (by simpa only [Int.cast_zero] using huv)
    have h3 : distance π v b 0 j ≤ B := transverse_either π B hTr v b 0 j hcd
      (by simp [v, b, rounded, relabel]) (by
        rw [nominal_symm]
        simpa only [Int.cast_zero] using hbv.trans (by norm_num : (1 / 2 : ℝ) ≤ 4))
    calc
      _ ≤ distance π a u i 0 + distance π u b 0 j := distance_triangle π a u b i 0 j
      _ ≤ distance π a u i 0 + (distance π u v 0 0 + distance π v b 0 j) :=
        add_le_add le_rfl (distance_triangle π u v b 0 0 j)
      _ ≤ B + (B + B) := add_le_add h1 (add_le_add h2 h3)
      _ = 3 * B := by rw [show (3 : ℝ≥0∞) = 1 + 1 + 1 by norm_num, add_mul, add_mul, one_mul,
        add_assoc]

theorem chain (π : RoadPair P g n) (B : ℝ≥0∞)
    (hnear : ∀ (a b : RoadCopy Λ) (i j : ℤ),
      ‖abCoord g (copyNominal g n b j - copyNominal g n a i)‖ ≤ 2 → distance π a b i j ≤ B)
    (hn : 8 * latticeConstant g ≤ (n : ℝ)) (K : ℕ) (hK : 0 < K)
    (c d : RoadCopy Λ) (i j : ℤ)
    (hcd : ‖abCoord g (copyNominal g n d j - copyNominal g n c i)‖ ≤ K) :
    distance π c d i j ≤ (K + 2 : ℕ) * B := by
  let x := copyNominal g n c i
  let y := copyNominal g n d j
  let q : ℕ → RoadCopy Λ := fun k => rounded g n false c.label (segment K x y k)
  have hround (k : ℕ) : ‖abCoord g (copyNominal g n (q k) 0 - segment K x y k)‖ ≤ 1 / 2 :=
    rounded_near g n hn _ _ _
  have hstart : distance π c (q 0) i 0 ≤ B := by
    apply hnear
    have h := hround 0
    rw [segment_start] at h
    dsimp only [x, y] at h
    simp only [Int.cast_zero]
    linarith only [h]
  have hstep (k : ℕ) : distance π (q k) (q (k + 1)) 0 0 ≤ B := by
    apply hnear
    have h1 :=
      nominal_triangle g (copyNominal g n (q k) 0) (segment K x y k) (segment K x y (k + 1))
    rw [nominal_symm g (copyNominal g n (q k) 0) (segment K x y k)] at h1
    have h2 := nominal_triangle g (copyNominal g n (q k) 0) (segment K x y (k + 1)) (copyNominal g
      n (q (k + 1)) 0)
    have hs := segment_step g K hK x y hcd k
    simp only [Int.cast_zero]
    linarith only [h1, h2, hs, hround k, hround (k + 1)]
  have hbound (k : ℕ) : distance π c (q k) i 0 ≤ (k + 1 : ℕ) * B := by
    induction k with
    | zero => simpa only [Nat.zero_add, Nat.cast_one, one_mul] using hstart
    | succ k ih =>
      calc
        _ ≤ distance π c (q k) i 0 + distance π (q k) (q (k + 1)) 0 0 :=
          distance_triangle π c (q k) (q (k + 1)) i 0 0
        _ ≤ (k + 1 : ℕ) * B + B := add_le_add ih (hstep k)
        _ = _ := by simp only [Nat.cast_add, Nat.cast_one, add_mul, one_mul]
  have hend : distance π (q K) d 0 j ≤ B := by
    apply hnear
    rw [nominal_symm]
    have h := hround K
    rw [segment_end K hK] at h
    dsimp only [x, y] at h
    simp only [Int.cast_zero]
    linarith only [h]
  calc
    _ ≤ distance π c (q K) i 0 + distance π (q K) d 0 j := distance_triangle π c (q K) d i 0 j
    _ ≤ (K + 1 : ℕ) * B + B := add_le_add (hbound K) hend
    _ = _ := by simp only [Nat.cast_add, Nat.cast_one, Nat.cast_ofNat, add_mul, one_mul]; ring

end AhlbergHoffman.Strict.Improvement.MarkedGaugeIncrementAux
