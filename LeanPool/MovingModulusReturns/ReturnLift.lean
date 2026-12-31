/-
Copyright (c) 2026 Ran Baixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ran Baixin
-/
module

public import LeanPool.MovingModulusReturns.ReturnBoundary
public import LeanPool.MovingModulusReturns.ReturnShoot

public section

/-!
# Integer interpolation with two successive boundary estimates

Interpolate between two endpoint hits. A first bound traps the slope
numerators between zero and the denominator. A second bound controls the
scaled error and identifies the slope at every grid hit in the interval.
-/
namespace ReturnWindow
open CarryBridge

theorem fibPos {n : Nat} (hn : 1 ≤ n) : 0 < F n := by
  cases n with
  | zero => omega
  | succ k =>
    clear hn
    induction k with
    | zero => decide
    | succ k ih =>
      rw [fstep k]
      have hk : 0 ≤ F k := by unfold F; omega
      omega

theorem errRec {s t D : Int} {z : Int → Int} (s2 : 2 ≤ s)
    (r : Rec s t z (carry D)) :
    Rec s t (err D z) (fun i => 2*z i + z (i+1)) := by
  intro i hi ht
  have step := r i hi ht
  have e : D * (seq i + seq (i+1) - seq (i+2)) =
      (i+2) * (z i + z (i+1) - z (i+2)) := by
    rw [seqRec i (by omega), step, Int.mul_left_comm]
    rfl
  unfold err
  simp only [Int.mul_add, Int.mul_sub, Int.add_mul, Int.one_mul] at e ⊢
  omega

private theorem bitBd {i : Int} (hi : 2 ≤ i) :
    0 ≤ bit (i+2) ∧ bit (i+2) ≤ 1 := by
  have h := seqRec i (by omega)
  have a := seqBounds i hi
  have b := seqBounds (i+1) (by omega)
  have c := seqBounds (i+2) (by omega)
  constructor
  · apply Classical.byContradiction
    intro hn
    have v := Int.mul_nonneg (show 0 ≤ i+2 by omega)
      (show 0 ≤ -1-bit (i+2) by omega)
    rw [Int.mul_sub, Int.mul_neg, Int.mul_one] at v
    omega
  · apply Classical.byContradiction
    intro hn
    have v := Int.mul_nonneg (show 0 ≤ i+2 by omega)
      (show 0 ≤ bit (i+2)-2 by omega)
    rw [Int.mul_sub] at v
    omega

private theorem nearScale {q K W i r : Int} (wp : 0 < W)
    (hit : -(q*K) ≤ q*seq i - i*r ∧ q*seq i - i*r ≤ q*K) :
    -(K*(q*W)) ≤ q*W*seq i-i*(r*W) ∧
    q*W*seq i-i*(r*W) ≤ K*(q*W) := by
  have h₀ := Int.mul_le_mul_of_nonneg_right hit.1 (Int.le_of_lt wp)
  have h₁ := Int.mul_le_mul_of_nonneg_right hit.2 (Int.le_of_lt wp)
  rw [Int.neg_mul, Int.sub_mul] at h₀
  rw [Int.sub_mul] at h₁
  rw [Int.mul_left_comm K, ← Int.mul_assoc q K W,
      Int.mul_assoc q W (seq i), Int.mul_comm W (seq i),
      ← Int.mul_assoc q (seq i) W, ← Int.mul_assoc i r W]
  exact ⟨h₀,h₁⟩

private theorem trap {s t D K : Int} {z : Int → Int}
    (s2 : 2 ≤ s) (dp : 0 < D) (kn : 0 ≤ K)
    (late : (3*K+45)*D < s)
    (rough : Bounded s t ((2*K+45)*D) (err D z)) : Band s t D z := by
  intro i si it
  have h := rough i si it
  unfold err at h
  have kb := Int.mul_nonneg kn (Int.le_of_lt dp)
  have a := seqBounds i (by omega)
  have b := Int.mul_nonneg (Int.le_of_lt dp) a.1
  have c := Int.mul_nonneg (show 0 ≤ i-seq i by omega) (Int.le_of_lt dp)
  rw [Int.sub_mul, Int.mul_comm (seq i)] at c
  simp only [Int.add_mul, Int.mul_assoc] at h late
  constructor
  · by_cases hn : z i < 0
    · have d := Int.mul_nonneg (show 0 ≤ i by omega) (show 0 ≤ -1-z i by omega)
      rw [Int.mul_sub, Int.mul_neg, Int.mul_one] at d
      omega
    · omega
  · by_cases hn : D < z i
    · have d := Int.mul_nonneg (show 0 ≤ i by omega) (show 0 ≤ z i-D-1 by omega)
      rw [Int.mul_sub, Int.mul_sub, Int.mul_one] at d
      omega
    · omega

private theorem onGrid {s t W q K : Int} {z : Int → Int}
    (s2 : 2 ≤ s) (wp : 0 < W) (qp : 0 < q)
    (late : (3*K+45)*(q*W) < s)
    (bd : Bounded s t ((2*K+9)*(q*W)) (err (q*W) z)) :
    Grid s t (q*W) q K z := by
  intro i si it hi
  obtain ⟨r,_,_,hit⟩ := hi
  have v := nearScale wp hit
  have u := bd i si it
  unfold err at u
  have dp := Int.mul_pos qp wp
  rw [Int.add_mul, Int.mul_assoc 3 K] at late
  simp only [Int.add_mul, Int.mul_assoc 2 K] at u
  have eq : z i = r*W := by
    by_cases h : z i < r*W
    · have a := Int.mul_nonneg (show 0 ≤ i by omega) (show 0 ≤ r*W-z i-1 by omega)
      rw [Int.mul_sub, Int.mul_sub, Int.mul_one] at a
      omega
    by_cases h' : r*W < z i
    · have a := Int.mul_nonneg (show 0 ≤ i by omega) (show 0 ≤ z i-r*W-1 by omega)
      rw [Int.mul_sub, Int.mul_sub, Int.mul_one] at a
      omega
    omega
  refine ⟨r, ?_⟩
  rw [eq, Int.mul_comm r W, Int.mul_assoc]

private theorem errBd {s t D K L : Int} {z : Int → Int}
    (s2 : 2 ≤ s) (st : s < t) (dp : 0 < D)
    (kn : 0 ≤ K) (ln : 0 ≤ L)
    (l : -(K*D) ≤ err D z s ∧ err D z s ≤ K*D)
    (u : -(K*D) ≤ err D z t ∧ err D z t ≤ K*D)
    (recZ : Rec s t z (carry D))
    (bd : Bounded s t L z) :
    Bounded s t (2*(K*D)+3*(3*L)) (err D z) := by
  apply boundary st (Int.mul_nonneg kn (Int.le_of_lt dp)) (by omega) l u
    (errRec s2 recZ)
  intro i a b
  have x := bd i a (by omega)
  have y := bd (i+1) (by omega) (by omega)
  omega

theorem liftFrame {s t q K : Int} (s2 : 2 ≤ s) (st : s < t)
    (qp : 0 < q) (kn : 0 ≤ K)
    (late : (3*K+45)*(q*F (t-s).toNat) < s)
    (a : Near q K s) (b : Near q K t) :
    ∃ z, Frame s t (q*F (t-s).toNat) q K z := by
  let W := F (t-s).toNat
  have wp : 0 < W := fibPos (by omega)
  have dp := Int.mul_pos qp wp
  obtain ⟨r,r0,r1,a⟩ := a
  obtain ⟨v,v0,v1,b⟩ := b
  obtain ⟨z,h,l,u⟩ := shoot (q:=q) (r:=r) (u:=v) st
  change z s = r*W at l
  change z t = v*W at u
  change Rec s t z (carry (q*W)) at h
  have left : -(K*(q*W)) ≤ err (q*W) z s ∧ err (q*W) z s ≤ K*(q*W) := by
    unfold err
    rw [l]
    exact nearScale wp a
  have right : -(K*(q*W)) ≤ err (q*W) z t ∧ err (q*W) z t ≤ K*(q*W) := by
    unfold err
    rw [u]
    exact nearScale wp b
  have rough : Bounded s t (5*(q*W)) z := by
    rw [show 5*(q*W)=2*(q*W)+3*(q*W) by omega]
    refine boundary st (Int.le_of_lt dp) (Int.le_of_lt dp) ?_ ?_ h ?_
    · rw [l]
      have w := Int.mul_nonneg r0 (Int.le_of_lt wp)
      have k := Int.mul_le_mul_of_nonneg_right r1 (Int.le_of_lt wp)
      omega
    · rw [u]
      have w := Int.mul_nonneg v0 (Int.le_of_lt wp)
      have k := Int.mul_le_mul_of_nonneg_right v1 (Int.le_of_lt wp)
      omega
    · intro i si it
      have e := bitBd (i:=i) (by omega)
      unfold carry
      have p := Int.mul_nonneg (Int.le_of_lt dp) e.1
      have w := Int.mul_le_mul_of_nonneg_left e.2 (Int.le_of_lt dp)
      rw [Int.mul_one] at w
      omega
  have rb := errBd s2 st dp kn (show 0 ≤ 5*(q*W) by omega) left right h rough
  have band : Band s t (q*W) z := by
    refine trap s2 dp kn late ?_
    rw [Int.add_mul, Int.mul_assoc 2 K]
    intro i hi ht
    have k := rb i hi ht
    omega
  have small : Bounded s t ((2*K+9)*(q*W)) (err (q*W) z) := by
    have bd : Bounded s t (q*W) z := by
      intro i hi ht
      have e := band i hi ht
      omega
    have sb := errBd s2 st dp kn (Int.le_of_lt dp) left right h bd
    rw [Int.add_mul, Int.mul_assoc 2 K]
    intro i hi ht
    have k := sb i hi ht
    omega
  exact ⟨z, s2,st,dp,qp,kn,h,band,small,onGrid s2 wp qp late small⟩

end ReturnWindow
