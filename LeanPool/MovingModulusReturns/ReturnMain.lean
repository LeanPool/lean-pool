/-
Copyright (c) 2026 Ran Baixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ran Baixin
-/
module

public import LeanPool.MovingModulusReturns.ReturnLiftRefined
public import LeanPool.MovingModulusReturns.ReturnCompress
public import LeanPool.MovingModulusReturns.ReturnPeriod
public import LeanPool.MovingModulusReturns.ReturnInterior
public import LeanPool.MovingModulusReturns.ReturnSeam
public import LeanPool.MovingModulusReturns.ReturnClose
public import LeanPool.MovingModulusReturns.ReturnCount

public section

/-!
# Uniform upper bounds on visits near a rational grid

A sorted list of distinct hits may start anywhere and may omit some hits.
The estimates therefore apply to the entire hit set and to every subset.
The width of a window is the difference between its endpoint indices.
A window of width w contains w+1 indices.
-/
namespace ReturnWindow
open CarryBridge

private theorem residueEq {D a b : Int} (ha : 0 ≤ a ∧ a < D)
    (hb : 0 ≤ b ∧ b < D) (same : D ∣ a-b) : a = b := by
  obtain ⟨k, hk⟩ := same
  by_cases h : k = 0
  · rw [h, Int.mul_zero] at hk
    omega
  by_cases pos : 0 < k
  · have z := Int.mul_nonneg (show 0 ≤ D by omega) (show 0 ≤ k-1 by omega)
    rw [Int.mul_sub,Int.mul_one] at z
    omega
  · have z := Int.mul_nonneg (show 0 ≤ D by omega) (show 0 ≤ -1-k by omega)
    rw [Int.mul_sub,Int.mul_neg,Int.mul_one] at z
    omega

theorem widthBound {s t q K : Int} {h g : Nat} {z : Int → Int}
    (fr : Frame s t (q*F h) q K z) (hp : 1 ≤ h)
    (big : 2*q*(2*K+9) < (2:Int)^g) :
    t-s < (4*q*q+2)*(h:Int)+8*(g:Int)-1 := by
  have qp := fr.qpos
  have kn := fr.kn
  have s2 := fr.s2
  have rpow : 2*K+9 < (2:Int)^g := by
    have a := Int.mul_nonneg (show 0 ≤ 2*q-1 by omega) (show 0 ≤ 2*K+9 by omega)
    rw [Int.sub_mul, Int.one_mul] at a
    omega
  let a := s+2*(g:Int)
  let b := t-2*(g:Int)
  have a0 : s ≤ a := by unfold a; omega
  have b0 : b ≤ t := by unfold b; omega
  have band : ∀ i, a ≤ i → i ≤ b → 0 ≤ z i ∧ z i < q*F h := by
    intro i li ri
    exact ⟨(fr.band i (by omega) (by omega)).1,interiorTight fr rpow i li ri⟩
  obtain ⟨p,pp,cap,md⟩ := modPeriod fr hp
  have per : ∀ i, a ≤ i → i+p ≤ b → z (i+p) = z i := by
    intro i li ri
    exact residueEq (band (i+p) (by omega) ri) (band i li (by omega))
      (md i (by omega) (by omega))
  have recZ : Rec a b z (carry (q*F h)) := fun i li ri =>
    fr.recZ i (by omega) (by omega)
  have small : Bounded a b ((2*K+9)*(q*F h)) (err (q*F h) z) :=
    fun i li ri => fr.small i (by omega) (by omega)
  have order : 4*(h:Int)*q*q = 4*q*q*(h:Int) := by
    rw [Int.mul_assoc 4 (h:Int) q, Int.mul_comm (h:Int) q,
      ← Int.mul_assoc 4 q (h:Int), Int.mul_assoc (4*q) (h:Int) q,
      Int.mul_comm (h:Int) q, ← Int.mul_assoc (4*q) q (h:Int)]
  rw [order] at cap
  rw [Int.add_mul]
  apply Classical.byContradiction
  intro hbad
  have len : 2*((h:Int)+2*(g:Int)) ≤ b-a+1-p := by
    unfold a b
    omega
  exact close (s:=a) (t:=b) (by omega) fr.pos (by omega) (by omega)
    recZ band per (seamCore (by omega) qp kn recZ small hp big (by omega) per len)

private theorem fibMono {a b : Nat} (h : a ≤ b) : F a ≤ F b := by
  induction b with
  | zero =>
    have e : a = 0 := by omega
    simp [e]
  | succ b ih =>
    by_cases hh : a = b+1
    · simp [hh]
    apply Int.le_trans (ih (by omega))
    cases b with
    | zero => decide
    | succ k =>
      rw [fstep k]
      have he : 0 ≤ F k := by unfold F; omega
      omega

/-- The bound `4 * q^2 + 1 + 8 * g` on the number of hits in a sufficiently late window. -/
@[expose] def cap (q : Int) (g : Nat) : Nat := (4*q*q+1).toNat+8*g

/-- The inclusive starting threshold `(2 * K + 5) * q * F w` for a window of `w + 1` indices. -/
@[expose] def cutoff (w : Nat) (q K : Int) : Nat := ((2*K+5)*(q*F w)).toNat

/-- Any interval of width w far enough from the origin has at most
4q²+1+8g hits. The cap is independent of w. -/
theorem localCount {s q K : Int} {w g : Nat} {xs : List Int}
    (qp : 0 < q) (kn : 0 ≤ K) (big : 2*q*(2*K+9) < (2:Int)^g)
    (late : (cutoff w q K : Int) ≤ s)
    (hits : HitList s (s+(w:Int)) q K xs) :
    xs.length ≤ cap q g := by
  have nn := Int.mul_nonneg (show 0 ≤ 4*q by omega) (Int.le_of_lt qp)
  unfold cap
  by_cases two : 2 ≤ xs.length
  · obtain ⟨a,b,u,h,sa,ab,bt,au,hp,hu,ha,hb,h1,h2,ct⟩ := many hits two
    unfold cutoff at late
    have size := fibMono (a:=(b-a).toNat) (b:=w) (by omega)
    have mono := Int.mul_le_mul_of_nonneg_left
      (Int.mul_le_mul_of_nonneg_left size (Int.le_of_lt qp))
      (show 0 ≤ 2*K+5 by omega)
    have f1 : 1 ≤ q*F (b-a).toNat := by
      have ff := Int.mul_pos qp (fibPos (n:=(b-a).toNat) (by omega))
      omega
    have five := Int.mul_le_mul_of_nonneg_left f1 (show 0 ≤ 2*K+5 by omega)
    rw [Int.mul_one] at five
    obtain ⟨z,fr⟩ := liftRefined (by omega) ab qp kn (by omega) ha hb
    obtain ⟨y,small⟩ := compress fr hp au hu h1 h2
    have bound := widthBound small hp big
    apply Classical.byContradiction
    intro tooMany
    have move := Int.mul_le_mul_of_nonneg_right
      (show 4*q*q+1+8*(g:Int) ≤ (xs.length:Int)-1 by omega)
      (show 0 ≤ (h:Int) by omega)
    rw [Int.add_mul, Int.add_mul, Int.one_mul] at move
    rw [Int.add_mul, Int.two_mul] at bound
    have one : 1 ≤ g := by
      apply Classical.byContradiction
      intro h0
      have h1 : g = 0 := by omega
      rw [h1, Int.pow_zero] at big
      have v := Int.mul_le_mul_of_nonneg_left (show 9 ≤ 2*K+9 by omega)
        (show 0 ≤ 2*q by omega)
      omega
    have aux := Int.mul_nonneg (show 0 ≤ 8*(g:Int)-1 by omega)
      (show 0 ≤ (h:Int)-1 by omega)
    rw [Int.mul_sub, Int.mul_one, Int.sub_mul, Int.one_mul] at aux
    omega
  · omega

/-- Uniform in the position of the interval, also when X is zero. -/
theorem uniformCount {s q K : Int} {X g : Nat} {xs : List Int}
    (qp : 0 < q) (kn : 0 ≤ K) (big : 2*q*(2*K+9) < (2:Int)^g)
    (start : 0 ≤ s) (hits : HitList s (s+(X:Int)-1) q K xs) (w : Nat) :
    xs.length ≤ cutoff w q K + cap q g * ((X+w)/(w+1)) :=
  blockCount (w:=w) (A:=cutoff w q K) (C:=cap q g)
    (fun _ _ late h => localCount qp kn big late h) start hits

end ReturnWindow
