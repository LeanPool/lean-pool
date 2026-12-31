/-
Copyright (c) 2026 Ran Baixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ran Baixin
-/
module

public import LeanPool.MovingModulusReturns.ReturnDefs

public section

/-!
# Exact change of denominator between two grid hits

First work with q times the whole recurrence modulo D. Two hits h steps
apart imply divisibility at two consecutive indices by multiplying by F h.
The recurrence then transports divisibility in both directions, so the
new numerator is exact at every index of the closed interval.
-/

namespace ReturnWindow
open CarryBridge

private theorem compressFibPos {h : Nat} (hp : 1 ≤ h) : 0 < F h := by
  have pos : ∀ n : Nat, 0 < F (n+1) := by
    intro n
    induction n with
    | zero => decide
    | succ n ih =>
      change 0 < F (n+2)
      rw [fstep]
      have hn : 0 ≤ F n := by unfold F; omega
      omega
  cases h with
  | zero => omega
  | succ n => exact pos n

private theorem twoSteps {P : Nat → Prop} (h0 : P 0) (h1 : P 1)
    (step : ∀ n, P n → P (n+1) → P (n+2)) (n : Nat) : P n := by
  have both : ∀ k, P k ∧ P (k+1) := by
    intro k
    induction k with
    | zero => exact ⟨h0,h1⟩
    | succ k ih => exact ⟨ih.2,step k ih.1 ih.2⟩
  exact (both n).1

private theorem scaledRec {s t D : Int} {z : Int → Int}
    (recZ : Rec s t z (carry D)) (c i : Int) (lo : s ≤ i) (hi : i+2 ≤ t) :
    D ∣ c*z i + c*z (i+1) - c*z (i+2) := by
  rw [← Int.mul_add, ← Int.mul_sub, recZ i lo hi]
  exact Int.dvd_mul_of_dvd_right (Int.dvd_mul_right D (bit (i+2)))

private theorem residueStep {D x y z a b : Int}
    (hx : D ∣ x-a) (hy : D ∣ y-b) (hr : D ∣ x+y-z) :
    D ∣ z-(a+b) := by
  rw [show z-(a+b) = (x-a)+(y-b)-(x+y-z) by omega]
  exact Int.dvd_sub (Int.dvd_add hx hy) hr

/-- At the first hit the initial residue vanishes. Only the coefficient
of the second term remains, even when q and D have a common factor. -/
private theorem hitResidue {s t D q u : Int} {z : Int → Int}
    (recZ : Rec s t z (carry D)) (lo : s ≤ u) (hit : D ∣ q*z u)
    (h : Nat) (hi : u+(h:Int) ≤ t) :
    D ∣ q*z (u+(h:Int)) - F h*(q*z (u+1)) := by
  let P (n : Nat) := u+(n:Int) ≤ t →
    D ∣ q*z (u+(n:Int)) - F n*(q*z (u+1))
  have base : P 0 := by
    intro _
    change D ∣ q*z (u+0) - 0*(q*z (u+1))
    rw [Int.add_zero, Int.zero_mul, Int.sub_zero]
    exact hit
  have baseOne : P 1 := by
    intro _
    change D ∣ q*z (u+1) - 1*(q*z (u+1))
    rw [Int.one_mul, Int.sub_self]
    exact Int.dvd_zero D
  have step : ∀ n, P n → P (n+1) → P (n+2) := by
    intro n prev curr hn
    have a := prev (by omega)
    have b := curr (by omega)
    rw [show u+((n+1:Nat):Int) = u+(n:Int)+1 by omega] at b
    rw [show u+((n+2:Nat):Int) = u+(n:Int)+2 by omega, fstep n, Int.add_mul]
    exact residueStep a b (scaledRec recZ q (u+(n:Int)) (by omega) (by omega))
  exact twoSteps (P := P) base baseOne step h hi

private theorem dvdRemainder {D x y : Int} (a : D ∣ x) (b : D ∣ x-y) :
    D ∣ y := by
  rw [show y = x-(x-y) by omega]
  exact Int.dvd_sub a b

private theorem dvdEarlier {D x y z : Int} (r : D ∣ x+y-z)
    (a : D ∣ y) (b : D ∣ z) : D ∣ x := by
  rw [show x = (x+y-z)+z-y by omega]
  exact Int.dvd_sub (Int.dvd_add r b) a

/-- Propagate a pair in either direction. The last forward pair can
end at t, and the last backward pair can start at s. -/
private theorem extendPair {s t D u : Int} {f : Int → Int}
    (lo : s ≤ u) (hi : u+1 ≤ t)
    (recF : ∀ i, s ≤ i → i+2 ≤ t → D ∣ f i + f (i+1) - f (i+2))
    (a : D ∣ f u) (b : D ∣ f (u+1)) :
    ∀ i, s ≤ i → i ≤ t → D ∣ f i := by
  have forward : ∀ n : Nat, u+(n:Int)+1 ≤ t →
      D ∣ f (u+(n:Int)) ∧ D ∣ f (u+(n:Int)+1) := by
    intro n
    induction n with
    | zero =>
      intro _
      rw [show u+((0:Nat):Int) = u by omega]
      exact ⟨a,b⟩
    | succ n ih =>
      intro hn
      have pair := ih (by omega)
      have r := recF (u+(n:Int)) (by omega) (by omega)
      rw [show u+(n.succ:Int)+1 = u+(n:Int)+2 by omega,
          show u+(n.succ:Int) = u+(n:Int)+1 by omega]
      exact ⟨pair.2,dvdRemainder (Int.dvd_add pair.1 pair.2) r⟩
  have backward : ∀ n : Nat, s ≤ u-(n:Int) →
      D ∣ f (u-(n:Int)) ∧ D ∣ f (u-(n:Int)+1) := by
    intro n
    induction n with
    | zero =>
      intro _
      rw [show u-((0:Nat):Int) = u by omega]
      exact ⟨a,b⟩
    | succ n ih =>
      intro hn
      have pair := ih (by omega)
      have r := recF (u-(n.succ:Int)) hn (by omega)
      have e : u-(n.succ:Int)+1 = u-(n:Int) := by omega
      rw [e, show u-(n.succ:Int)+2 = u-(n:Int)+1 by omega] at r
      rw [e]
      exact ⟨dvdEarlier r pair.1 pair.2,pair.1⟩
  intro i li ri
  by_cases left : i ≤ u
  · have v := (backward (u-i).toNat (by omega)).1
    rw [show u-((u-i).toNat:Int) = i by omega] at v
    exact v
  · have v := (forward (i-u-1).toNat (by omega)).2
    rw [show u+((i-u-1).toNat:Int)+1 = i by omega] at v
    exact v

/-- Rebuild all frame obligations from an exact pointwise change of scale. -/
private theorem changeScale {s t q K D d : Int} {z y : Int → Int}
    (fr : Frame s t D q K z) (dp : 0 < d)
    (scale : ∀ i, s ≤ i → i ≤ t → D*y i = d*z i) :
    Frame s t d q K y := by
  have dn : D ≠ 0 := Int.ne_of_gt fr.pos
  have dn' : 0 ≤ d := by omega
  refine ⟨fr.s2,fr.st,dp,fr.qpos,fr.kn,?_,?_,?_,?_⟩
  · intro i li ri
    apply Int.eq_of_mul_eq_mul_left dn
    rw [Int.mul_sub, Int.mul_add, scale i li (by omega),
        scale (i+1) (by omega) (by omega), scale (i+2) (by omega) ri,
        ← Int.mul_add, ← Int.mul_sub, fr.recZ i li ri]
    unfold carry
    exact Int.mul_left_comm d D _
  · intro i li ri
    have h := fr.band i li ri
    constructor
    · refine Int.le_of_mul_le_mul_left ?_ fr.pos
      rw [Int.mul_zero, scale i li ri]
      exact Int.mul_nonneg dn' h.1
    · refine Int.le_of_mul_le_mul_left ?_ fr.pos
      rw [scale i li ri, Int.mul_comm D d]
      exact Int.mul_le_mul_of_nonneg_left h.2 dn'
  · intro i li ri
    have ee : D * err d y i = d * err D z i := by
      unfold err
      rw [Int.mul_sub D, Int.mul_left_comm D d,
          Int.mul_left_comm D i, scale i li ri, Int.mul_left_comm i d,
          Int.mul_sub d]
    have eb : D*((2*K+9)*d) = d*((2*K+9)*D) := by
      rw [Int.mul_left_comm D (2*K+9), Int.mul_comm D d,
          Int.mul_left_comm (2*K+9) d]
    have h := fr.small i li ri
    constructor
    · refine Int.le_of_mul_le_mul_left ?_ fr.pos
      rw [ee, Int.mul_neg, eb, ← Int.mul_neg]
      exact Int.mul_le_mul_of_nonneg_left h.1 dn'
    · refine Int.le_of_mul_le_mul_left ?_ fr.pos
      rw [ee, eb]
      exact Int.mul_le_mul_of_nonneg_left h.2 dn'
  · intro i li ri hit
    obtain ⟨a,ha⟩ := fr.grid i li ri hit
    refine ⟨a,?_⟩
    apply Int.eq_of_mul_eq_mul_left dn
    rw [Int.mul_left_comm D q, scale i li ri, Int.mul_left_comm q d,
        ha, Int.mul_left_comm d D]

/-- Any two grid hits at positive distance h suffice. -/
theorem compress {s t q K D u : Int} {z : Int → Int} {h : Nat}
    (fr : Frame s t D q K z) (hp : 1 ≤ h) (lo : s ≤ u) (hi : u+h ≤ t)
    (a : Near q K u) (b : Near q K (u+h)) :
    ∃ y, Frame s t (q*F h) q K y := by
  let d := q * F h
  have dp : 0 < d := Int.mul_pos fr.qpos (compressFibPos hp)
  have left := fr.grid u lo (by omega) a
  have right := fr.grid (u+h) (by omega) hi b
  have first : D ∣ d*z u := by
    dsimp only [d]
    rw [Int.mul_comm q (F h), Int.mul_assoc]
    exact Int.dvd_mul_of_dvd_right left
  have second : D ∣ d*z (u+1) := by
    dsimp only [d]
    rw [Int.mul_comm q (F h), Int.mul_assoc]
    exact dvdRemainder right (hitResidue fr.recZ lo left h hi)
  have everywhere : ∀ i, s ≤ i → i ≤ t → D ∣ d*z i :=
    extendPair (f := fun i => d*z i) lo (by omega) (scaledRec fr.recZ d) first second
  let y := fun i => d*z i / D
  refine ⟨y,changeScale fr dp ?_⟩
  intro i li ri
  exact Int.mul_ediv_cancel_of_dvd (everywhere i li ri)

end ReturnWindow
