/-
Copyright (c) 2026 Ran Baixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ran Baixin
-/
module

public import LeanPool.MovingModulusReturns.ReturnDefs

public section

/-!
# Exclusion of slope one on the interior of a return window

We use the scaled quantity D·Y i = z i - D - err D z i.
At a point with z i = D this defect is at least D. The sum of its
two neighbors at distance two is at least three times its value.
Once the previous neighbor has smaller value, growth continues in
the same direction. This gives a margin of 2r at each end.
-/

namespace ReturnWindow
open CarryBridge

private def defect (D : Int) (z : Int → Int) (i : Int) : Int :=
  z i - D - err D z i

private theorem defectRec {s t D q K : Int} {z : Int → Int}
    (fr : Frame s t D q K z) (i : Int) (lo : s ≤ i) (up : i+2 ≤ t) :
    defect D z i + defect D z (i+1) - defect D z (i+2) =
      -D - z i - z (i+2) := by
  have hs := fr.s2
  have hz := fr.recZ i lo up
  unfold carry at hz
  have he : D*(seq i + seq (i+1) - seq (i+2)) =
      (i+2)*(z i + z (i+1) - z (i+2)) := by
    rw [seqRec i (by omega),hz,Int.mul_left_comm D (i+2)]
  unfold defect err
  simp only [Int.mul_sub,Int.mul_add,Int.add_mul,Int.one_mul] at he ⊢
  omega

private theorem defectStep {s t D q K : Int} {z : Int → Int}
    (fr : Frame s t D q K z) (i : Int) (lo : s+2 ≤ i) (up : i+2 ≤ t) :
    3 * defect D z i ≤ defect D z (i-2) + defect D z (i+2) := by
  have a := defectRec fr i (by omega) up
  have b := defectRec fr (i-1) (by omega) (by omega)
  have c := defectRec fr (i-2) (by omega) (by omega)
  rw [show i-1+1=i by omega,show i-1+2=i+1 by omega] at b
  rw [show i-2+1=i-1 by omega,show i-2+2=i by omega] at c
  have e : 3 * defect D z i - defect D z (i-2) - defect D z (i+2) =
      z (i-2) - D - z (i-1) - z (i+1) - z (i+2) := by omega
  have h0 := fr.band (i-2) (by omega) (by omega)
  have h1 := fr.band (i-1) (by omega) (by omega)
  have h2 := fr.band (i+1) (by omega) (by omega)
  have h3 := fr.band (i+2) (by omega) up
  omega

private theorem defectUpper {s t D q K : Int} {z : Int → Int}
    (fr : Frame s t D q K z) (i : Int) (lo : s ≤ i) (up : i ≤ t) :
    defect D z i ≤ (2*K+9)*D := by
  have he := fr.small i lo up
  have hz := fr.band i lo up
  unfold defect
  omega

private theorem atSlopeOne {s t D q K : Int} {z : Int → Int}
    (fr : Frame s t D q K z) (i : Int) (lo : s ≤ i) (eq : z i = D) :
    D ≤ defect D z i := by
  have hs := fr.s2
  have hi := seqBounds i (by omega)
  have hm := Int.mul_le_mul_of_nonneg_left
    (show seq i + 1 ≤ i by omega) (Int.le_of_lt fr.pos)
  rw [Int.mul_add,Int.mul_one] at hm
  unfold defect err
  rw [eq,Int.mul_comm i D]
  omega

/-! ## Growth along one parity class -/

/-- Starting with a nonnegative value and a previous neighbor no larger
than it, the other neighbor is at least twice as large. Its own previous
neighbor is now known, so every later step can use the same argument. -/
private theorem doubleAlong {s t H : Int} {f : Int → Int}
    (step : ∀ i, s+2 ≤ i → i+2 ≤ t → 3*f i ≤ f (i-2) + f (i+2))
    (top : ∀ i, s ≤ i → i ≤ t → f i ≤ H)
    (n : Nat) (i : Int) (lo : s+2*(n:Int) ≤ i) (up : i+2*(n:Int) ≤ t)
    (hn : 0 ≤ f i) (prev : f (i-2) ≤ f i ∨ f (i+2) ≤ f i) :
    (2:Int)^n * f i ≤ H := by
  induction n generalizing i with
  | zero =>
    rw [Int.pow_zero,Int.one_mul]
    exact top i (by omega) (by omega)
  | succ n ih =>
    have h := step i (by omega) (by omega)
    have hp : 0 ≤ (2:Int)^n := Int.pow_nonneg (by decide)
    rw [Int.pow_succ,Int.mul_assoc]
    rcases prev with he | he
    · have grow : 2*f i ≤ f (i+2) := by omega
      have hnext : f (i+2-2) ≤ f (i+2) := by
        rw [show i+2-2=i by omega]
        omega
      exact Int.le_trans (Int.mul_le_mul_of_nonneg_left grow hp)
        (ih (i+2) (by omega) (by omega) (by omega) (Or.inl hnext))
    · have grow : 2*f i ≤ f (i-2) := by omega
      have hnext : f (i-2+2) ≤ f (i-2) := by
        rw [show i-2+2=i by omega]
        omega
      exact Int.le_trans (Int.mul_le_mul_of_nonneg_left grow hp)
        (ih (i-2) (by omega) (by omega) (by omega) (Or.inr hnext))

/-- Choose a direction in which the first factor is at least 3/2.
The next two values in that direction are at least 7/2 and 9 times
the starting value. All three steps stay in the specified interval. -/
private theorem firstThree {s t : Int} {f : Int → Int}
    (step : ∀ i, s+2 ≤ i → i+2 ≤ t → 3*f i ≤ f (i-2) + f (i+2))
    (i : Int) (lo : s+6 ≤ i) (up : i+6 ≤ t) (hn : 0 ≤ f i) :
    ∃ j : Int, i-6 ≤ j ∧ j ≤ i+6 ∧ 9*f i ≤ f j ∧
      (f (j-2) ≤ f j ∨ f (j+2) ≤ f j) := by
  have h := step i (by omega) (by omega)
  by_cases e : 3*f i ≤ 2*f (i-2)
  · have a := step (i-2) (by omega) (by omega)
    have b := step (i-4) (by omega) (by omega)
    rw [show i-2-2=i-4 by omega,show i-2+2=i by omega] at a
    rw [show i-4-2=i-6 by omega,show i-4+2=i-2 by omega] at b
    refine ⟨i-6,by omega,by omega,by omega,Or.inr ?_⟩
    rw [show i-6+2=i-4 by omega]
    omega
  · have e' : 3*f i ≤ 2*f (i+2) := by omega
    have a := step (i+2) (by omega) (by omega)
    have b := step (i+4) (by omega) (by omega)
    rw [show i+2-2=i by omega,show i+2+2=i+4 by omega] at a
    rw [show i+4-2=i+2 by omega,show i+4+2=i+6 by omega] at b
    refine ⟨i+6,by omega,by omega,by omega,Or.inl ?_⟩
    rw [show i+6-2=i+4 by omega]
    omega

private theorem threeOrMore {K : Int} {r : Nat}
    (hk : 0 ≤ K) (h : 2*K+9 < (2:Int)^r) : 3 ≤ r := by
  by_cases hr : 3 ≤ r
  · exact hr
  have hsmall : r = 0 ∨ r = 1 ∨ r = 2 := by omega
  rcases hsmall with e | e | e
  · rw [e,show (2:Int)^0 = 1 by decide] at h
    omega
  · rw [e,show (2:Int)^1 = 2 by decide] at h
    omega
  · rw [e,show (2:Int)^2 = 4 by decide] at h
    omega

/-- The stronger margin 2r suffices. The one-sided bound on the defect
also allows the threshold 2K+9 instead of 2K+10. -/
theorem interiorTight {s t D q K : Int} {z : Int → Int} {r : Nat}
    (fr : Frame s t D q K z) (rpow : 2*K+9 < (2:Int)^r) :
    ∀ i, s+2*(r:Int) ≤ i → i ≤ t-2*(r:Int) → z i < D := by
  intro i lo up
  have hr := threeOrMore fr.kn rpow
  have hband := fr.band i (by omega) (by omega)
  by_cases e : z i = D
  · have h0 := atSlopeOne fr i (by omega) e
    have hd := fr.pos
    obtain ⟨j,lj,uj,hj,prev⟩ :=
      firstThree (f := defect D z) (defectStep fr) i (by omega) (by omega) (by omega)
    obtain ⟨n,he⟩ : ∃ n : Nat, r = n+3 := ⟨r-3,by omega⟩
    have htail := doubleAlong (f := defect D z) (H := (2*K+9)*D)
      (defectStep fr) (defectUpper fr) n j (by omega) (by omega) (by omega) prev
    have lower : (2:Int)^r * D ≤ (2:Int)^n * defect D z j := by
      rw [he,Int.pow_add,show (2:Int)^3 = 8 by decide,Int.mul_assoc]
      exact Int.mul_le_mul_of_nonneg_left (by omega) (Int.pow_nonneg (by decide))
    have high := Int.mul_lt_mul_of_pos_right rpow hd
    have low := Int.le_trans lower htail
    omega
  · omega

/-- When the shortened interval is empty there is
no conclusion asserted about any index outside it. -/
theorem interior {s t D q K : Int} {z : Int → Int} {r : Nat}
    (fr : Frame s t D q K z) (rpow : 2*K+10 < (2:Int)^r) :
    ∀ i, s+4*(r:Int) ≤ i → i ≤ t-4*(r:Int) → z i < D := by
  intro i lo up
  exact interiorTight (r := r) fr (by omega) i (by omega) (by omega)

end ReturnWindow
