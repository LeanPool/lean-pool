/-
Copyright (c) 2026 Ran Baixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ran Baixin
-/
module

public import LeanPool.MovingModulusReturns.ReturnDefs

public section

/-!
# Periodicity of the intercept on a return window

A shift by p eliminates the periodic forcing in the intercept recurrence.
Apply the integer Fibonacci estimate to that difference on [s,t-p], then
propagate its final pair of zeros all the way back to s.
-/

namespace ReturnWindow
open CarryBridge

private theorem seamErrRec {s t D : Int} {z : Int → Int} (s0 : 0 ≤ s)
    (recZ : Rec s t z (carry D)) :
    Rec s t (err D z) (fun i => 2*z i + z (i+1)) := by
  intro i li ri
  have he : D*(seq i + seq (i+1) - seq (i+2)) =
      (i+2)*(z i + z (i+1) - z (i+2)) := by
    rw [seqRec i (by omega), recZ i li ri]
    unfold carry
    exact Int.mul_left_comm D (i+2) _
  change err D z i + err D z (i+1) - err D z (i+2) = 2*z i + z (i+1)
  unfold err
  simp only [Int.mul_sub, Int.mul_add, Int.add_mul, Int.one_mul] at he ⊢
  omega

private theorem seamFibMono (n : Nat) : F n ≤ F (n+1) := by
  cases n with
  | zero => decide
  | succ k =>
    rw [fstep k]
    have hn : 0 ≤ F k := by unfold F; omega
    omega

private theorem seamFibPos {h : Nat} (hp : 1 ≤ h) : 0 < F h := by
  induction h with
  | zero => omega
  | succ h ih =>
    by_cases he : h = 0
    · subst h
      decide
    · have prev := ih (by omega)
      exact Int.lt_of_lt_of_le prev (seamFibMono h)

/-- The growth estimate keeps the starting index h. -/
private theorem seamGrowth (h g : Nat) : (2:Int)^g * F h ≤ F (h+2*g) := by
  induction g with
  | zero =>
    rw [Int.pow_zero, Int.one_mul]
    exact Int.le_refl _
  | succ g ih =>
    have hm := seamFibMono (h+2*g)
    rw [show h+2*(g+1) = h+2*g+2 by omega, fstep (h+2*g),
        Int.pow_succ, Int.mul_comm ((2:Int)^g) 2, Int.mul_assoc 2]
    omega

private theorem seamReverse {f : Int → Int} {s r : Int}
    (recF : ∀ i, s ≤ i → i+2 ≤ r → f (i+2) = f i + f (i+1))
    (last : f (r-1) = 0 ∧ f r = 0) :
    ∀ i, s ≤ i → i ≤ r → f i = 0 := by
  have back : ∀ n : Nat, s ≤ r-1-(n:Int) →
      f (r-1-(n:Int)) = 0 ∧ f (r-(n:Int)) = 0 := by
    intro n
    induction n with
    | zero =>
      intro _
      rw [show r-1-((0:Nat):Int) = r-1 by omega,
          show r-((0:Nat):Int) = r by omega]
      exact last
    | succ n ih =>
      intro hn
      have pair := ih (by omega)
      have step := recF (r-1-(n.succ:Int)) hn (by omega)
      rw [show r-1-(n.succ:Int)+2 = r-(n:Int) by omega,
          show r-1-(n.succ:Int)+1 = r-1-(n:Int) by omega] at step
      rw [show r-(n.succ:Int) = r-1-(n:Int) by omega]
      rw [pair.1, pair.2, Int.add_zero] at step
      exact ⟨step.symm, pair.1⟩
  intro i li ri
  by_cases hi : i = r
  · rw [hi]
    exact last.2
  · have v := (back (r-1-i).toNat (by omega)).1
    rw [show r-1-((r-1-i).toNat:Int) = i by omega] at v
    exact v

/-- Only forcing indices for which both triples lie inside the window
need to agree. Endpoints in the length estimate are inclusive. -/
private theorem forcedSeam {s t p C : Int} {j : Nat} {e a : Int → Int}
    (pp : 0 < p) (hj : 2 ≤ j) (big : 2*C < F j)
    (len : 2*(j:Int) ≤ t-s+1-p)
    (recE : Rec s t e a) (cap : Bounded s t C e)
    (same : ∀ i, s ≤ i → i+2+p ≤ t → a (i+p) = a i) :
    ∀ i, s ≤ i → i+p ≤ t → e (i+p) = e i := by
  let f : Int → Int := fun i => e (i+p) - e i
  have bound : ∀ i, s ≤ i → i ≤ t-p → -(2*C) ≤ f i ∧ f i ≤ 2*C := by
    intro i li ri
    have v := cap i li (by omega)
    have w := cap (i+p) (by omega) (by omega)
    dsimp only [f]
    omega
  have recF : ∀ i, s ≤ i → i+2 ≤ t-p → f (i+2) = f i + f (i+1) := by
    intro i li ri
    have v := recE i li (by omega)
    have w := recE (i+p) (by omega) (by omega)
    rw [show i+p+1 = i+1+p by omega, show i+p+2 = i+2+p by omega,
        same i li (by omega)] at w
    dsimp only [f]
    omega
  have last := forceTail (f := f) (l := s) (r := t-p) hj big (by omega) bound recF
  intro i li ri
  exact Int.eq_of_sub_eq_zero (seamReverse recF last i li (by omega))

/-- The reduced hypotheses allow applications on subintervals without
transporting any grid or band assumptions. -/
theorem seamCore {s t p q K : Int} {h g : Nat} {z : Int → Int}
    (s0 : 0 ≤ s) (qp : 0 < q) (kn : 0 ≤ K)
    (recZ : Rec s t z (carry (q*F h)))
    (cap : Bounded s t ((2*K+9)*(q*F h)) (err (q*F h) z)) (hp : 1 ≤ h)
    (big : 2*q*(2*K+9) < (2:Int)^g) (pp : 0 < p)
    (per : ∀ i, s ≤ i → i+p ≤ t → z (i+p) = z i)
    (len : 2*((h:Int)+2*(g:Int)) ≤ t-s+1-p) :
    ∀ i, s ≤ i → i+p ≤ t → err (q*F h) z (i+p) = err (q*F h) z i := by
  have hj : 2 ≤ h+2*g := by
    by_cases hg : g = 0
    · rw [hg, Int.pow_zero] at big
      have pos := Int.mul_pos (show 0 < 2*q by omega) (show 0 < 2*K+9 by omega)
      omega
    · omega
  have hb : 2*((2*K+9)*(q*F h)) < F (h+2*g) := by
    rw [Int.mul_left_comm (2*K+9) q, ← Int.mul_assoc 2 q,
        ← Int.mul_assoc (2*q) (2*K+9)]
    exact Int.lt_of_lt_of_le (Int.mul_lt_mul_of_pos_right big (seamFibPos hp))
      (seamGrowth h g)
  refine forcedSeam (s := s) (t := t) (j := h+2*g)
    pp hj hb (by omega) (seamErrRec s0 recZ) cap ?_
  intro i li ri
  change 2*z (i+p) + z (i+p+1) = 2*z i + z (i+1)
  rw [show i+p+1 = i+1+p by omega, per i li (by omega),
      per (i+1) (by omega) (by omega)]

theorem seam {s t p q K : Int} {h g : Nat} {z : Int → Int}
    (fr : Frame s t (q*F h) q K z) (hp : 1 ≤ h)
    (big : 2*q*(2*K+9) < (2:Int)^g) (pp : 0 < p)
    (per : ∀ i, s ≤ i → i+p ≤ t → z (i+p) = z i)
    (len : 2*((h:Int)+2*(g:Int)) ≤ t-s+1-p) :
    ∀ i, s ≤ i → i+p ≤ t → err (q*F h) z (i+p) = err (q*F h) z i := by
  have s0 : 0 ≤ s := by
    have hs := fr.s2
    omega
  exact seamCore s0 fr.qpos fr.kn fr.recZ fr.small hp big pp per len

end ReturnWindow
