/-
Copyright (c) 2026 Ran Baixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ran Baixin
-/
module

public import LeanPool.MovingModulusReturns.VisitCount

public section

/-!
# Uniform bounds on visits to rational grids in A096535

A hit at index `i` means that `|q * seq i - i * j|` is at most `q * K` for some
integer `j` between zero and `q`. Each index counts once. The estimates apply to
all half-open intervals `[s, s + X)` of nonnegative indices. The quantitative bounds
use `q > 0` and `2^g > 2 * q * (2 * K + 9)`.
-/

namespace ReturnWindow
open CarryBridge

/-- For fixed positive `q` and fixed `K`, grid hits have upper Banach density zero.
For each `r`, one threshold for the length works for all starting indices `s`. -/
theorem gridSparsity (q K : Nat) (qp : 1 ≤ q) (r : Nat) :
    ∃ X₀ : Nat, ∀ X : Nat, X₀ ≤ X → ∀ s : Nat, r * visits s X q K < X := by
  obtain ⟨X₀,h⟩ := gridUniformZeroDensity q K (by omega) (by omega) r
  exact ⟨X₀,fun X hx s => h X hx s (by omega) _ (gridHits s X q K)⟩

/-- Occurrences of any fixed natural number `k` have upper Banach density zero.
The threshold for each `r` is uniform in `s`, whether or not `k` occurs infinitely often. -/
theorem valueSparsity (k r : Nat) :
    ∃ X₀ : Nat, ∀ X : Nat, X₀ ≤ X → ∀ s : Nat, r * occurrences s X k < X := by
  obtain ⟨X₀,h⟩ := fixedUniformZeroDensity k r
  refine ⟨X₀,?_⟩
  intro X hx s
  unfold occurrences
  refine h X hx s (by omega) _ ((sortedInterval s X).filter _) ?_
  intro i hi
  obtain ⟨hx,hg⟩ := List.mem_filter.mp hi
  obtain ⟨a,b⟩ := memInterval.mp hx
  exact ⟨a,b,of_decide_eq_true hg⟩

/-- For any `w`, the count is at most `cutoff w q K` plus `cap q g` times the ceiling of
`X / (w + 1)`. The bound holds at every starting index, including when `X` is zero. -/
theorem translatedBound (q K g : Nat) (qp : 1 ≤ q)
    (big : 2*(q:Int)*(2*(K:Int)+9) < (2:Int)^g) (s X w : Nat) :
    visits s X q K ≤ cutoff w q K + cap q g * ((X+w)/(w+1)) :=
  uniformCount (by omega) (by omega) big (by omega) (gridHits s X q K) w

end ReturnWindow

/-!
## A logarithmic bound uniform in the starting index with explicit dependence on band width

For L = floor(log₂ X) ≥ C, use w = L + floor(L/10).
The cutoff costs at most 2 X after multiplication by L+1.
The extra block width covers this cost and integer rounding.
-/
namespace ReturnWindow
open CarryBridge

private theorem fpTight (n : Nat) :
    (CarryEnd.fibPair n).1 ≤ 2 ^ (3*(n-1)/4) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : n < 5
    · have a : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 := by omega
      rcases a with rfl | rfl | rfl | rfl | rfl <;> decide
    let k := n-5
    have low := ih (k+1) (by unfold k; omega)
    have r : (CarryEnd.fibPair (k+5)).1 ≤ 8 * (CarryEnd.fibPair (k+1)).1 := by
      change (CarryEnd.fibPair (k+4)).2 ≤ 8 * (CarryEnd.fibPair k).2
      cases k with
      | zero => decide
      | succ t =>
        have v : F (t+1+4+1) ≤ 8 * F (t+1+1) := by
          have n0 : 0 ≤ F t := by unfold F; omega
          have n1 : 0 ≤ F (t+1) := by unfold F; omega
          have a := fstep t
          have b := fstep (t+1)
          have c := fstep (t+2)
          have d := fstep (t+3)
          have e := fstep (t+4)
          change F (t+6) ≤ 8 * F (t+2)
          change F (t+3) = F (t+1) + F (t+2) at b
          change F (t+4) = F (t+2) + F (t+3) at c
          change F (t+5) = F (t+3) + F (t+4) at d
          change F (t+6) = F (t+4) + F (t+5) at e
          omega
        change ((CarryEnd.fibPair (t+1+4)).2:Int) ≤ 8 * ((CarryEnd.fibPair (t+1)).2:Int) at v
        omega
    have nn : n = k+5 := by unfold k; omega
    rw [nn, show 3*(k+5-1)/4 = 3 + 3*(k+1-1)/4 by omega, Nat.pow_add]
    exact Nat.le_trans r (Nat.mul_le_mul_left 8 low)

private theorem grow (d : Nat) (h : 5 ≤ d) :
    20*d ≤ 2 * 2^d + 46 := by
  induction d with
  | zero => omega
  | succ d ih =>
    by_cases e : d = 4
    · subst d; decide
    specialize ih (by omega)
    rw [Nat.pow_succ]
    omega

private theorem spare (L : Nat) (h : 45 ≤ L) :
    128 * L ≤ 2^L := by
  induction L with
  | zero => omega
  | succ L ih =>
    by_cases e : L = 44
    · subst L; decide
    specialize ih (by omega)
    rw [Nat.pow_succ]
    omega

private theorem cutoffEq (w q K : Nat) :
    cutoff w q K = (2*K+5)*q * (CarryEnd.fibPair w).1 := by
  unfold cutoff F
  rw [← Int.mul_assoc]
  have e : (2*(K:Int)+5)*q * ((CarryEnd.fibPair w).1:Int) =
      (((2*K+5)*q * (CarryEnd.fibPair w).1:Nat):Int) := by simp
  rw [e,Int.toNat_natCast]

private theorem shiftCost (L w q K g : Nat) (wide : w = L + L/10)
    (gp : 5 ≤ g) (room : 8*g+5 ≤ L)
    (small : (2*K+5)*q ≤ 2^(g-1)) :
    (L+1) * cutoff w q K ≤ 2 * 2^L := by
  let a := g-1 + 3*(w-1)/4
  let d := L-a
  have gap : 5 ≤ d ∧ d+a = L ∧ L+47 ≤ 20*d := by
    unfold d a
    omega
  have l : L+1 ≤ 2*2^d := by
    have e := grow d gap.1
    omega
  have t : cutoff w q K ≤ 2^a := by
    rw [cutoffEq]
    unfold a
    rw [Nat.pow_add]
    exact Nat.mul_le_mul small (fpTight w)
  apply Nat.le_trans (Nat.mul_le_mul l t)
  rw [Nat.mul_assoc, ← Nat.pow_add, gap.2.1]
  exact Nat.le_refl _

private theorem visitsLe (s X q K : Nat) : visits s X q K ≤ X := by
  have elen (s : Int) (n : Nat) : (interval s n).length = n := by
    induction n generalizing s with
    | zero => rfl
    | succ n ih =>
      change (s :: interval (s+1) n).length = n+1
      rw [List.length_cons, ih]
  exact Nat.le_trans (List.length_filter_le _ _) (Nat.le_of_eq (elen s X))

private theorem scaling {L X w C V T : Nat}
    (many : 45 ≤ C) (long : C ≤ L) (width : w = L + L/10)
    (size : 2^L ≤ X) (small : (L+1)*T ≤ 2*X)
    (blocks : V ≤ T + C*((X+w)/(w+1))) : (L+1)*V ≤ C*X := by
  let N := (X+w)/(w+1)
  have enough := spare L (by omega)
  have t : 64*w ≤ X := by omega
  have k : 14*(L+1) ≤ 13*(w+1) := by omega
  have hk := Nat.mul_le_mul_right N k
  rw [Nat.mul_assoc 14,Nat.mul_assoc 13] at hk
  have v : (w+1)*N ≤ X+w := by
    rw [Nat.mul_comm]
    exact Nat.div_mul_le_self _ _
  have b : 896*((L+1)*N) ≤ 845*X := by omega
  have h := Nat.mul_le_mul_left C b
  rw [Nat.mul_left_comm C 896, Nat.mul_left_comm C 845] at h
  have a := Nat.mul_le_mul_left (L+1) blocks
  rw [Nat.mul_add, Nat.mul_left_comm (L+1) C] at a
  change (L+1)*V ≤ (L+1)*T + C*((L+1)*N) at a
  have z := Nat.mul_le_mul_right X many
  omega

/-- In every nonempty interval of length `X`, the number of grid hits times
`1 + floor(log2 X)` is at most `(4 * q^2 + 1 + 8 * g) * X`.
The estimate holds uniformly in the starting index for every admissible `g`. -/
theorem logBound (q K g : Nat) (qp : 1 ≤ q)
    (big : 2*(q:Int)*(2*(K:Int)+9) < (2:Int)^g) (s X : Nat) (pos : 0 < X) :
    (X.log2 + 1) * visits s X q K ≤ cap q g * X := by
  have bigN : 2*q*(2*K+9) < 2^g := by
    exact_mod_cast big
  have gp : 5 ≤ g := by
    by_cases hi : g ≤ 4
    · have a := Nat.pow_le_pow_right (n:=2) (by decide) hi
      have b := Nat.mul_le_mul (show 2 ≤ 2*q by omega) (show 9 ≤ 2*K+9 by omega)
      omega
    · omega
  have small : (2*K+5)*q ≤ 2^(g-1) := by
    have e : 2^g = 2^(g-1) * 2 := by
      rw [← Nat.pow_succ, show (g-1).succ = g by omega]
    have b := Nat.mul_le_mul_left q (show 2*K+5 ≤ 2*K+9 by omega)
    rw [Nat.mul_comm (2*K+5)]
    rw [Nat.mul_assoc] at bigN
    omega
  have q4 : 4 ≤ 4*(q:Int)*q := by
    have a := Int.mul_le_mul_of_nonneg_right (show 4 ≤ 4*(q:Int) by omega)
      (show 0 ≤ (q:Int) by omega)
    omega
  have ge : 8*g+5 ≤ cap q g := by unfold cap; omega
  by_cases long : cap q g ≤ X.log2
  · let w := X.log2 + X.log2/10
    have size := Nat.log2_self_le (show X ≠ 0 by omega)
    have c := shiftCost X.log2 w q K g rfl gp (by omega) small
    exact scaling (by omega) long rfl size (by omega) (translatedBound q K g qp big s X w)
  · exact Nat.mul_le_mul (by omega) (visitsLe s X q K)

/-- If `s` is at least `(2 * K + 5) * q * F w`, the `w + 1` indices from `s` through
`s + w` contain at most `4 * q^2 + 1 + 8 * g` grid hits. Equality at the cutoff is allowed. -/
theorem windowBound (q K g : Nat) (qp : 1 ≤ q)
    (big : 2*(q:Int)*(2*(K:Int)+9) < (2:Int)^g) (s w : Nat)
    (late : cutoff w q K ≤ s) :
    visits s (w+1) q K ≤ cap q g := by
  have h := gridHits s (w+1) q K
  rw [show (s:Int) + ((w+1:Nat):Int) - 1 = s + (w:Int) by omega] at h
  exact localCount (w:=w) (by omega) (by omega) big (by omega) h

end ReturnWindow
