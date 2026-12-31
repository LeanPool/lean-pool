/-
Copyright (c) 2026 Ran Baixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ran Baixin
-/
module

public import LeanPool.MovingModulusReturns.ReturnDefs

public section

/-!
# Periods of a finite Fibonacci recurrence modulo q times F h

The pair (X n, F n) gives the coefficients of P^n in the basis I,P
for P = ((0,1),(1,1)). Its determinant alternates between 1 and -1.
Consequently P^(4h) is the identity modulo F h.

For the lift, write the coefficients at every multiple of 4h as
(1 + F h * u, F h * v). Two of the first q^2+1 pairs (u,v) agree
modulo q. The one-step map on coefficient pairs has an integral
inverse, so the difference of their indices is a return. This version
does not need coprimality between q and F h, division by F h, or a
geometric series of matrices.

The final transfer to the interval uses only recurrence equations
whose indices are inside the interval, including at the right end.
-/

namespace ReturnWindow
open CarryBridge

namespace Period

/-- Coefficient of the identity in the expansion of `P^n` as `X n * I + F n * P`. -/
@[expose] def X (n : Nat) : Int := F (n+1) - F n

theorem xZero : X 0 = 1 := by decide
theorem fZero : F 0 = 0 := by decide
theorem xOne : X 1 = 0 := by decide
theorem fOne : F 1 = 1 := by decide

theorem stepX (n : Nat) : X (n+1) = F n := by
  change F (n+2) - F (n+1) = F n
  rw [fstep]
  omega

theorem stepF (n : Nat) : F (n+1) = X n + F n := by
  unfold X
  omega

theorem recX (n : Nat) : X (n+2) = X n + X (n+1) := by
  change X (n+1+1) = X n + X (n+1)
  rw [stepX (n+1), stepX n]
  exact stepF n

/-- The determinant of `P^n`, expressed in its two Fibonacci coefficients. -/
@[expose] def determinant (n : Nat) := X n * X n + X n * F n - F n * F n

theorem detStep (n : Nat) : determinant (n+1) = -determinant n := by
  unfold determinant
  rw [stepX n, stepF n]
  simp only [Int.add_mul, Int.mul_add, Int.mul_comm (F n) (X n)]
  omega

theorem detSign (n : Nat) : determinant n = 1 ∨ determinant n = -1 := by
  induction n with
  | zero => left; decide
  | succ n ih =>
    rw [detStep]
    omega

theorem detSquare (n : Nat) : determinant n * determinant n = 1 := by
  rcases detSign n with h | h <;> rw [h] <;> decide

/-- Congruence to c times the identity in the two-dimensional
coefficient space. -/
@[expose] def Scalar (D : Int) (n : Nat) (c : Int) : Prop :=
  D ∣ X n - c ∧ D ∣ F n

/-- The two coefficients of `P^i` agree modulo `D` with those of `P^j`. -/
@[expose] def Same (D : Int) (i j : Nat) : Prop :=
  D ∣ X i - X j ∧ D ∣ F i - F j

private theorem combine {D a b c : Int} (h : D ∣ a - b) (k : D ∣ b - c) :
    D ∣ a - c := by
  obtain ⟨x, hx⟩ := h
  obtain ⟨y, hy⟩ := k
  exact ⟨x+y, by rw [Int.mul_add]; omega⟩

private theorem finishDiv {D a b : Int} (h : D ∣ a - b) (k : D ∣ b) : D ∣ a := by
  obtain ⟨x, hx⟩ := h
  obtain ⟨y, hy⟩ := k
  exact ⟨x+y, by rw [Int.mul_add]; omega⟩

private theorem scale {D a : Int} (h : D ∣ a) (c : Int) : D ∣ c*a := by
  obtain ⟨x, hx⟩ := h
  refine ⟨c*x, ?_⟩
  rw [hx, ← Int.mul_assoc, Int.mul_comm c D, Int.mul_assoc]

theorem scalarShift {D c : Int} {n : Nat} (h : Scalar D n c) (j : Nat) :
    D ∣ X (n+j) - c*X j ∧ D ∣ F (n+j) - c*F j := by
  induction j with
  | zero =>
    rw [Nat.add_zero, xZero, fZero, Int.mul_one, Int.mul_zero, Int.sub_zero]
    exact h
  | succ j ih =>
    obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := ih
    change D ∣ X (n+j+1) - c*X (j+1) ∧ D ∣ F (n+j+1) - c*F (j+1)
    rw [stepX (n+j), stepX j, stepF (n+j), stepF j]
    exact ⟨⟨b, hb⟩, ⟨a+b, by rw [Int.mul_add c, Int.mul_add D]; omega⟩⟩

theorem squareScalar {D c : Int} {n : Nat} (h : Scalar D n c) :
    Scalar D (n+n) (c*c) := by
  obtain ⟨ha, hb⟩ := scalarShift h n
  have hx := scale h.1 c
  rw [Int.mul_sub] at hx
  exact ⟨combine ha hx, finishDiv hb (scale h.2 c)⟩

/-- Cassini's congruence in row coordinates, including h = 1. -/
theorem twice (h : Nat) : Scalar (F h) (h+h) (determinant h) := by
  have h₀ : Scalar (F h) h (X h) :=
    ⟨⟨0, by rw [Int.mul_zero]; omega⟩, ⟨1, by rw [Int.mul_one]⟩⟩
  have h₁ := squareScalar h₀
  have hc : F h ∣ X h * X h - determinant h := by
    refine ⟨F h - X h, ?_⟩
    unfold determinant
    rw [Int.mul_sub, Int.mul_comm (F h) (X h)]
    omega
  exact ⟨combine h₁.1 hc, h₁.2⟩

theorem four (h : Nat) : Scalar (F h) (4*h) 1 := by
  have h₁ := squareScalar (twice h)
  rw [show h+h+(h+h) = 4*h by omega, detSquare] at h₁
  exact h₁

/-- Coordinate version using only consecutive Fibonacci numbers. -/
theorem fourFib (h : Nat) : F h ∣ F (4*h+1) - 1 ∧ F h ∣ F (4*h) := by
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := four h
  refine ⟨⟨a+b, ?_⟩, ⟨b, hb⟩⟩
  rw [stepF (4*h), Int.mul_add]
  omega

theorem multiples {D : Int} {n : Nat} (h : Scalar D n 1) (i : Nat) :
    Scalar D (n*i) 1 := by
  induction i with
  | zero =>
    unfold Scalar
    rw [Nat.mul_zero, xZero, fZero]
    exact ⟨⟨0, by rw [Int.mul_zero]; omega⟩, ⟨0, by rw [Int.mul_zero]⟩⟩
  | succ i ih =>
    obtain ⟨ha, hb⟩ := scalarShift h (n*i)
    rw [Int.one_mul] at ha hb
    rw [Nat.mul_succ, Nat.add_comm (n*i) n]
    exact ⟨combine ha ih.1, finishDiv hb ih.2⟩

/-- The inverse update is (x,y) ↦ (y-x,x). -/
theorem sameBack {D : Int} {i j : Nat} (h : Same D (i+1) (j+1)) : Same D i j := by
  unfold Same at h
  rw [stepX i, stepX j, stepF i, stepF j] at h
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := h
  exact ⟨⟨b-a, by rw [Int.mul_sub]; omega⟩, ⟨a, ha⟩⟩

theorem unshift {D : Int} {i j : Nat} (n : Nat) :
    Same D (i+n) (j+n) → Same D i j := by
  induction n with
  | zero => exact fun h => h
  | succ n ih => exact fun h => ih (sameBack h)

theorem difference {D : Int} {g i j : Nat} (hij : i ≤ j)
    (h : Same D (g*j) (g*i)) : Scalar D (g*(j-i)) 1 := by
  have hs : Same D (g*(j-i) + g*i) (0 + g*i) := by
    rw [← Nat.mul_add, Nat.sub_add_cancel hij, Nat.zero_add]
    exact h
  have e := unshift (g*i) hs
  unfold Same at e
  rw [xZero, fZero, Int.sub_zero] at e
  exact e

/-! ## A finite orbit of two signed quotient coordinates -/

/-- A collision among N+1 inputs with values in [0,N). At each
inductive step, replace the last possible value by the unused image
of the final input. -/
private theorem collide (N : Nat) :
    ∀ f : Nat → Nat, (∀ i, i ≤ N → f i < N) →
      ∃ i j : Nat, i < j ∧ j ≤ N ∧ f i = f j := by
  induction N with
  | zero =>
    intro f h
    have := h 0 (by omega)
    omega
  | succ N ih =>
    intro f h
    by_cases e : ∃ i, i ≤ N ∧ f i = f (N+1)
    · obtain ⟨i, hi, he⟩ := e
      exact ⟨i, N+1, by omega, by omega, he⟩
    have avoid : ∀ i, i ≤ N → f i ≠ f (N+1) :=
      fun i hi he => e ⟨i, hi, he⟩
    let g := fun i => if f i = N then f (N+1) else f i
    have small : ∀ i, i ≤ N → g i < N := by
      intro i hi
      have h₁ := h i (by omega)
      have h₂ := h (N+1) (by omega)
      have h₃ := avoid i hi
      dsimp only [g]
      split <;> omega
    obtain ⟨i, j, hij, hj, he⟩ := ih g small
    have hi' := avoid i (by omega)
    have hj' := avoid j hj
    refine ⟨i, j, hij, by omega, ?_⟩
    dsimp only [g] at he
    split at he <;> split at he <;> omega

private def code (q x y : Int) : Int := (x % q)*q + y % q

private theorem codeBounds {q : Int} (hq : 0 < q) (x y : Int) :
    0 ≤ code q x y ∧ code q x y < q*q := by
  have hx := Int.emod_nonneg x (show q ≠ 0 by omega)
  have hx' := Int.emod_lt_of_pos x hq
  have hy := Int.emod_nonneg y (show q ≠ 0 by omega)
  have hy' := Int.emod_lt_of_pos y hq
  have hlo := Int.mul_nonneg hx (Int.le_of_lt hq)
  have hhi := Int.mul_le_mul_of_nonneg_right (show x % q ≤ q-1 by omega) (Int.le_of_lt hq)
  rw [Int.sub_mul, Int.one_mul] at hhi
  unfold code
  omega

private theorem codeLess {q x y x' y' : Int} (hq : 0 < q) (h : x % q < x' % q) :
    code q x y < code q x' y' := by
  have hy := Int.emod_lt_of_pos y hq
  have hy' := Int.emod_nonneg y' (show q ≠ 0 by omega)
  have hm := Int.mul_le_mul_of_nonneg_right
    (show x % q + 1 ≤ x' % q by omega) (Int.le_of_lt hq)
  rw [Int.add_mul, Int.one_mul] at hm
  unfold code
  omega

private theorem remDiv {q x y : Int} (h : x % q = y % q) : q ∣ x-y := by
  have hx := Int.emod_add_mul_ediv x q
  have hy := Int.emod_add_mul_ediv y q
  refine ⟨x/q - y/q, ?_⟩
  rw [Int.mul_sub]
  omega

private theorem decode {q x y x' y' : Int} (hq : 0 < q)
    (h : code q x y = code q x' y') : q ∣ x-x' ∧ q ∣ y-y' := by
  have hx : x % q = x' % q := by
    by_cases hl : x % q < x' % q
    · have he := codeLess (y := y) (y' := y') hq hl
      omega
    by_cases hr : x' % q < x % q
    · have he := codeLess (y := y') (y' := y) hq hr
      omega
    · omega
  unfold code at h
  rw [hx] at h
  exact ⟨remDiv hx, remDiv (by omega)⟩

theorem pairCollision {q : Int} (hq : 0 < q) (u v : Nat → Int) :
    ∃ i j : Nat, i < j ∧ (j : Int) ≤ q*q ∧ q ∣ u j - u i ∧ q ∣ v j - v i := by
  let f := fun i => (code q (u i) (v i)).toNat
  have hbound : ∀ i, i ≤ (q*q).toNat → f i < (q*q).toNat := by
    intro i _
    have hb := codeBounds hq (u i) (v i)
    dsimp only [f]
    omega
  obtain ⟨i, j, hij, hj, he⟩ := collide (q*q).toNat f hbound
  have h₁ := (codeBounds hq (u i) (v i)).1
  have h₂ := (codeBounds hq (u j) (v j)).1
  have hpos := Int.mul_pos hq hq
  dsimp only [f] at he
  have hc : code q (u j) (v j) = code q (u i) (v i) := by omega
  exact ⟨i, j, hij, by omega, decode hq hc⟩

/-- A common factor d in two coordinate differences can be multiplied
by q when their respective quotients agree modulo q. -/
private theorem liftDiff {d q a b u v : Int}
    (ha : a = d*u) (hb : b = d*v) (h : q ∣ u-v) :
    q*d ∣ a-b := by
  obtain ⟨w, hw⟩ := h
  refine ⟨w, ?_⟩
  rw [ha, hb, ← Int.mul_sub, hw, ← Int.mul_assoc, Int.mul_comm d q]

theorem liftRow {q d : Int} {g : Nat} (hq : 0 < q)
    (h : Scalar d g 1) :
    ∃ m : Nat, 1 ≤ m ∧ (m : Int) ≤ q*q ∧ Scalar (q*d) (g*m) 1 := by
  have coeff : ∀ i : Nat, ∃ u v : Int, X (g*i) - 1 = d*u ∧ F (g*i) = d*v := by
    intro i
    obtain ⟨⟨u, hu⟩, ⟨v, hv⟩⟩ := multiples h i
    exact ⟨u, v, hu, hv⟩
  let u := fun i => Classical.choose (coeff i)
  let v := fun i => Classical.choose (Classical.choose_spec (coeff i))
  have hc : ∀ i, X (g*i) - 1 = d*u i ∧ F (g*i) = d*v i :=
    fun i => Classical.choose_spec (Classical.choose_spec (coeff i))
  obtain ⟨i, j, hij, hj, hu, hv⟩ := pairCollision hq u v
  have hX := liftDiff (hc j).1 (hc i).1 hu
  have hF := liftDiff (hc j).2 (hc i).2 hv
  rw [show X (g*j) - 1 - (X (g*i) - 1) = X (g*j) - X (g*i) by omega] at hX
  exact ⟨j-i, by omega, by omega, difference (g := g) (i := i) (j := j)
    (by omega) ⟨hX, hF⟩⟩

/-! ## Transport to a finite recurrence -/

/-- Term at offset `n` of the homogeneous Fibonacci recurrence starting with `a` and `b`. -/
@[expose] def value (a b : Int) (n : Nat) := X n * a + F n * b

theorem valueRec (a b : Int) (n : Nat) :
    value a b (n+2) = value a b n + value a b (n+1) := by
  unfold value
  rw [recX n, fstep n, Int.add_mul, Int.add_mul]
  omega

/-- Reduction to the initial pair of a subinterval. In particular no
recurrence at its last two positions is assumed. -/
theorem atOffset {s t D i : Int} {z : Int → Int}
    (recZ : Rec s t z (carry D)) (hi : s ≤ i)
    (n : Nat) (hn : i + (n : Int) ≤ t) :
    D ∣ z (i + (n : Int)) - value (z i) (z (i+1)) n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero =>
      refine ⟨0, ?_⟩
      simp [value, xZero, fZero]
    | succ n =>
      cases n with
      | zero =>
        refine ⟨0, ?_⟩
        change z (i+1) - value (z i) (z (i+1)) 1 = D * 0
        simp [value, xOne, fOne]
      | succ n =>
        obtain ⟨a, ha⟩ := ih n (by omega) (by omega)
        obtain ⟨b, hb⟩ := ih (n+1) (by omega) (by omega)
        have he := recZ (i + (n : Int)) (by omega) (by omega)
        unfold carry at he
        rw [show i + ((n+1 : Nat) : Int) = i + (n : Int) + 1 by omega] at hb
        change D ∣ z (i + ((n+2 : Nat) : Int)) - value (z i) (z (i+1)) (n+2)
        refine ⟨a+b-bit (i + (n : Int) + 2), ?_⟩
        rw [show i + ((n+2 : Nat) : Int) = i + (n : Int) + 2 by omega,
          valueRec, Int.mul_sub, Int.mul_add D a b]
        omega

theorem fromScalar {s t D : Int} {z : Int → Int} {p : Nat}
    (recZ : Rec s t z (carry D)) (hp : Scalar D p 1) :
    ModPeriod s t D (p : Int) z := by
  intro i hi ht
  obtain ⟨c, hc⟩ := atOffset recZ hi p ht
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := hp
  unfold value at hc
  refine ⟨c + a*z i + b*z (i+1), ?_⟩
  rw [Int.mul_add D, Int.mul_add D c, ← Int.mul_assoc D a, ← Int.mul_assoc D b,
    ← ha, ← hb, Int.sub_mul, Int.one_mul]
  omega

end Period

/-- The explicit period in the unscaled case. -/
theorem modPeriodFour {s t : Int} {z : Int → Int} {h : Nat}
    (recZ : Rec s t z (carry (F h))) :
    ModPeriod s t (F h) (4*(h : Int)) z := by
  have he := Period.fromScalar recZ (Period.four h)
  rw [show ((4*h : Nat) : Int) = 4*(h : Int) by omega] at he
  exact he

/-- The lifted period is a multiple of 4h. The proof applies to
every solution of the recurrence, with no restrictions on its size. -/
theorem modPeriodMultiple {s t q : Int} {z : Int → Int} {h : Nat}
    (recZ : Rec s t z (carry (q*F h))) (hq : 0 < q) :
    ∃ m : Nat, 1 ≤ m ∧ (m : Int) ≤ q*q ∧
      ModPeriod s t (q*F h) (4*(h : Int)*(m : Int)) z := by
  obtain ⟨m, hm, hm', hrow⟩ := Period.liftRow hq (Period.four h)
  have hper := Period.fromScalar recZ hrow
  have hcast : ((4*h*m : Nat) : Int) = 4*(h : Int)*(m : Int) := by
    rw [Int.natCast_mul, show ((4*h : Nat) : Int) = 4*(h : Int) by omega]
  rw [hcast] at hper
  exact ⟨m, hm, hm', hper⟩

theorem modPeriod {s t q K : Int} {z : Int → Int} {h : Nat}
    (fr : Frame s t (q*F h) q K z) (hp : 1 ≤ h) :
    ∃ p : Int, 1 ≤ p ∧ p ≤ 4*(h : Int)*q*q ∧ ModPeriod s t (q*F h) p z := by
  obtain ⟨m, hm, hb, he⟩ := modPeriodMultiple fr.recZ fr.qpos
  have hh : 0 < 4*(h : Int) := by omega
  have hpos := Int.mul_pos hh (show 0 < (m : Int) by omega)
  have hle := Int.mul_le_mul_of_nonneg_left hb (Int.le_of_lt hh)
  rw [← Int.mul_assoc] at hle
  exact ⟨4*(h : Int)*(m : Int), by omega, hle, he⟩

end ReturnWindow
