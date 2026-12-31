/-
Copyright (c) 2026 Ran Baixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ran Baixin
-/
module

public import LeanPool.MovingModulusReturns.CarryDescent

public section

/-!
# The terminal cases and the initial denominator bound

We use the periodic integer pairs of `CarryDescent` and the Fibonacci weights of `CarryEnd`.
When passing between natural and integer remainders, we check that the representatives
lie in the interval from zero up to, but excluding, the modulus.
-/

namespace CarryBound
open CarryDescent
open CarryEnd

private theorem fpZero : fibPair 0 = (0,1) := rfl
private theorem fpStep (n : Nat) :
    fibPair (n+1) = ((fibPair n).2,(fibPair n).1+(fibPair n).2) := rfl

private theorem cancel {q m n : Int} (hq : 0 < q) (h : q*m = q*n) : m = n := by
  by_cases h1 : m < n
  · have hi := Int.mul_nonneg (show 0 ≤ q by omega) (show 0 ≤ n-m-1 by omega)
    rw [Int.mul_sub, Int.mul_sub, Int.mul_one] at hi
    omega
  · by_cases h2 : n < m
    · have hi := Int.mul_nonneg (show 0 ≤ q by omega) (show 0 ≤ m-n-1 by omega)
      rw [Int.mul_sub, Int.mul_sub, Int.mul_one] at hi
      omega
    · omega

private theorem same {q x y : Int} (hx : 0 ≤ x ∧ x < q) (hy : 0 ≤ y ∧ y < q)
    (h : q ∣ x-y) : x = y := by
  obtain ⟨k, hk⟩ := h
  by_cases hk1 : 1 ≤ k
  · have hm := Int.mul_nonneg (show 0 ≤ q by omega) (show 0 ≤ k-1 by omega)
    rw [Int.mul_sub, Int.mul_one] at hm
    omega
  · by_cases hk2 : k ≤ -1
    · have hm := Int.mul_nonneg (show 0 ≤ q by omega) (show 0 ≤ -1-k by omega)
      rw [Int.mul_sub] at hm
      omega
    · have he : k = 0 := by omega
      subst k
      omega

/-- The Fibonacci recurrence starting at `x, y`, evaluated before modular reduction. -/
@[expose] def raw (x y : Nat) : Nat → Nat
  | 0 => x
  | n+1 => (fibPair n).1*x + (fibPair n).2*y

private theorem rawStep (x y n : Nat) :
    raw x y (n+2) = raw x y n + raw x y (n+1) := by
  cases n with
  | zero => simp [raw, fpZero, fpStep]
  | succ n =>
    simp only [raw, fpStep, Nat.add_mul]
    omega

private theorem rawCongr {q : Int} {r : Int → Int} (hc : Recurrence q r)
    (i : Int) (x y : Nat) (hx : (x:Int) = r i) (hy : (y:Int) = r (i+1))
    (n : Nat) : q ∣ (raw x y n : Int) - r (i+(n:Int)) := by
  have aux : ∀ j : Nat,
      (q ∣ (raw x y j : Int) - r (i+(j:Int))) ∧
      (q ∣ (raw x y (j+1) : Int) - r (i+(j:Int)+1)) := by
    intro j
    induction j with
    | zero =>
      have hr : raw x y 1 = y := by simp [raw, fpZero]
      rw [show i+((0:Nat):Int) = i by omega, hr]
      exact ⟨⟨0, by change (x:Int) - r i = q*0; omega⟩, ⟨0, by omega⟩⟩
    | succ j ih =>
      obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := ih
      obtain ⟨c, hh⟩ := hc (i+(j:Int))
      rw [show i+((j+1:Nat):Int) = i+(j:Int)+1 by omega,
          show i+(j:Int)+1+1 = i+(j:Int)+2 by omega]
      constructor
      · exact ⟨b, hb⟩
      · refine ⟨a+b+c, ?_⟩
        rw [rawStep x y j, Int.mul_add, Int.mul_add]
        omega
  exact (aux n).1

private theorem remainderUnique {Q a : Nat} {z : Int}
    (hz : 0 ≤ z ∧ z < (Q:Int)) (hd : (Q:Int) ∣ (a:Int)-z) :
    ((a%Q : Nat) : Int) = z := by
  have hm := Nat.mod_lt a (show 0 < Q by omega)
  have he : ((a%Q : Nat) : Int) + (Q:Int)*((a/Q : Nat):Int) = (a:Int) :=
    congrArg (fun n : Nat => (n:Int)) (Nat.mod_add_div a Q)
  obtain ⟨k, hk⟩ := hd
  apply same (q := (Q:Int)) (by omega) hz
  refine ⟨k-((a/Q : Nat):Int), ?_⟩
  rw [Int.mul_sub]
  omega

private theorem residueEq {Q : Nat} {r : Int → Int}
    (hc : Recurrence (Q:Int) r) (hb : ∀ i, 0 ≤ r i ∧ r i < (Q:Int))
    (x y : Nat) (hx : (x:Int) = r 0) (hy : (y:Int) = r 1) (n : Nat) :
    (residue Q x y n : Int) = r (n:Int) := by
  cases n with
  | zero => exact hx
  | succ n =>
    have h := rawCongr hc 0 x y hx hy (n+1)
    rw [Int.zero_add] at h
    exact remainderUnique (a := raw x y (n+1)) (hb _) h

private theorem carryEq {Q : Nat} {r : Int → Int}
    (hc : Recurrence (Q:Int) r) (hb : ∀ i, 0 ≤ r i ∧ r i < (Q:Int))
    (x y : Nat) (hx : (x:Int) = r 0) (hy : (y:Int) = r 1) (j : Nat) :
    r (j:Int) + r ((j:Int)+1) - r ((j:Int)+2) = (Q:Int)*(carry Q x y j : Int) := by
  let a := residue Q x y j + residue Q x y (j+1)
  have ha : (a:Int) = r (j:Int) + r ((j:Int)+1) := by
    change (residue Q x y j : Int) + (residue Q x y (j+1) : Int) = _
    rw [residueEq hc hb x y hx hy j, residueEq hc hb x y hx hy (j+1)] <;> rfl
  have h : (Q:Int) ∣ (a:Int)-r ((j:Int)+2) := by rw [ha]; exact hc _
  have hr := remainderUnique (hb _) h
  have he : ((a%Q : Nat):Int) + (Q:Int)*((a/Q : Nat):Int) = (a:Int) :=
    congrArg (fun n : Nat => (n:Int)) (Nat.mod_add_div a Q)
  change _ = (Q:Int)*((a/Q : Nat):Int)
  omega

/-- For all natural initial values, the first coordinate returns modulo `Q` after `s` steps.
The first row suffices because the recurrence can start at any index. -/
@[expose] def ReturnRow (Q s : Nat) : Prop :=
  ∀ x y : Nat, (Q:Int) ∣ (raw x y s : Int) - (x:Int)

theorem return24 : ReturnRow 24 24 := by
  intro x y
  have f : fibPair 23 = (28657,46368) := by decide
  change (24:Int) ∣ (((fibPair 23).1*x + (fibPair 23).2*y : Nat):Int) - (x:Int)
  rw [f]
  exact ⟨1194*(x:Int) + 1932*(y:Int), by omega⟩

theorem return5 : ReturnRow 5 20 := by
  intro x y
  have f : fibPair 19 = (4181,6765) := by decide
  change (5:Int) ∣ (((fibPair 19).1*x + (fibPair 19).2*y : Nat):Int) - (x:Int)
  rw [f]
  exact ⟨836*(x:Int) + 1353*(y:Int), by omega⟩

theorem periodOfRow {Q s : Nat} {r : Int → Int}
    (hr : ReturnRow Q s) (hc : Recurrence (Q:Int) r)
    (hb : ∀ i, 0 ≤ r i ∧ r i < (Q:Int)) : ∀ i, r (i+(s:Int)) = r i := by
  intro i
  let x := (r i).toNat
  let y := (r (i+1)).toNat
  have hx : (x:Int) = r i := by have h := hb i; dsimp only [x]; omega
  have hy : (y:Int) = r (i+1) := by have h := hb (i+1); dsimp only [y]; omega
  obtain ⟨a, ha⟩ := rawCongr hc i x y hx hy s
  obtain ⟨b, hbb⟩ := hr x y
  apply same (hb _) (hb _)
  refine ⟨b-a, ?_⟩
  rw [Int.mul_sub]
  omega

theorem sharedPeriod {d : Int} (p : Scaled d) (t : Int)
    (hz : ∀ i, p.z (i+t) = p.z i) : ∀ i, p.b (i+t) = p.b i := by
  obtain ⟨m, hm, hper⟩ := p.periodic
  let u := fun i => p.b (i+t) - p.b i
  have hp : ∀ i, u (i+m) = u i := by
    intro i
    dsimp only [u]
    rw [show i+m+t=i+t+m by omega, (hper (i+t)).2, (hper i).2]
  have recu : ∀ i, u i + u (i+1) = u (i+2) := by
    intro i
    have h0 := p.linear i
    have h1 := p.linear (i+t)
    rw [show i+t+1=i+1+t by omega, show i+t+2=i+2+t by omega,
        hz i, hz (i+1)] at h1
    dsimp only [u]
    omega
  have tri : ∀ i, 3*u i = u (i-2) + u (i+2) := by
    intro i
    have e0 := recu (i-2)
    have e1 := recu (i-1)
    have e2 := recu i
    rw [show i-2+1=i-1 by omega, show i-2+2=i by omega] at e0
    rw [show i-1+1=i by omega, show i-1+2=i+1 by omega] at e1
    omega
  intro i
  have hi := nonpositive u hm hp tri i
  have hlo := nonpositive (fun j => -u j) hm
    (by intro j; change -u (j+m) = -u j; rw [hp j])
    (by intro j; change 3 * (-u j) = -u (j-2) + -u (j+2); have h := tri j; omega) i
  change -u i ≤ 0 at hlo
  dsimp only [u] at hi hlo
  omega

/-- Initial residues, a carry recurrence and two endpoint equations at modulus `Q`.
Under the hypotheses of `makePacket`, divisibility of `Q` by `d` lets us scale the initial
slope numerators by the positive integer `Q / d`. -/
structure Packet {d : Int} (p : Scaled d) (Q s : Nat) where
  /-- The initial residue at index zero for modulus `Q`. -/
  x : Nat
  /-- The initial residue at index one for modulus `Q`. -/
  y : Nat
  /-- The integer sequence used in the carry recurrence and endpoint equations. -/
  u : Nat → Int
  /-- The initial residue `x` is strictly below `Q`. -/
  hx : x < Q
  /-- The second residue `y` is strictly below `Q`. -/
  hy : y < Q
  /-- Scaling `x` by `d` gives `Q` times the slope numerator at index zero. -/
  sx : d*(x:Int) = (Q:Int)*p.z 0
  /-- Scaling `y` by `d` gives `Q` times the slope numerator at index one. -/
  sy : d*(y:Int) = (Q:Int)*p.z 1
  /-- At index `j`, the sum of two terms minus the next equals `j + 2` times the carry. -/
  step : ∀ j : Nat, u j + u (j+1) - u (j+2) = (((j+2)*carry Q x y j : Nat):Int)
  /-- From index zero to `s`, the change in `u` is the natural quotient `s / Q` times `x`. -/
  e0 : u s - u 0 = (((s/Q)*x : Nat):Int)
  /-- From index one to `s + 1`, the change in `u` is the natural quotient `s / Q` times `y`. -/
  e1 : u (s+1) - u 1 = (((s/Q)*y : Nat):Int)

private theorem unscaledIdentity {d : Int} (p : Scaled d)
    (u : Int → Int) (hu : ∀ i, p.b i + i*p.z i = d*u i) (i : Int) :
    d * (u i + u (i+1) - u (i+2)) =
      (i+2) * (p.z i + p.z (i+1) - p.z (i+2)) := by
  have h := p.linear i
  rw [Int.mul_sub d, Int.mul_add d, ← hu i, ← hu (i+1), ← hu (i+2)]
  simp only [Int.mul_sub, Int.mul_add, Int.add_mul, Int.one_mul]
  omega

theorem makePacket {Q s : Nat} {d : Int} (p : Scaled d)
    (hd : 0 < d) (hQ : 0 < Q) (hs : s = Q*(s/Q))
    (hdiv : d ∣ (Q:Int)) (row : ReturnRow Q s) : Nonempty (Packet p Q s) := by
  obtain ⟨l, hl⟩ := hdiv
  have hq : 0 < (Q:Int) := by omega
  have hp : 0 < l := by
    by_cases h : 0 < l
    · exact h
    · have hneg := Int.mul_nonneg (show 0 ≤ d by omega) (show 0 ≤ -l by omega)
      rw [Int.mul_neg] at hneg
      omega
  have hl' : l*d = (Q:Int) := by rw [Int.mul_comm]; exact hl.symm
  let r := fun i => l * p.z i
  have hb : ∀ i, 0 ≤ r i ∧ r i < (Q:Int) := by
    intro i
    have hz := p.bounds i
    have ha := Int.mul_pos hp (show 0 < d-p.z i by omega)
    rw [Int.mul_sub] at ha
    exact ⟨Int.mul_nonneg (by omega) hz.1, by dsimp only [r]; omega⟩
  have hc : Recurrence (Q:Int) r := by
    intro i
    obtain ⟨k, hk⟩ := p.carry i
    refine ⟨k, ?_⟩
    dsimp only [r]
    rw [← Int.mul_add, ← Int.mul_sub, hk, ← Int.mul_assoc, hl']
  let x := (r 0).toNat
  let y := (r 1).toNat
  have hx : (x:Int) = r 0 := by have h := hb 0; dsimp only [x]; omega
  have hy : (y:Int) = r 1 := by have h := hb 1; dsimp only [y]; omega
  let u := fun i => Classical.choose (p.integral i)
  have hu : ∀ i, p.b i + i*p.z i = d*u i :=
    fun i => Classical.choose_spec (p.integral i)
  have hz : ∀ i, p.z (i+(s:Int)) = p.z i := by
    intro i
    exact cancel hp (periodOfRow row hc hb i)
  have hbp := sharedPeriod p (s:Int) hz
  have diff : ∀ i, u (i+(s:Int)) - u i = ((s/Q:Nat):Int) * r i := by
    intro i
    have ha := hu (i+(s:Int))
    rw [hbp i, hz i, Int.add_mul] at ha
    have hi := hu i
    have hh : d * (u (i+(s:Int)) - u i) = (s:Int)*p.z i := by
      rw [Int.mul_sub]
      omega
    have hss : (s:Int) = (Q:Int)*((s/Q:Nat):Int) :=
      congrArg (fun n : Nat => (n:Int)) hs
    apply cancel hd
    rw [hh, hss, hl]
    dsimp only [r]
    rw [Int.mul_assoc (d*l), Int.mul_assoc d l, Int.mul_left_comm l ((s/Q:Nat):Int)]
  refine ⟨{
    x := x
    y := y
    u := fun n => u (n:Int)
    hx := by have h := hb 0; omega
    hy := by have h := hb 1; omega
    sx := ?_
    sy := ?_
    step := ?_
    e0 := ?_
    e1 := ?_
  }⟩
  · rw [hx]
    dsimp only [r]
    rw [← Int.mul_assoc, ← hl]
  · rw [hy]
    dsimp only [r]
    rw [← Int.mul_assoc, ← hl]
  · intro j
    have hstep := unscaledIdentity p u hu (j:Int)
    have eq : (Q:Int) * (u (j:Int) + u ((j:Int)+1) - u ((j:Int)+2)) =
        ((j:Int)+2) * (r (j:Int) + r ((j:Int)+1) - r ((j:Int)+2)) := by
      dsimp only [r]
      rw [← hl', Int.mul_assoc l d, hstep, ← Int.mul_add l, ← Int.mul_sub l,
          Int.mul_left_comm l ((j:Int)+2)]
    rw [carryEq hc hb x y hx hy j, Int.mul_left_comm ((j:Int)+2) (Q:Int)] at eq
    exact cancel hq eq
  · have he := diff 0
    rw [Int.zero_add, ← hx] at he
    exact he
  · have he := diff 1
    rw [Int.add_comm 1, ← hy] at he
    exact he

/-- Advance the homogeneous Fibonacci recurrence by `r` steps from the pair `u j, u (j+1)`. -/
@[expose] def back (u : Nat → Int) (j : Nat) : Nat → Int
  | 0 => u j
  | r+1 => ((fibPair r).1:Int)*u j + ((fibPair r).2:Int)*u (j+1)

private theorem backOne {d : Int} {p : Scaled d} {Q s : Nat}
    (a : Packet p Q s) (j r : Nat) :
    back a.u j (r+1) = back a.u (j+1) r +
      (((j+2)*carry Q a.x a.y j : Nat):Int) * ((fibPair r).1:Int) := by
  cases r with
  | zero => simp [back, fpZero]
  | succ k =>
    let x := ((fibPair k).1:Int)
    let y := ((fibPair k).2:Int)
    let c := (((j+2)*carry Q a.x a.y j : Nat):Int)
    have he : y * (a.u j + a.u (j+1) - a.u (j+2)) = y*c :=
      congrArg (fun v : Int => y*v) (a.step j)
    rw [Int.mul_sub, Int.mul_add] at he
    change y*a.u j + (x+y)*a.u (j+1) =
      x*a.u (j+1) + y*a.u (j+2) + c*y
    rw [Int.add_mul, Int.mul_comm c y]
    omega

/-- Each shift of the initial pair adds the next carry term to the sum `weighted`. -/
theorem expand {d : Int} {p : Scaled d} {Q s : Nat}
    (a : Packet p Q s) (offset : Nat) :
    back a.u 0 (s+offset) =
      back a.u s offset + (weighted Q s a.x a.y offset s : Int) := by
  have inv : ∀ j : Nat, j ≤ s →
      back a.u 0 (s+offset) =
      back a.u j (s-j+offset) + (weighted Q s a.x a.y offset j : Int) := by
    intro j
    induction j with
    | zero =>
      intro _
      simp [weighted]
    | succ j ih =>
      intro h
      have hprev := ih (by omega)
      have hstep := backOne a j (s-1-j+offset)
      rw [show s-1-j+offset+1 = s-j+offset by omega] at hstep
      rw [hprev, hstep, show s-(j+1)+offset = s-1-j+offset by omega, weighted]
      change _ = back a.u (j+1) (s-1-j+offset) +
        ((weighted Q s a.x a.y offset j : Int) +
          (((j+2)*carry Q a.x a.y j : Nat):Int) * ((fibPair (s-1-j+offset)).1:Int))
      omega
  simpa using inv s (by omega)

theorem packet24 {d : Int} {p : Scaled d} (a : Packet p 24 24) :
    boundary24 a.x a.y 0 (a.u 0) (a.u 1) := by
  have e0 := expand a 0
  have e1 := expand a 1
  have f0 : fibPair 23 = (28657,46368) := by decide
  have f1 : fibPair 24 = (46368,75025) := by decide
  have h0 : back a.u 0 24 = 28657*a.u 0 + 46368*a.u 1 := by
    change ((fibPair 23).1:Int)*a.u 0 + ((fibPair 23).2:Int)*a.u 1 = _
    rw [f0] <;> rfl
  have h1 : back a.u 0 25 = 46368*a.u 0 + 75025*a.u 1 := by
    change ((fibPair 24).1:Int)*a.u 0 + ((fibPair 24).2:Int)*a.u 1 = _
    rw [f1] <;> rfl
  have b1 : back a.u 24 1 = a.u 25 := by simp [back, fpZero]
  rw [h0] at e0
  rw [h1, b1] at e1
  have b0 : back a.u 24 0 = a.u 24 := rfl
  rw [b0] at e0
  have hx := a.e0
  have hy := a.e1
  clear b1 b0 h0 h1
  rw [show 24+1=25 by rfl] at hy
  unfold boundary24
  simp only [Int.zero_mul, Int.add_zero]
  change 28656*a.u 0 + 46368*a.u 1 =
      (((24/24)*a.x + weighted 24 24 a.x a.y 0 24 : Nat):Int) ∧
    46368*a.u 0 + 75024*a.u 1 =
      (((24/24)*a.y + weighted 24 24 a.x a.y 1 24 : Nat):Int)
  omega

theorem packet5 {d : Int} {p : Scaled d} (a : Packet p 5 20) :
    boundary5 a.x a.y 0 (a.u 0) (a.u 1) := by
  have e0 := expand a 0
  have e1 := expand a 1
  have f0 : fibPair 19 = (4181,6765) := by decide
  have f1 : fibPair 20 = (6765,10946) := by decide
  have h0 : back a.u 0 20 = 4181*a.u 0 + 6765*a.u 1 := by
    change ((fibPair 19).1:Int)*a.u 0 + ((fibPair 19).2:Int)*a.u 1 = _
    rw [f0] <;> rfl
  have h1 : back a.u 0 21 = 6765*a.u 0 + 10946*a.u 1 := by
    change ((fibPair 20).1:Int)*a.u 0 + ((fibPair 20).2:Int)*a.u 1 = _
    rw [f1] <;> rfl
  have b1 : back a.u 20 1 = a.u 21 := by simp [back, fpZero]
  rw [h0] at e0
  rw [h1, b1] at e1
  have b0 : back a.u 20 0 = a.u 20 := rfl
  rw [b0] at e0
  have hx := a.e0
  have hy := a.e1
  clear b1 b0 h0 h1
  rw [show 20+1=21 by rfl] at hy
  unfold boundary5
  simp only [Int.zero_mul, Int.add_zero]
  change 4180*a.u 0 + 6765*a.u 1 =
      (((20/5)*a.x + weighted 5 20 a.x a.y 0 20 : Nat):Int) ∧
    6765*a.u 0 + 10945*a.u 1 =
      (((20/5)*a.y + weighted 5 20 a.x a.y 1 20 : Nat):Int)
  omega

/-- Supply the endpoint data required by the descent argument in `CarryDescent`. -/
theorem endpointSource : EndpointSource := by
  intro d p hd h
  rcases h with h | h
  · obtain ⟨a⟩ := makePacket (Q:=24) (s:=24) p (by omega) (by decide) (by decide) h return24
    exact ⟨a.x, a.y, a.u 0, a.u 1, Or.inl ⟨a.hx, a.hy, packet24 a, a.sx, a.sy⟩⟩
  · subst d
    obtain ⟨a⟩ := makePacket (Q:=5) (s:=20) p (by omega) (by decide) (by decide) (by decide) return5
    exact ⟨a.x, a.y, a.u 0, a.u 1, Or.inr ⟨a.hx, a.hy, packet5 a, a.sx, a.sy⟩⟩

theorem impossibleBounded {d : Int} (p : Scaled d) (hd : 1 < d)
    (h : ∃ g : Nat, d ∣ 24 * (5:Int)^g) : False :=
  fromBound endpointSource d hd p h

/-! ## Elementary divisibility

We define primality by positive divisors to keep the proof independent of Mathlib.
For Euclid's lemma, choose the least positive `x` for which `p` divides `x * b` and
apply division with remainder.
-/

/-- An integer greater than one whose only positive divisor greater than one is itself. -/
@[expose] def Prime (p : Int) : Prop := 1 < p ∧ ∀ a : Int, 1 < a → a ∣ p → a = p

private theorem trans {d m n : Int} (a : d ∣ m) (b : m ∣ n) : d ∣ n := by
  obtain ⟨u, hu⟩ := a
  obtain ⟨v, hv⟩ := b
  exact ⟨u*v, by rw [hv, hu, Int.mul_assoc]⟩

private theorem posFactor {n a b : Int} (hn : 0 < n) (ha : 0 < a)
    (e : n = a*b) : 0 < b := by
  by_cases h : 0 < b
  · exact h
  · have h0 := Int.mul_nonneg (show 0 ≤ a by omega) (show 0 ≤ -b by omega)
    rw [Int.mul_neg] at h0
    omega

private theorem divBound {n a : Int} (hn : 0 < n) (ha : 0 < a)
    (h : a ∣ n) : a ≤ n := by
  obtain ⟨b, e⟩ := h
  have hb := posFactor hn ha e
  have hm := Int.mul_nonneg (show 0 ≤ a by omega) (show 0 ≤ b-1 by omega)
  rw [Int.mul_sub, Int.mul_one] at hm
  omega

private theorem minNat (P : Nat → Prop) (n : Nat) (hn : P n) :
    ∃ m : Nat, P m ∧ ∀ k : Nat, P k → m ≤ k := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : ∃ k : Nat, k < n ∧ P k
    · obtain ⟨k, hk, hp⟩ := h
      exact ih k hk hp
    · refine ⟨n, hn, ?_⟩
      intro k hp
      by_cases hk : k < n
      · exact False.elim (h ⟨k, hk, hp⟩)
      · omega

private theorem minPositive (P : Int → Prop) (n : Int) (hn : 0 < n) (hp : P n) :
    ∃ m : Int, 0 < m ∧ P m ∧ ∀ k : Int, 0 < k → P k → m ≤ k := by
  let R := fun k : Nat => 0 < (k:Int) ∧ P (k:Int)
  have r : R n.toNat := by
    dsimp only [R]
    rw [show (n.toNat:Int) = n by omega]
    exact ⟨hn, hp⟩
  obtain ⟨m, ⟨hm, hpm⟩, hmin⟩ := minNat R n.toNat r
  refine ⟨(m:Int), hm, hpm, ?_⟩
  intro k hk hpk
  have rk : R k.toNat := by
    dsimp only [R]
    rw [show (k.toNat:Int) = k by omega]
    exact ⟨hk, hpk⟩
  have h := hmin k.toNat rk
  omega

theorem primeFactor {n : Int} (hn : 1 < n) : ∃ p, Prime p ∧ p ∣ n := by
  obtain ⟨p, hp, ⟨hp1, hpn⟩, hmin⟩ :=
    minPositive (fun a => 1 < a ∧ a ∣ n) n (by omega) ⟨hn, ⟨1, by omega⟩⟩
  refine ⟨p, ⟨hp1, ?_⟩, hpn⟩
  intro a ha h
  have h1 := hmin a (by omega) ⟨ha, trans h hpn⟩
  have h2 := divBound hp (by omega) h
  omega

theorem largestPrime {n : Int} (hn : 1 < n) :
    ∃ p, Prime p ∧ p ∣ n ∧ ∀ q, Prime q → q ∣ n → q ≤ p := by
  obtain ⟨r, hr, hd⟩ := primeFactor hn
  have le := divBound (show 0 < n by omega) (show 0 < r by have := hr.1; omega) hd
  let P := fun k : Int => Prime (n+1-k) ∧ (n+1-k) ∣ n
  have base : P (n+1-r) := by
    dsimp only [P]
    rw [show n+1-(n+1-r) = r by omega]
    exact ⟨hr, hd⟩
  obtain ⟨m, hm, ⟨hp, hp'⟩, hmin⟩ := minPositive P (n+1-r) (by omega) base
  refine ⟨n+1-m, hp, hp', ?_⟩
  intro q hq hqn
  have hpos := hq.1
  have hle := divBound (show 0 < n by omega) (show 0 < q by omega) hqn
  have pq : P (n+1-q) := by
    dsimp only [P]
    rw [show n+1-(n+1-q) = q by omega]
    exact ⟨hq, hqn⟩
  have h1 := hmin (n+1-q) (by omega) pq
  omega

theorem primeProduct {p a b : Int} (hp : Prime p) (h : p ∣ a*b) : p ∣ a ∨ p ∣ b := by
  have hp1 := hp.1
  obtain ⟨x, hx, hw, hmin⟩ :=
    minPositive (fun z : Int => p ∣ z*b) p (by omega) ⟨b, rfl⟩
  have div : ∀ z : Int, p ∣ z*b → x ∣ z := by
    intro z hz
    have h0 := Int.emod_nonneg z (show x ≠ 0 by omega)
    have h1 := Int.emod_lt_of_pos z hx
    have h2 := Int.emod_add_mul_ediv z x
    have h3 : p ∣ (z%x)*b := by
      obtain ⟨k, hk⟩ := hz
      obtain ⟨l, hl⟩ := hw
      have hh : (z%x)*b + (z/x)*(x*b) = z*b := by
        have hh0 := congrArg (fun w : Int => w*b) h2
        change (z%x + x*(z/x))*b = z*b at hh0
        rw [Int.add_mul, Int.mul_assoc x, ← Int.mul_left_comm (z/x) x b] at hh0
        exact hh0
      refine ⟨k-(z/x)*l, ?_⟩
      rw [hl, Int.mul_left_comm (z/x) p] at hh
      rw [Int.mul_sub]
      omega
    by_cases he : z%x = 0
    · exact ⟨z/x, by omega⟩
    · have hl := hmin (z%x) (by omega) h3
      omega
  by_cases hn : x = 1
  · right
    subst x
    simpa using hw
  · have e := hp.2 x (by omega) (div p ⟨b, rfl⟩)
    subst x
    exact Or.inl (div a h)

private theorem notOne {p : Int} (hp : Prime p) : ¬ p ∣ 1 := by
  intro h
  have hp1 := hp.1
  have hi := divBound (show (0:Int)<1 by decide) (show 0 < p by omega) h
  omega

/-! ## Combining returns for prime moduli into returns for composite moduli

If the same shift `s` gives a return modulo both `a` and `b`, then `b * s` gives a return
modulo `a * b` for positive `a` and `b`. This also covers prime powers because the two
moduli may share factors.
-/

/-- Every Fibonacci recurrence modulo `d` repeats its values modulo `d` after a shift of `s`. -/
@[expose] def Returns (d s : Int) : Prop :=
  ∀ z : Int → Int, Recurrence d z → ∀ i, d ∣ z (i+s) - z i

private theorem weaker {a b x : Int} (h : a*b ∣ x) : a ∣ x := by
  obtain ⟨k, hk⟩ := h
  exact ⟨b*k, by rw [hk, Int.mul_assoc]⟩

theorem repeatReturn {d s : Int} (h : Returns d s) (k : Int) (hk : 0 ≤ k) :
    Returns d (k*s) := by
  have aux : ∀ n : Nat, Returns d ((n:Int)*s) := by
    intro n
    induction n with
    | zero =>
      intro z hz i
      refine ⟨0, ?_⟩
      rw [show i+((0:Nat):Int)*s = i by omega]
      omega
    | succ n ih =>
      intro z hz i
      obtain ⟨a, ha⟩ := ih z hz i
      obtain ⟨b, hb⟩ := h z hz (i+(n:Int)*s)
      refine ⟨a+b, ?_⟩
      rw [show ((n+1:Nat):Int) = (n:Int)+1 by omega, Int.add_mul, Int.one_mul,
          ← Int.add_assoc, Int.mul_add]
      omega
  have h0 := aux k.toNat
  rw [show (k.toNat:Int)=k by omega] at h0
  exact h0

theorem liftReturn {a b s : Int} (ha : 0 < a) (hb : 0 < b)
    (pa : Returns a s) (pb : Returns b s) : Returns (a*b) (b*s) := by
  intro z hz i
  have ca : Recurrence a z := fun j => weaker (hz j)
  let w := fun j => Classical.choose (pa z ca j)
  have hw : ∀ j, z (j+s) - z j = a*w j := fun j => Classical.choose_spec (pa z ca j)
  have cw : Recurrence b w := by
    intro j
    obtain ⟨u, hu⟩ := hz j
    obtain ⟨v, hv⟩ := hz (j+s)
    rw [show j+s+1=j+1+s by omega, show j+s+2=j+2+s by omega] at hv
    refine ⟨v-u, cancel ha ?_⟩
    rw [Int.mul_sub a, Int.mul_add a, ← hw j, ← hw (j+1), ← hw (j+2),
        ← Int.mul_assoc a b, Int.mul_sub (a*b)]
    omega
  have walk : ∀ n : Nat, a*b ∣ z (i+(n:Int)*s) - z i - a*((n:Int)*w i) := by
    intro n
    induction n with
    | zero =>
      refine ⟨0, ?_⟩
      simp
    | succ n ih =>
      obtain ⟨k, hk⟩ := ih
      obtain ⟨l, hl⟩ := repeatReturn pb (n:Int) (by omega) w cw i
      have he := hw (i+(n:Int)*s)
      have hh : a*w (i+(n:Int)*s) - a*w i = a*b*l := by
        rw [← Int.mul_sub, hl, Int.mul_assoc]
      refine ⟨k+l, ?_⟩
      rw [show ((n+1:Nat):Int)=(n:Int)+1 by omega, Int.add_mul, Int.one_mul,
          ← Int.add_assoc i, Int.add_mul, Int.one_mul, Int.mul_add a, Int.mul_add (a*b)]
      omega
  obtain ⟨k, hk⟩ := walk b.toNat
  rw [show (b.toNat:Int)=b by omega, ← Int.mul_assoc a b] at hk
  exact ⟨k+w i, by rw [Int.mul_add]; omega⟩

private theorem divideReturn {d n s : Int} (hd : 0 < d) (h : d ∣ n)
    (hs : Returns n s) (hn : 0 < n) : Returns d s := by
  obtain ⟨l, hl⟩ := h
  have hp := posFactor hn hd hl
  intro z hz i
  let r := fun j => l*z j
  have hr : Recurrence n r := by
    intro j
    obtain ⟨k, hk⟩ := hz j
    refine ⟨k, ?_⟩
    dsimp only [r]
    rw [← Int.mul_add, ← Int.mul_sub, hk, ← Int.mul_assoc l d, Int.mul_comm l d, ← hl]
  obtain ⟨k, hk⟩ := hs r hr i
  refine ⟨k, cancel hp ?_⟩
  dsimp only [r] at hk
  rw [Int.mul_sub, hk, hl, Int.mul_comm d l, Int.mul_assoc]

/-- The least common denominator of the slopes divides every uniform return shift modulo `d`. -/
theorem forces {d s : Int} (p : Scaled d) (hs : Returns d s) : d ∣ s := by
  apply denominator_dvd_zperiod p s
  intro i
  exact same (p.bounds _) (p.bounds _) (hs p.z p.carry i)

private theorem extendProduct {n p K : Int} (hn : 0 < n) (hp : Prime p)
    (_hK : 0 < K) (base : Returns n K) (r : Int) (hr : 0 < r)
    (factors : ∀ q, Prime q → q ∣ r →
      ∃ a : Int, 0 < a ∧ ¬p ∣ a ∧ Returns q (K*a)) :
    ∃ k : Int, 0 < k ∧ ¬p ∣ k ∧ Returns (n*r) ((K*k)*r) := by
  have aux : ∀ m : Nat, ∀ b : Int, b = (m:Int) → 0 < b →
      (∀ q, Prime q → q ∣ b →
       ∃ a : Int, 0 < a ∧ ¬p ∣ a ∧ Returns q (K*a)) →
      ∃ k : Int, 0 < k ∧ ¬p ∣ k ∧ Returns (n*b) ((K*k)*b) := by
    intro m
    induction m using Nat.strongRecOn with
    | ind m ih =>
      intro b hm hb hf
      by_cases h1 : b = 1
      · rw [h1]
        exact ⟨1, by omega, notOne hp, by simpa using base⟩
      obtain ⟨q, hq, c, hc⟩ := primeFactor (show 1 < b by omega)
      have hq1 := hq.1
      have hc0 := posFactor hb (show 0 < q by omega) hc
      have hc1 : c < b := by
        have hmul := Int.mul_pos (show 0 < q-1 by omega) hc0
        rw [Int.sub_mul, Int.one_mul] at hmul
        omega
      have cb : c ∣ b := ⟨q, by rw [hc, Int.mul_comm]⟩
      obtain ⟨k, hk, hpk, pnk⟩ := ih c.toNat (by omega) c (by omega) hc0
        (fun a ha hca => hf a ha (trans hca cb))
      obtain ⟨l, hl, hpl, pql⟩ := hf q hq ⟨c, hc⟩
      have sn : Returns (n*c) ((K*(k*l))*c) := by
        have hs := repeatReturn pnk l (by omega)
        rw [← Int.mul_assoc l, Int.mul_comm l (K*k), Int.mul_assoc K k l] at hs
        exact hs
      have sq : Returns q ((K*(k*l))*c) := by
        have hs := repeatReturn pql (k*c) (Int.mul_nonneg (by omega) (by omega))
        rw [Int.mul_comm (k*c), ← Int.mul_assoc (K*l), Int.mul_assoc K l k,
            Int.mul_comm l k] at hs
        exact hs
      have hret := liftReturn (Int.mul_pos hn hc0) (show 0 < q by omega) sn sq
      refine ⟨k*l, Int.mul_pos hk hl, ?_, ?_⟩
      · intro h
        exact (primeProduct hp h).elim hpk hpl
      · rw [hc, Int.mul_comm q c, ← Int.mul_assoc n c]
        rw [Int.mul_comm q, Int.mul_assoc (K*(k*l)) c q] at hret
        exact hret
  exact aux r.toNat r (by omega) hr factors

/-- Cancel the cofactor of `n` in `d` to obtain a multiple of `n` of the form `K * k`
with `k` not divisible by `p`. The divisor `n` may be composite. -/
theorem necessaryFactor {d n p K : Int} (hd : 0 < d) (z : Scaled d)
    (hn : 0 < n) (hnd : n ∣ d) (hp : Prime p)
    (hK : 0 < K) (base : Returns n K)
    (localPeriods : ∀ q, Prime q → q ∣ d →
      ∃ a : Int, 0 < a ∧ ¬p ∣ a ∧ Returns q (K*a)) :
    ∃ k : Int, ¬p ∣ k ∧ n ∣ K*k := by
  obtain ⟨r, hr⟩ := hnd
  have hr0 := posFactor hd hn hr
  have rd : r ∣ d := ⟨n, by rw [hr, Int.mul_comm]⟩
  obtain ⟨k, _, hk, ret⟩ := extendProduct hn hp hK base r hr0
    (fun q hq hqr => localPeriods q hq (trans hqr rd))
  rw [← hr] at ret
  obtain ⟨u, hu⟩ := forces z ret
  refine ⟨k, hk, u, cancel hr0 ?_⟩
  rw [Int.mul_comm r (K*k), hu, hr, Int.mul_comm n r, Int.mul_assoc r n u]

private def IRow (d : Int) (z : Int → Int) (n a b : Int) : Prop :=
  ∀ i, d ∣ z (i+n) - (a*z i + b*z (i+1))

private theorem moveRow {d n a b : Int} {z : Int → Int}
    (h : Recurrence d z) (f : IRow d z n a b) : IRow d z (n+1) b (a+b) := by
  intro i
  obtain ⟨k, hk⟩ := f (i+1)
  obtain ⟨l, hl⟩ := h i
  rw [show i+1+n = i+(n+1) by omega, show i+1+1 = i+2 by omega] at hk
  have hz : b*z (i+2) = b*z i + b*z (i+1) - b*(d*l) := by
    calc
      _ = b*(z i + z (i+1) - d*l) :=
        congrArg (fun w : Int => b*w) (show z (i+2) = z i + z (i+1) - d*l by omega)
      _ = _ := by rw [Int.mul_sub, Int.mul_add]
  refine ⟨k-b*l, ?_⟩
  rw [Int.mul_sub d, Int.mul_left_comm d b, Int.add_mul]
  omega

private theorem row24Int {d : Int} {z : Int → Int} (h : Recurrence d z) :
    IRow d z 24 28657 46368 := by
  have h1 : IRow d z 1 0 1 := by
    intro i
    exact ⟨0, by omega⟩
  exact (moveRow h (moveRow h (moveRow h (moveRow h (moveRow h (moveRow h
          (moveRow h (moveRow h (moveRow h (moveRow h (moveRow h (moveRow h
            (moveRow h (moveRow h (moveRow h (moveRow h (moveRow h (moveRow h
              (moveRow h (moveRow h (moveRow h (moveRow h (moveRow h h1)))))))))))))))))))))))

private theorem row20Int {d : Int} {z : Int → Int} (h : Recurrence d z) :
    IRow d z 20 4181 6765 := by
  have h1 : IRow d z 1 0 1 := by
    intro i
    exact ⟨0, by omega⟩
  exact (moveRow h (moveRow h (moveRow h (moveRow h (moveRow h
          (moveRow h (moveRow h (moveRow h (moveRow h (moveRow h
            (moveRow h (moveRow h (moveRow h (moveRow h (moveRow h
              (moveRow h (moveRow h (moveRow h (moveRow h h1)))))))))))))))))))

theorem return144 : Returns 144 24 := by
  intro z hz i
  obtain ⟨k, hk⟩ := row24Int hz i
  exact ⟨k+199*z i+322*z (i+1), by omega⟩

theorem returnMod5 : Returns 5 20 := by
  intro z hz i
  obtain ⟨k, hk⟩ := row20Int hz i
  exact ⟨k+836*z i+1353*z (i+1), by omega⟩

private theorem prime2 : Prime 2 := by
  refine ⟨by decide, ?_⟩
  intro a ha h
  have hi := divBound (show (0:Int) < 2 by decide) (show 0 < a by omega) h
  omega

private theorem prime3 : Prime 3 := by
  refine ⟨by decide, ?_⟩
  intro a ha h
  have hi := divBound (show (0:Int) < 3 by decide) (show 0 < a by omega) h
  by_cases e : a = 2
  · subst a
    obtain ⟨k, hk⟩ := h
    omega
  · omega

private theorem smallPrime {q : Int} (hq : Prime q) (hb : q ≤ 5) :
    q = 2 ∨ q = 3 ∨ q = 5 := by
  have h1 := hq.1
  by_cases e : q = 4
  · have h := hq.2 2 (by decide) ⟨2, by omega⟩
    omega
  · omega

private theorem smallReturn {q : Int} (hq : Prime q) (hb : q ≤ 5) : Returns q 120 := by
  rcases smallPrime hq hb with e | e | e
  · subst q
    exact divideReturn (by decide) (show (2:Int) ∣ 144 by decide)
      (repeatReturn return144 5 (by decide)) (by decide)
  · subst q
    exact divideReturn (by decide) (show (3:Int) ∣ 144 by decide)
      (repeatReturn return144 5 (by decide)) (by decide)
  · subst q
    exact repeatReturn returnMod5 6 (by decide)

/-- Every prime divisor of `d` is at most five. -/
@[expose] def Small (d : Int) : Prop := ∀ q : Int, Prime q → q ∣ d → q ≤ 5

/-- The fixed shift 120 excludes both 9 and 16 as divisors without computing a least period. -/
theorem exponentCaps {d : Int} (hd : 0 < d) (p : Scaled d) (sm : Small d) :
    ¬ (9 ∣ d) ∧ ¬ (16 ∣ d) := by
  have base := repeatReturn return144 5 (by decide)
  constructor
  · intro h9
    have b9 : Returns 9 120 :=
      divideReturn (by decide) (show (9:Int) ∣ 144 by decide) base (by decide)
    obtain ⟨k, hk, u, hu⟩ := necessaryFactor hd p (by decide) h9 prime3 (by decide) b9
      (fun q hq hqd => ⟨1, by decide, notOne prime3, smallReturn hq (sm q hq hqd)⟩)
    exact hk ⟨u-13*k, by omega⟩
  · intro h16
    have b16 : Returns 16 120 :=
      divideReturn (by decide) (show (16:Int) ∣ 144 by decide) base (by decide)
    obtain ⟨k, hk, u, hu⟩ := necessaryFactor hd p (by decide) h16 prime2 (by decide) b16
      (fun q hq hqd => ⟨1, by decide, notOne prime2, smallReturn hq (sm q hq hqd)⟩)
    exact hk ⟨u-7*k, by omega⟩

private theorem smallNoFive {d : Int} (hd : 0 < d) (sm : Small d)
    (h5 : ¬ (5 ∣ d)) (h9 : ¬ (9 ∣ d)) (h16 : ¬ (16 ∣ d)) : d ∣ 24 := by
  have odd : ∀ r : Int, 0 < r → r ∣ d → ¬ (2 ∣ r) → r = 1 ∨ r = 3 := by
    intro r hr rd ho
    by_cases he : r = 1
    · exact Or.inl he
    obtain ⟨q, hq, qr⟩ := primeFactor (show 1 < r by omega)
    have qd := trans qr rd
    have eq : q = 3 := by
      rcases smallPrime hq (sm q hq qd) with h | h | h
      · subst q
        exact False.elim (ho qr)
      · exact h
      · subst q
        exact False.elim (h5 qd)
    subst q
    obtain ⟨a, ha⟩ := qr
    have ha0 : 0 < a := by omega
    by_cases e : a = 1
    · right
      omega
    have ar : a ∣ r := ⟨3, by omega⟩
    obtain ⟨s, hs, sa⟩ := primeFactor (show 1 < a by omega)
    have sr := trans sa ar
    have sd := trans sr rd
    rcases smallPrime hs (sm s hs sd) with h | h | h
    · subst s
      exact False.elim (ho sr)
    · subst s
      obtain ⟨k, hk⟩ := sa
      exact False.elim (h9 (trans (show (9:Int) ∣ r from ⟨k, by omega⟩) rd))
    · subst s
      exact False.elim (h5 sd)
  by_cases h2 : 2 ∣ d
  · obtain ⟨a, ha⟩ := h2
    by_cases ha2 : 2 ∣ a
    · obtain ⟨b, hb⟩ := ha2
      by_cases hb2 : 2 ∣ b
      · obtain ⟨c, hc⟩ := hb2
        have hco : ¬ (2 ∣ c) := by
          intro h
          obtain ⟨k, hk⟩ := h
          exact h16 ⟨k, by omega⟩
        rcases odd c (by omega) ⟨8, by omega⟩ hco with h | h
        · exact ⟨3, by omega⟩
        · exact ⟨1, by omega⟩
      · rcases odd b (by omega) ⟨4, by omega⟩ hb2 with h | h
        · exact ⟨6, by omega⟩
        · exact ⟨2, by omega⟩
    · rcases odd a (by omega) ⟨2, by omega⟩ ha2 with h | h
      · exact ⟨12, by omega⟩
      · exact ⟨4, by omega⟩
  · rcases odd d hd ⟨1, by omega⟩ h2 with h | h
    · exact ⟨24, by omega⟩
    · exact ⟨8, by omega⟩

theorem smallBound {d : Int} (hd : 0 < d) (p : Scaled d) (sm : Small d) :
    ∃ g : Nat, d ∣ 24 * (5:Int)^g := by
  have aux : ∀ n : Nat, ∀ b : Int, b = (n:Int) → 0 < b → Small b →
      ¬ (9 ∣ b) → ¬ (16 ∣ b) → ∃ g : Nat, b ∣ 24 * (5:Int)^g := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro b he hb hs h9 h16
      by_cases h5 : 5 ∣ b
      · obtain ⟨c, hc⟩ := h5
        have cb : c ∣ b := ⟨5, by omega⟩
        obtain ⟨g, k, hk⟩ := ih c.toNat (by omega) c (by omega) (by omega)
          (fun q hq hqc => hs q hq (trans hqc cb))
          (fun h => h9 (trans h cb)) (fun h => h16 (trans h cb))
        refine ⟨g+1, k, ?_⟩
        rw [Int.pow_succ, ← Int.mul_assoc, hk, hc, Int.mul_comm (c*k) 5, Int.mul_assoc]
      · exact ⟨0, by simpa using smallNoFive hb hs h5 h9 h16⟩
  have caps := exponentCaps hd p sm
  exact aux d.toNat d (by omega) hd sm caps.1 caps.2

/-- For primes `p > 5` and `q <= p`, some positive return shift modulo `q` is not divisible
by `p`. This suffices to exclude large prime factors without computing exact periods, their
least common multiple or orders modulo higher prime powers. -/
@[expose] def PrimeReturns : Prop :=
  ∀ (p q : Int), Prime p → 5 < p → Prime q → q ≤ p →
    ∃ m : Int, 0 < m ∧ ¬ (p ∣ m) ∧ Returns q m

theorem excludeLarge (localLaw : PrimeReturns) {d : Int} (hd : 1 < d)
    (z : Scaled d) : Small d := by
  obtain ⟨p, hp, hpd, hmax⟩ := largestPrime hd
  by_cases h : 5 < p
  · obtain ⟨K, hK, hfree, hbase⟩ := localLaw p p hp h hp (by omega)
    have aux : ∀ q : Int, Prime q → q ∣ d →
        ∃ l : Int, 0 < l ∧ ¬ p ∣ l ∧ Returns q (K*l) := by
      intro q hq hqd
      obtain ⟨l, hl, hf, hqret⟩ := localLaw p q hp h hq (hmax q hq hqd)
      exact ⟨l, hl, hf, repeatReturn hqret K (by omega)⟩
    obtain ⟨k, hk, hm⟩ := necessaryFactor (by omega) z (by omega) hpd hp hK hbase aux
    exact False.elim ((primeProduct hp hm).elim hfree hk)
  · intro q hq hqd
    have hi := hmax q hq hqd
    omega

theorem initialBound (localLaw : PrimeReturns) {d : Int} (hd : 1 < d) (p : Scaled d) :
    ∃ g : Nat, d ∣ 24 * (5:Int)^g :=
  smallBound (by omega) p (excludeLarge localLaw hd p)

theorem closeWithPrimeReturns (localLaw : PrimeReturns) {d : Int} (hd : 1 < d)
    (p : Scaled d) : False :=
  impossibleBounded p hd (initialBound localLaw hd p)

end CarryBound
