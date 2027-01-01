/-
Copyright (c) 2026 Ran Baixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ran Baixin
-/
module

public import LeanPool.MovingModulusReturns.CarryBound

public section

/-!
# Excluding large primes using the first row of even powers of the Fibonacci matrix

The argument uses integer arithmetic and finite counting. Let `P` be the Fibonacci matrix
with rows `(0, 1)` and `(1, 1)`. Write `P^(2n) = A n * I + B n * P`.
Every such even power has determinant one.

For primes `5 < q <= p`, let `m` be the least positive index at which the first row of
`P^(2m)` returns to `(1, 0)` modulo `q`. Suppose `p` divides `m` and set `t = m / p`.
Then the residues `B (t * i)` for `0 <= i < p` are distinct modulo `q`. This is impossible
if `q < p`. For `q = p`, the map `a ↦ 5 * a + 4` on squares modulo `q` gives a contradiction.
The proof treats both cases together by showing that the residues cover every class.

The final theorem rules out a least common denominator greater than one for a pair
satisfying `Scaled d`. Constructing such a pair from an interval of local periodicity
in the original sequence is a separate step.
-/

namespace CarryBoundFinish
open CarryDescent
open CarryBound

/-- Among the values at indices zero through `n`, two coincide if all values are below `n`. -/
private theorem collide (n : Nat) :
    ∀ f : Nat → Nat, (∀ i, i ≤ n → f i < n) →
      ∃ i j : Nat, i < j ∧ j ≤ n ∧ f i = f j := by
  induction n with
  | zero =>
    intro f h
    have a := h 0 (by omega)
    omega
  | succ n ih =>
    intro f h
    by_cases e : ∃ i, i ≤ n ∧ f i = f (n+1)
    · obtain ⟨i, hi, he⟩ := e
      exact ⟨i, n+1, by omega, by omega, he⟩
    have ne : ∀ i, i ≤ n → f i ≠ f (n+1) := by
      intro i hi he
      exact e ⟨i, hi, he⟩
    let g := fun i => if f i = n then f (n+1) else f i
    have small : ∀ i, i ≤ n → g i < n := by
      intro i hi
      have h0 := h i (by omega)
      have h1 := h (n+1) (by omega)
      have h2 := ne i hi
      dsimp only [g]
      split <;> omega
    obtain ⟨i, j, hij, hj, he⟩ := ih g small
    have hi0 := ne i (by omega)
    have hj0 := ne j hj
    refine ⟨i, j, hij, by omega, ?_⟩
    dsimp only [g] at he
    split at he <;> split at he <;> omega

private theorem posNotDvd {q : Int} (hq : 5 < q) (x : Int)
    (hx : 0 < x) (hb : x < q) : ¬q ∣ x := by
  rintro ⟨k, hk⟩
  by_cases e : k ≤ 0
  · have h := Int.mul_nonneg (show 0 ≤ q by omega) (show 0 ≤ -k by omega)
    rw [Int.mul_neg] at h
    omega
  · have h := Int.mul_nonneg (show 0 ≤ q by omega) (show 0 ≤ k-1 by omega)
    rw [Int.mul_sub, Int.mul_one] at h
    omega

private def rem (q x : Int) : Nat := (x%q).toNat

private theorem remLt {q : Int} (hq : 0 < q) (x : Int) : rem q x < q.toNat := by
  have a := Int.emod_nonneg x (show q ≠ 0 by omega)
  have b := Int.emod_lt_of_pos x hq
  unfold rem
  omega

private theorem subOfRem {q x y : Int} (hq : 0 < q) (h : rem q x = rem q y) :
    q ∣ x-y := by
  have a := Int.emod_nonneg x (show q ≠ 0 by omega)
  have b := Int.emod_nonneg y (show q ≠ 0 by omega)
  have c := Int.emod_add_mul_ediv x q
  have d := Int.emod_add_mul_ediv y q
  unfold rem at h
  refine ⟨x/q-y/q, ?_⟩
  rw [Int.mul_sub]
  omega

private theorem plusD {q x y : Int} (a : q ∣ x) (b : q ∣ y) : q ∣ x+y := by
  obtain ⟨k, hk⟩ := a
  obtain ⟨l, hl⟩ := b
  exact ⟨k+l, by rw [hk, hl, Int.mul_add]⟩

private theorem minusD {q x y : Int} (a : q ∣ x) (b : q ∣ y) : q ∣ x-y := by
  obtain ⟨k, hk⟩ := a
  obtain ⟨l, hl⟩ := b
  exact ⟨k-l, by rw [hk, hl, Int.mul_sub]⟩

private theorem timesD {q x : Int} (a : q ∣ x) (y : Int) : q ∣ x*y := by
  obtain ⟨k, hk⟩ := a
  exact ⟨k*y, by rw [hk, Int.mul_assoc]⟩

/-- The first row of `P^(2n)`, also the coefficients of that matrix in the basis `I, P`. -/
@[expose] def row : Nat → Int × Int
  | 0 => (1,0)
  | n+1 =>
    let r := row n
    (r.1 + r.2, r.1 + r.2 + r.2)

/-- The coefficient of the identity matrix in `P^(2n)`, the first entry of its first row. -/
@[expose] def A (n : Nat) := (row n).1
/-- The coefficient of `P` in `P^(2n)`, the second entry of its first row. -/
@[expose] def B (n : Nat) := (row n).2

private theorem stepA (n : Nat) : A (n+1) = A n + B n := rfl
private theorem stepB (n : Nat) : B (n+1) = A n + B n + B n := rfl
private theorem firstA : A 0 = 1 := rfl
private theorem firstB : B 0 = 0 := rfl

theorem determinant (n : Nat) : A n*A n + A n*B n - B n*B n = 1 := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [stepA, stepB]
    simp only [Int.mul_add, Int.add_mul, Int.mul_comm (B n) (A n)]
    omega

private def EqualRow (q : Int) (i j : Nat) : Prop :=
  q ∣ A i - A j ∧ q ∣ B i - B j

private def NegativeRow (q : Int) (i j : Nat) : Prop :=
  q ∣ A i + A j ∧ q ∣ B i + B j

/-- Modulo `q`, the two B coordinates agree and the two A coordinates sum to minus the
common B coordinate. One matrix is the negative of the inverse of the other. -/
private def OtherRoot (q : Int) (i j : Nat) : Prop :=
  q ∣ A i + A j + B j ∧ q ∣ B i - B j

private theorem sameForward {q : Int} {i j : Nat} (h : EqualRow q i j) :
    EqualRow q (i+1) (j+1) := by
  obtain ⟨⟨k, hk⟩, ⟨l, hl⟩⟩ := h
  unfold EqualRow
  rw [stepA, stepA, stepB, stepB]
  exact ⟨⟨k+l, by rw [Int.mul_add]; omega⟩,
         ⟨k+l+l, by rw [Int.mul_add, Int.mul_add]; omega⟩⟩

private theorem sameBack {q : Int} {i j : Nat} (h : EqualRow q (i+1) (j+1)) :
    EqualRow q i j := by
  unfold EqualRow at h
  rw [stepA, stepA, stepB, stepB] at h
  obtain ⟨⟨k, hk⟩, ⟨l, hl⟩⟩ := h
  exact ⟨⟨k+k-l, by rw [Int.mul_sub, Int.mul_add]; omega⟩,
         ⟨l-k, by rw [Int.mul_sub]; omega⟩⟩

private theorem sameShift {q : Int} {i j : Nat} (n : Nat) :
    EqualRow q (i+n) (j+n) ↔ EqualRow q i j := by
  induction n with
  | zero => exact Iff.rfl
  | succ n ih => exact ⟨fun h => ih.mp (sameBack h), fun h => sameForward (ih.mpr h)⟩

private theorem sameTimes {q : Int} {n : Nat} (h : EqualRow q n 0) (k : Nat) :
    EqualRow q (n*k) 0 := by
  induction k with
  | zero =>
    rw [Nat.mul_zero]
    exact ⟨⟨0, by omega⟩, ⟨0, by omega⟩⟩
  | succ k ih =>
    have hs := (sameShift (i:=n) (j:=0) (n*k)).mpr h
    rw [Nat.zero_add, Nat.add_comm n] at hs
    rw [Nat.mul_succ]
    obtain ⟨⟨u, hu⟩, ⟨v, hv⟩⟩ := hs
    obtain ⟨⟨r, hr⟩, ⟨s, hs'⟩⟩ := ih
    exact ⟨⟨u+r, by rw [Int.mul_add]; omega⟩, ⟨v+s, by rw [Int.mul_add]; omega⟩⟩

private theorem diffReturn {q : Int} {i j : Nat} (hij : i ≤ j) (h : EqualRow q j i) :
    EqualRow q (j-i) 0 := by
  apply (sameShift (i:=j-i) (j:=0) i).mp
  rw [Nat.sub_add_cancel hij, Nat.zero_add]
  exact h

private theorem transport {q : Int} {i j : Nat} (h : OtherRoot q i j) :
    NegativeRow q (i+j) 0 := by
  induction j generalizing i with
  | zero =>
    unfold OtherRoot at h
    rw [firstB, Int.add_zero, Int.sub_zero] at h
    unfold NegativeRow
    rw [Nat.add_zero, firstB, Int.add_zero]
    exact h
  | succ j ih =>
    unfold OtherRoot at h
    rw [stepA, stepB] at h
    obtain ⟨⟨k, hk⟩, ⟨l, hl⟩⟩ := h
    rw [show i+(j+1) = i+1+j by omega]
    apply ih
    unfold OtherRoot
    rw [stepA, stepB]
    exact ⟨⟨k+l, by rw [Int.mul_add]; omega⟩,
           ⟨k+l+l, by rw [Int.mul_add, Int.mul_add]; omega⟩⟩

private theorem doubleNegative {q : Int} {n : Nat} (h : NegativeRow q n 0) :
    EqualRow q (n+n) 0 := by
  have shift : ∀ j : Nat, NegativeRow q (n+j) j := by
    intro j
    induction j with
    | zero => exact h
    | succ j ih =>
      obtain ⟨⟨k, hk⟩, ⟨l, hl⟩⟩ := ih
      change NegativeRow q (n+j+1) (j+1)
      unfold NegativeRow
      rw [stepA, stepA, stepB, stepB]
      exact ⟨⟨k+l, by rw [Int.mul_add]; omega⟩,
             ⟨k+l+l, by rw [Int.mul_add, Int.mul_add]; omega⟩⟩
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := shift n
  obtain ⟨⟨k, hk⟩, ⟨l, hl⟩⟩ := h
  exact ⟨⟨a-k, by rw [Int.mul_sub]; omega⟩,
         ⟨b-l, by rw [Int.mul_sub]; omega⟩⟩

private theorem splitRoot {q : Int} (hq : Prime q) (i j : Nat)
    (h : q ∣ B i - B j) : EqualRow q i j ∨ OtherRoot q i j := by
  have a := determinant i
  have b := determinant j
  have e : (A i-A j)*(A i+A j+B j) = (B i-B j)*(B i+B j-A i) := by
    simp only [Int.mul_add, Int.mul_sub, Int.sub_mul,
               Int.mul_comm (A j) (A i), Int.mul_comm (B j) (B i),
               Int.mul_comm (B i) (A i), Int.mul_comm (B j) (A i)]
    omega
  have prod : q ∣ (A i-A j)*(A i+A j+B j) := by
    rw [e]
    exact timesD h _
  rcases primeProduct hq prod with hr | hr
  · exact Or.inl ⟨hr, h⟩
  · exact Or.inr ⟨hr, h⟩

private theorem someReturn {q : Int} (hq : Prime q) :
    ∃ m : Nat, 0 < m ∧ EqualRow q m 0 := by
  have hq1 := hq.1
  obtain ⟨i, j, hij, _, he⟩ := collide q.toNat (fun k => rem q (B k))
    (fun k _ => remLt (by omega) _)
  have hd : q ∣ B j - B i := subOfRem (by omega) he.symm
  rcases splitRoot hq j i hd with h | h
  · exact ⟨j-i, by omega, diffReturn (by omega) h⟩
  · exact ⟨j+i+(j+i), by omega, doubleNegative (transport h)⟩

private theorem firstReturn {q : Int} (hq : Prime q) :
    ∃ m : Nat, (0 < m ∧ EqualRow q m 0) ∧
      ∀ k : Nat, 0 < k → EqualRow q k 0 → m ≤ k := by
  have small : ∀ n : Nat, 0 < n → EqualRow q n 0 →
      ∃ m : Nat, (0 < m ∧ EqualRow q m 0) ∧
        ∀ k : Nat, 0 < k → EqualRow q k 0 → m ≤ k := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro hn ret
      by_cases h : ∃ k : Nat, k < n ∧ 0 < k ∧ EqualRow q k 0
      · obtain ⟨k, hk, h0, r⟩ := h
        exact ih k hk h0 r
      · refine ⟨n, ⟨hn, ret⟩, ?_⟩
        intro k hk r
        by_cases e : k < n
        · exact False.elim (h ⟨k, e, hk, r⟩)
        · omega
  obtain ⟨m, hm, hr⟩ := someReturn hq
  exact small m hm hr

/-- Modulo `q > 5`, the negative identity cannot have an odd power equal to the identity. -/
private theorem noMinus {q : Int} {p n : Nat} (hq : 5 < q)
    (odd : p % 2 = 1) (h : EqualRow q (n*p) 0) (a : NegativeRow q n 0) : False := by
  have ht := sameTimes (doubleNegative a) (p/2)
  have hp : n*p = n + (n+n)*(p/2) := by
    calc
      _ = n*(1+2*(p/2)) :=
        congrArg (fun j : Nat => n*j) (show p = 1+2*(p/2) by omega)
      _ = n + (n+n)*(p/2) := by
        rw [Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc n 2, Nat.mul_two]
  have hs : EqualRow q n 0 := by
    apply (sameShift (i:=n) (j:=0) ((n+n)*(p/2))).mp
    rw [Nat.zero_add, ← hp]
    obtain ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ := h
    obtain ⟨⟨u, hu⟩, ⟨v, hv⟩⟩ := ht
    exact ⟨⟨x-u, by rw [Int.mul_sub]; omega⟩,
           ⟨y-v, by rw [Int.mul_sub]; omega⟩⟩
  have hd := minusD a.1 hs.1
  rw [firstA] at hd
  have two : q ∣ 2 := by
    obtain ⟨k, hk⟩ := hd
    exact ⟨k, by omega⟩
  exact posNotDvd hq 2 (by omega) (by omega) two

private theorem noOther {q : Int} {p t : Nat} (hq : 5 < q) (odd : p % 2 = 1)
    (h : EqualRow q (t*p) 0) (i j : Nat) (bad : OtherRoot q (t*i) (t*j)) : False := by
  have hp := sameTimes h (i+j)
  rw [Nat.mul_assoc t p, Nat.mul_comm p (i+j), ← Nat.mul_assoc t,
      Nat.mul_add t i j] at hp
  exact noMinus hq odd hp (transport bad)

private theorem noCollision {q : Int} {p t : Nat} (hq : Prime q) (hbig : 5 < q)
    (odd : p%2=1) (ht : 0 < t) (h : EqualRow q (t*p) 0)
    (minimal : ∀ k : Nat, 0 < k → EqualRow q k 0 → t*p ≤ k)
    {i j : Nat} (hij : i < j) (hj : j < p)
    (he : rem q (B (t*i)) = rem q (B (t*j))) : False := by
  have hd : q ∣ B (t*j) - B (t*i) := subOfRem (by omega) he.symm
  rcases splitRoot hq (t*j) (t*i) hd with hh | hh
  · have a : t*i < t*j := Nat.mul_lt_mul_of_pos_left hij ht
    have b : t*j < t*p := Nat.mul_lt_mul_of_pos_left hj ht
    have hlow := minimal (t*j-t*i) (by omega) (diffReturn (by omega) hh)
    omega
  · exact noOther hbig odd h j i hh

/-- For `q <= p`, append the target residue to the first `p` distinct residues. A collision
must involve the new entry, so the target already occurs. This works without first proving
that `q = p`. -/
private theorem covers {q : Int} {p t : Nat} (hq : Prime q) (hbig : 5 < q)
    (hle : q ≤ (p:Int)) (odd : p%2=1) (ht : 0 < t) (h : EqualRow q (t*p) 0)
    (minimal : ∀ k : Nat, 0 < k → EqualRow q k 0 → t*p ≤ k)
    (x : Int) : ∃ i : Nat, q ∣ B (t*i) - x := by
  let f := fun j => if j < p then rem q (B (t*j)) else rem q x
  have hb : ∀ j, j ≤ p → f j < p := by
    intro j _
    have h0 := remLt (show 0 < q by omega) (B (t*j))
    have h1 := remLt (show 0 < q by omega) x
    dsimp only [f]
    split <;> omega
  obtain ⟨i, j, hij, hj, he⟩ := collide p f hb
  have hi : i < p := by omega
  dsimp only [f] at he
  rw [ite_eq_left hi] at he
  by_cases hlt : j < p
  · rw [ite_eq_left hlt] at he
    exact False.elim (noCollision hq hbig odd ht h minimal hij hlt he)
  · rw [ite_eq_right hlt] at he
    exact ⟨i, subOfRem (by omega) he⟩

/-- The determinant gives `(2A + B)^2 = 4 + 5B^2`. The odd return count keeps this square
nonzero modulo `q` on the sampled orbit. -/
private theorem squareStep {q : Int} {p t : Nat} (hq : Prime q) (hbig : 5 < q)
    (odd : p%2=1) (h : EqualRow q (t*p) 0)
    (cover : ∀ x : Int, ∃ i : Nat, q ∣ B (t*i) - x)
    {a x : Int} (ha : q ∣ a - x*x) :
    ∃ y : Int, q ∣ (5*a+4) - y*y ∧ ¬ (q ∣ 5*a+4) := by
  obtain ⟨i, hi⟩ := cover x
  let n := t*i
  let y := A n + A n + B n
  have det := determinant n
  have hy : y*y = 5*(B n*B n) + 4 := by
    dsimp only [y]
    simp only [Int.mul_add, Int.add_mul, Int.mul_comm (B n) (A n)]
    omega
  have hy0 : ¬ (q ∣ y) := by
    intro he
    apply noOther hbig odd h i i
    exact ⟨he, ⟨0, by omega⟩⟩
  have hb : q ∣ B n*B n - x*x := by
    have eq : B n*B n - x*x = (B n-x)*(B n+x) := by
      rw [Int.sub_mul, Int.mul_add, Int.mul_add, Int.mul_comm x (B n)]
      omega
    rw [eq]
    exact timesD hi _
  have hs : q ∣ (5*a+4) - y*y := by
    obtain ⟨k, hk⟩ := minusD ha hb
    refine ⟨5*k, ?_⟩
    rw [Int.mul_left_comm q 5]
    omega
  refine ⟨y, hs, ?_⟩
  intro he
  have prod : q ∣ y*y := by
    obtain ⟨k, hk⟩ := minusD he hs
    exact ⟨k, by omega⟩
  exact (primeProduct hq prod).elim hy0 hy0

private def iterateSquare : Nat → Int
  | 0 => 0
  | n+1 => 5 * iterateSquare n + 4

/-- If every square maps to a nonzero square, the orbit of zero cannot return to zero.
Yet two iterates coincide modulo `q` by finite counting. Since the prime `q` exceeds five,
we can cancel the factor five at each preceding step until we obtain a return to zero. -/
private theorem impossibleSquares {q : Int} (hq : Prime q) (hbig : 5 < q)
    (step : ∀ a x : Int, q ∣ a - x*x →
      ∃ y : Int, q ∣ (5*a+4) - y*y ∧ ¬ (q ∣ 5*a+4)) : False := by
  have chain : ∀ n : Nat, ∃ x : Int, q ∣ iterateSquare n - x*x := by
    intro n
    induction n with
    | zero => exact ⟨0, ⟨0, by rw [iterateSquare]; omega⟩⟩
    | succ n ih =>
      obtain ⟨x, hx⟩ := ih
      obtain ⟨y, hy, _⟩ := step _ _ hx
      exact ⟨y, hy⟩
  have neq : ∀ n : Nat, 0 < n → ¬ (q ∣ iterateSquare n) := by
    intro n hn
    cases n with
    | zero => omega
    | succ n =>
      obtain ⟨x, hx⟩ := chain n
      obtain ⟨_, _, hy⟩ := step _ _ hx
      exact hy
  have back : ∀ i j : Nat, i < j →
      q ∣ iterateSquare j - iterateSquare i → False := by
    intro i
    induction i with
    | zero =>
      intro j hj he
      rw [iterateSquare, Int.sub_zero] at he
      exact neq j hj he
    | succ i ih =>
      intro j hj he
      cases j with
      | zero => omega
      | succ j =>
        have hp : q ∣ 5*(iterateSquare j - iterateSquare i) := by
          rw [Int.mul_sub]
          rw [iterateSquare, iterateSquare] at he
          obtain ⟨k, hk⟩ := he
          exact ⟨k, by omega⟩
        rcases primeProduct hq hp with bad | hp'
        · exact posNotDvd hbig 5 (by omega) (by omega) bad
        · exact ih j (by omega) hp'
  obtain ⟨i, j, hij, _, he⟩ := collide q.toNat (fun k => rem q (iterateSquare k))
    (fun k _ => remLt (by omega) _)
  exact back i j hij (subOfRem (by omega) he.symm)

/-- For primes `5 < q <= p`, the least positive `m` with first row `(1, 0)` modulo `q`
in `P^(2m)` is not divisible by `p`. -/
private theorem minimalNoFactor {p q : Int} (hp : Prime p) (hq : Prime q)
    (hbig : 5 < q) (hle : q ≤ p) {m : Nat} (hm : 0 < m)
    (h : EqualRow q m 0)
    (minimal : ∀ k : Nat, 0 < k → EqualRow q k 0 → m ≤ k) :
    ¬ (p ∣ (m:Int)) := by
  intro hd
  obtain ⟨k, hk⟩ := hd
  have hk0 : 0 < k := by
    by_cases h0 : 0 < k
    · exact h0
    · have hh := Int.mul_nonneg (show 0 ≤ p by omega) (show 0 ≤ -k by omega)
      rw [Int.mul_neg] at hh
      omega
  have odd : p.toNat % 2 = 1 := by
    by_cases he : p.toNat % 2 = 1
    · exact he
    · have h2 : (2:Int) ∣ p := ⟨p/2, by omega⟩
      have e := hp.2 2 (by decide) h2
      omega
  have e : m = k.toNat * p.toNat := by
    have ee : (m:Int) = ((k.toNat:Int)*(p.toNat:Int)) := by
      rw [show (k.toNat:Int)=k by omega, show (p.toNat:Int)=p by omega,
          Int.mul_comm k p]
      exact hk
    change (m:Int) = ((k.toNat*p.toNat : Nat):Int) at ee
    omega
  rw [e] at h minimal
  have cov := covers hq hbig (show q ≤ (p.toNat:Int) by omega) odd
    (show 0 < k.toNat by omega) h minimal
  exact impossibleSquares hq hbig (fun _ _ ha => squareStep hq hbig odd h cov ha)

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

/-- The first row of `P^(2n)` advances any Fibonacci recurrence modulo `q` by `2n` steps. -/
private theorem rowEquation {q : Int} {z : Int → Int} (hc : Recurrence q z) (n : Nat) :
    IRow q z (2*(n:Int)) (A n) (B n) := by
  induction n with
  | zero =>
    intro i
    rw [firstA, firstB, show i+2*((0:Nat):Int) = i by omega]
    exact ⟨0, by omega⟩
  | succ n ih =>
    have h := moveRow hc (moveRow hc ih)
    rw [stepA, stepB, show 2*((n+1:Nat):Int) = 2*(n:Int)+1+1 by omega,
        Int.add_comm (A n + B n) (B n)]
    exact h

private theorem rowReturns {q : Int} {m : Nat} (h : EqualRow q m 0) :
    Returns q (2*(m:Int)) := by
  intro z hz i
  have h0 := rowEquation hz m i
  have h1 := timesD h.1 (z i)
  have h2 := timesD h.2 (z (i+1))
  obtain ⟨k, hk⟩ := plusD (plusD h0 h1) h2
  rw [firstA, firstB, Int.sub_mul, Int.sub_mul] at hk
  exact ⟨k, by omega⟩

private theorem free24 {p : Int} (hp : Prime p) (hbig : 5 < p) : ¬ p ∣ 24 := by
  intro h
  have h' : p ∣ 3*(4*2) := h
  rcases primeProduct hp h' with h3 | h8
  · exact posNotDvd hbig 3 (by omega) (by omega) h3
  · rcases primeProduct hp h8 with h4 | h2
    · exact posNotDvd hbig 4 (by omega) (by omega) h4
    · exact posNotDvd hbig 2 (by omega) (by omega) h2

private theorem free20 {p : Int} (hp : Prime p) (hbig : 5 < p) : ¬ p ∣ 20 := by
  intro h
  have h' : p ∣ 4*5 := h
  rcases primeProduct hp h' with h4 | h5
  · exact posNotDvd hbig 4 (by omega) (by omega) h4
  · exact posNotDvd hbig 5 (by omega) (by omega) h5

/-- Prove the local return condition for prime moduli required by `CarryBound`. -/
theorem primeReturns : PrimeReturns := by
  intro p q hp hp5 hq hle
  by_cases hbig : 5 < q
  · obtain ⟨m, ⟨hm, hr⟩, hmin⟩ := firstReturn hq
    have hf := minimalNoFactor hp hq hbig hle hm hr hmin
    refine ⟨2*(m:Int), by omega, ?_, rowReturns hr⟩
    intro h
    exact (primeProduct hp h).elim (posNotDvd hp5 2 (by omega) (by omega)) hf
  · have hq1 := hq.1
    have ne4 : q ≠ 4 := by
      intro e
      have h := hq.2 2 (by decide) ⟨2, by omega⟩
      omega
    have casesQ : q=2 ∨ q=3 ∨ q=5 := by omega
    rcases casesQ with rfl | rfl | rfl
    · have h : EqualRow 2 12 0 := by unfold EqualRow; decide
      exact ⟨24, by decide, free24 hp hp5, rowReturns h⟩
    · have h : EqualRow 3 12 0 := by unfold EqualRow; decide
      exact ⟨24, by decide, free24 hp hp5, rowReturns h⟩
    · exact ⟨20, by decide, free20 hp hp5, returnMod5⟩

/-- A pair in `Scaled d` with `d > 1` forces `d` to divide `24 * 5^g` for some natural `g`. -/
theorem denominatorBound {d : Int} (hd : 1 < d) (p : Scaled d) :
    ∃ g : Nat, d ∣ 24 * (5:Int)^g :=
  initialBound primeReturns hd p

/-- Exclude large prime factors, apply integer descent and invoke the two terminal cases. -/
theorem impossible {d : Int} (hd : 1 < d) (p : Scaled d) : False :=
  closeWithPrimeReturns primeReturns hd p

/-- Every periodic pair in `Scaled d` has denominator one, and all its slope and intercept
numerators vanish. -/
theorem scaled_zero {d : Int} (p : Scaled d) :
    d = 1 ∧ (∀ i, p.z i = 0) ∧ (∀ i, p.b i = 0) := by
  have h0 := p.bounds 0
  have hd : d = 1 := by
    by_cases h : 1 < d
    · exact False.elim (impossible h p)
    · omega
  have hz : ∀ i, p.z i = 0 := by
    intro i
    have h := p.bounds i
    omega
  have hp := sharedPeriod p 1 (by intro i; rw [hz (i+1), hz i])
  refine ⟨hd, hz, ?_⟩
  intro i
  have h := p.linear i
  have h2 := hp (i+1)
  rw [show i+1+1=i+2 by omega, hp i] at h2
  rw [hp i, h2, hz i, hz (i+1)] at h
  omega

end CarryBoundFinish
