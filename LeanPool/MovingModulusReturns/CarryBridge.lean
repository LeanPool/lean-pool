/-
Copyright (c) 2026 Ran Baixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ran Baixin
-/
module

public import LeanPool.MovingModulusReturns.CarryBoundFinish

public section

/-!
# From a window of p + 2 sequence terms to a periodic pair of integer sequences

All indices are absolute. The initial scale p need not be the least common denominator
of the slopes. We reduce to that denominator after extending the window periodically.

For A096535 we bound the length of a block on which the carries have a given period.
These bounds rule out eventual periodicity of the carries. The conjecture that every
natural number occurs infinitely often in A096535 remains outside the scope of this file.
-/

namespace CarryBridge
open CarryDescent

/-- No scaled pair with exact denominator greater than one exists. -/
@[expose] def Eliminate : Prop :=
  ∀ {d : Int}, 1 < d → Scaled d → False

/-- The scaled slopes z and intercepts b have period p and satisfy the carry congruence,
the intercept recurrence and integrality at each index. Each z i lies in [0, p). -/
@[expose] def IntegerPair (p : Int) (z b : Int → Int) : Prop :=
  (∀ i, 0 ≤ z i ∧ z i < p) ∧
  (∀ i, p ∣ z i + z (i+1) - z (i+2)) ∧
  (∀ i, b i + b (i+1) - b (i+2) = 2*z i + z (i+1)) ∧
  (∀ i, p ∣ b i + i*z i) ∧
  (∀ i, z (i+p) = z i ∧ b (i+p) = b i)

/-- Factor out a positive common divisor of p, the slopes and the intercepts to obtain
a scaled pair with exact denominator d. -/
@[expose] def ReduceSpec : Prop :=
  ∀ {p : Int} {z b : Int → Int}, 0 < p → IntegerPair p z b →
    ∃ (g d : Int) (w : Scaled d), 0 < g ∧ 0 < d ∧ p = g*d ∧
      ∀ i, z i = g*w.z i ∧ b i = g*w.b i

/-- A window of p + 2 terms in which a and z obey recurrences with the same carries.
The first two values of z are differences of a at distance p and repeat after p steps. -/
@[expose] def Window (s p : Int) (a c z : Int → Int) : Prop :=
  0 < p ∧
  z s = a (s+p) - a s ∧
  z (s+1) = a (s+p+1) - a (s+1) ∧
  z (s+p) = z s ∧ z (s+p+1) = z (s+1) ∧
  ∀ i, s ≤ i → i < s+p →
    (a i + a (i+1) - a (i+2) = (i+2)*c (i+2)) ∧
    (z i + z (i+1) - z (i+2) = p*c (i+2))

/-- For positive p, the representative of i modulo p in the interval [s, s + p). -/
@[expose] def rep (s p i : Int) := s + (i-s) % p

/-- Periodically extend the slopes and scaled intercepts of a window with slopes in [0, p)
to obtain an integer pair. -/
@[expose] def ExtendSpec : Prop :=
  ∀ {s p : Int} {a c z : Int → Int}, Window s p a c z →
    (∀ i, s ≤ i → i < s+p → 0 ≤ z i ∧ z i < p) →
    IntegerPair p (fun i => z (rep s p i))
      (fun i => p*a (rep s p i) - rep s p i * z (rep s p i))

/-- Assuming elimination, a window with slopes in [0, p) starts with two zero terms of a. -/
@[expose] def WindowZeroSpec : Prop :=
  Eliminate →
    ∀ {s p : Int} {a c z : Int → Int}, Window s p a c z →
      (∀ i, s ≤ i → i < s+p → 0 ≤ z i ∧ z i < p) →
      a s = 0 ∧ a (s+1) = 0

/-- Transfer a window from a positive denominator D to scale p by matching the first two
values and propagating the identity D * z i = p * U i through all p + 2 positions. -/
@[expose] def TransferSpec : Prop :=
  ∀ {s p D : Int} {a c U : Int → Int}, 0 < p → 0 < D →
    (∀ i, s ≤ i → i < s+p →
      (a i + a (i+1) - a (i+2) = (i+2)*c (i+2)) ∧
      (U i + U (i+1) - U (i+2) = D*c (i+2)) ∧
      (0 ≤ U i ∧ U i < D)) →
    (∀ j, (j = s ∨ j = s+1) →
      U (j+p) = U j ∧ D*(a (j+p)-a j) = p*U j) →
    ∃ z : Int → Int, Window s p a c z ∧
      (∀ i, s ≤ i → i < s+p → 0 ≤ z i ∧ z i < p) ∧
      (∀ i, s ≤ i → i ≤ s+p+1 → D*z i = p*U i)

/-- Reconstruct successive pairs of slopes from two differences at distance p.
Each step subtracts p times the next carry from the sum of the current pair. -/
@[expose] def run (a c : Int → Int) (s p : Int) : Nat → Int × Int
  | 0 => (a (s+p)-a s, a (s+p+1)-a (s+1))
  | k+1 =>
    let u := run a c s p k
    (u.2, u.1+u.2-p*c (s+(k : Int)+2))

/-- Assuming elimination, if the initial terms of a are not both zero and the pair returns
after p steps, some first coordinate before the return lies outside [0, p). -/
@[expose] def DirectSpec : Prop :=
  Eliminate →
    ∀ (a c : Int → Int) (s p : Int), 0 < p →
      (∀ i, s ≤ i → i < s+p →
        a i + a (i+1) - a (i+2) = (i+2)*c (i+2)) →
      (a s ≠ 0 ∨ a (s+1) ≠ 0) →
      run a c s p p.toNat = run a c s p 0 →
      ∃ k : Nat, k < p.toNat ∧
        ((run a c s p k).1 < 0 ∨ p ≤ (run a c s p k).1)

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

private theorem mulPositiveBounds {d x P : Int} (hd : 0 < d)
    (h0 : 0 ≤ d*x) (h1 : d*x < d*P) : 0 ≤ x ∧ x < P := by
  constructor
  · by_cases he : x < 0
    · have hi := Int.mul_pos hd (show 0 < -x by omega)
      rw [Int.mul_neg] at hi
      omega
    · omega
  · by_cases he : P ≤ x
    · have hi := Int.mul_nonneg (show 0 ≤ d by omega) (show 0 ≤ x-P by omega)
      rw [Int.mul_sub] at hi
      omega
    · omega

/-- The set H consists of integers clearing every denominator of the slopes z i / p.
Its least positive member divides every element of H, since even a negative integer
has a nonnegative remainder on division by a positive integer. -/
theorem leastDenominator {p : Int} (hp : 0 < p) (z : Int → Int) :
    ∃ d : Int, 0 < d ∧ (∀ i, p ∣ d*z i) ∧
      ∀ n : Int, (∀ i, p ∣ n*z i) → d ∣ n := by
  let H := fun n : Int => ∀ i, p ∣ n*z i
  have hpH : H p := fun i => ⟨z i, rfl⟩
  obtain ⟨d, hd, hdz, hmin⟩ := minPositive H p hp hpH
  refine ⟨d, hd, hdz, ?_⟩
  intro n hn
  have h0 := Int.emod_nonneg n (show d ≠ 0 by omega)
  have h1 := Int.emod_lt_of_pos n hd
  have h2 := Int.emod_add_mul_ediv n d
  have hr : H (n%d) := by
    intro i
    obtain ⟨u, hu⟩ := hn i
    obtain ⟨v, hv⟩ := hdz i
    have hmul := congrArg (fun w : Int => w*z i) h2
    change (n%d + d*(n/d))*z i = n*z i at hmul
    rw [Int.add_mul, Int.mul_assoc d, ← Int.mul_left_comm (n/d) d, hv,
        Int.mul_left_comm (n/d) p] at hmul
    refine ⟨u-(n/d)*v, ?_⟩
    rw [Int.mul_sub]
    omega
  by_cases h : n%d = 0
  · exact ⟨n/d, by omega⟩
  · have he := hmin (n%d) (by omega) hr
    omega

/-- The least common denominator d gives a factor g of p. Divide the scaled slopes by g,
then use integrality at each index to show that g also divides the intercepts. -/
theorem reduceSpec : ReduceSpec := by
  intro p z b hp pair
  obtain ⟨hb, hc, hl, hi, hper⟩ := pair
  obtain ⟨d, hd, hdz, hden⟩ := leastDenominator hp z
  obtain ⟨g, hg0⟩ := hden p (fun i => ⟨z i, rfl⟩)
  have hg : 0 < g := by
    by_cases h : 0 < g
    · exact h
    · have hn := Int.mul_nonneg (show 0 ≤ d by omega) (show 0 ≤ -g by omega)
      rw [Int.mul_neg] at hn
      omega
  have hp' : p = g*d := by rw [hg0, Int.mul_comm d g]
  have zg : ∀ i, g ∣ z i := by
    intro i
    obtain ⟨k, hk⟩ := hdz i
    rw [hg0, Int.mul_assoc] at hk
    exact ⟨k, cancel hd hk⟩
  let r := fun i => Classical.choose (zg i)
  have hr : ∀ i, z i = g*r i := fun i => Classical.choose_spec (zg i)
  have bg : ∀ i, g ∣ b i := by
    intro i
    obtain ⟨k, hk⟩ := hi i
    rw [hr i, Int.mul_left_comm i g, hp', Int.mul_assoc g d] at hk
    refine ⟨d*k-i*r i, ?_⟩
    rw [Int.mul_sub]
    omega
  let v := fun i => Classical.choose (bg i)
  have hv : ∀ i, b i = g*v i := fun i => Classical.choose_spec (bg i)
  have hbounds : ∀ i, 0 ≤ r i ∧ r i < d := by
    intro i
    have hx := hb i
    rw [hr i, hp'] at hx
    exact mulPositiveBounds hg hx.1 hx.2
  have hcarry : ∀ i, d ∣ r i + r (i+1) - r (i+2) := by
    intro i
    obtain ⟨k, hk⟩ := hc i
    rw [hr i, hr (i+1), hr (i+2), hp', Int.mul_assoc g d] at hk
    refine ⟨k, cancel hg ?_⟩
    rw [Int.mul_sub, Int.mul_add]
    exact hk
  have hlinear : ∀ i, v i + v (i+1) - v (i+2) = 2*r i + r (i+1) := by
    intro i
    have he := hl i
    rw [hv i, hv (i+1), hv (i+2), hr i, hr (i+1)] at he
    apply cancel hg
    rw [Int.mul_sub, Int.mul_add, Int.mul_add, Int.mul_left_comm g 2]
    exact he
  have hint : ∀ i, d ∣ v i + i*r i := by
    intro i
    obtain ⟨k, hk⟩ := hi i
    rw [hv i, hr i, hp', Int.mul_assoc g d] at hk
    refine ⟨k, cancel hg ?_⟩
    rw [Int.mul_add, Int.mul_left_comm g i]
    exact hk
  have hcycle : ∀ i, r (i+p) = r i ∧ v (i+p) = v i := by
    intro i
    obtain ⟨a, c⟩ := hper i
    rw [hr (i+p), hr i] at a
    rw [hv (i+p), hv i] at c
    exact ⟨cancel hg a, cancel hg c⟩
  have hexact : ∀ n : Int, (∀ i, d ∣ n*r i) → d ∣ n := by
    intro n hn
    apply hden
    intro i
    obtain ⟨k, hk⟩ := hn i
    refine ⟨k, ?_⟩
    rw [hr i, Int.mul_left_comm n g, hk, hp', Int.mul_assoc g d]
  let w : Scaled d := {
    z := r
    b := v
    bounds := hbounds
    carry := hcarry
    linear := hlinear
    integral := hint
    periodic := ⟨p, hp, hcycle⟩
    exactDen := hexact
  }
  exact ⟨g, d, w, hg, hd, hp', fun i => ⟨hr i, hv i⟩⟩

theorem integerPair_zero {p : Int} {z b : Int → Int}
    (hp : 0 < p) (pair : IntegerPair p z b) : ∀ i, z i = 0 ∧ b i = 0 := by
  obtain ⟨g, d, w, _, _, _, hw⟩ := reduceSpec hp pair
  obtain ⟨_, hz, hb⟩ := CarryBoundFinish.scaled_zero w
  intro i
  obtain ⟨a, c⟩ := hw i
  rw [hz i] at a
  rw [hb i] at c
  constructor <;> omega

/-! ## Residue representatives and agreement at two consecutive indices -/

theorem repRange {p : Int} (hp : 0 < p) (s i : Int) :
    s ≤ rep s p i ∧ rep s p i < s+p := by
  have h0 := Int.emod_nonneg (i-s) (show p ≠ 0 by omega)
  have h1 := Int.emod_lt_of_pos (i-s) hp
  unfold rep
  omega

theorem repDiff (s p i : Int) : p ∣ i - rep s p i := by
  have h := Int.emod_add_mul_ediv (i-s) p
  refine ⟨(i-s)/p, ?_⟩
  unfold rep
  omega

theorem repCongr {p : Int} (hp : 0 < p) (s : Int) {i j : Int} (e : p ∣ i-j) :
    rep s p i = rep s p j := by
  obtain ⟨u, hu⟩ := repDiff s p i
  obtain ⟨v, hv⟩ := repDiff s p j
  obtain ⟨w, hw⟩ := e
  have ri := repRange hp s i
  have rj := repRange hp s j
  have hdiv : p ∣ (rep s p i-s) - (rep s p j-s) := by
    refine ⟨w-u+v, ?_⟩
    rw [Int.mul_add, Int.mul_sub]
    omega
  have he := same (q:=p) (by omega) (by omega) hdiv
  omega

theorem repFixed {s p i : Int} (hp : 0 < p) (h0 : s ≤ i) (h1 : i < s+p) :
    rep s p i = i := by
  have h := repRange hp s i
  obtain ⟨k, hk⟩ := repDiff s p i
  have hdiv : p ∣ (i-s)-(rep s p i-s) := ⟨k, by omega⟩
  have he := same (q:=p) (by omega) (by omega) hdiv
  omega

/-- The values at s and s + 1 agree with their translates by p. -/
@[expose] def Seam (s p : Int) (f : Int → Int) : Prop :=
  f (s+p) = f s ∧ f (s+p+1) = f (s+1)

/-- For p = 1, the index s + 1 is already the first point of the next period. -/
theorem repAgree {s p : Int} {f : Int → Int} (hp : 0 < p) (hf : Seam s p f)
    {j : Int} (lo : s ≤ j) (hi : j ≤ s+p+1) : f (rep s p j) = f j := by
  have base : ∀ n : Int, s ≤ n → n ≤ s+p → f (rep s p n) = f n := by
    intro n a b
    by_cases h : n < s+p
    · rw [repFixed hp a h]
    · have e : n = s+p := by omega
      subst n
      have he : rep s p (s+p) = rep s p s :=
        repCongr hp s ⟨1, by omega⟩
      rw [he, repFixed hp (show s ≤ s by omega) (by omega), hf.1]
  by_cases h : j ≤ s+p
  · exact base j lo h
  · have e : j = s+p+1 := by omega
    subst j
    have he : rep s p (s+p+1) = rep s p (s+1) :=
      repCongr hp s ⟨1, by omega⟩
    rw [he, base (s+1) (by omega) (by omega), hf.2]

/-- The scaled intercept at i of the line with scaled slope z i through (i, a i). -/
@[expose] def intercept (p : Int) (a z : Int → Int) (i : Int) : Int := p*a i - i*z i

/-- For positive p, extend the values of f on [s, s + p) by periodic repetition. -/
@[expose] def periodic (s p : Int) (f : Int → Int) (i : Int) : Int := f (rep s p i)

private theorem joinAt {p j : Int} {a z : Int → Int}
    (ha : z j = a (j+p)-a j) (hz : z (j+p) = z j) :
    intercept p a z (j+p) = intercept p a z j := by
  have h0 := congrArg (fun x : Int => p*x) ha
  change p*z j = p*(a (j+p)-a j) at h0
  rw [Int.mul_sub] at h0
  unfold intercept
  rw [hz, Int.add_mul]
  omega

theorem seams {s p : Int} {a c z : Int → Int} (w : Window s p a c z) :
    Seam s p z ∧ Seam s p (intercept p a z) := by
  obtain ⟨_, ha, hb, hz, hu, _⟩ := w
  refine ⟨⟨hz, hu⟩, joinAt ha hz, ?_⟩
  have he : s+p+1 = s+1+p := by omega
  rw [he] at hb hu ⊢
  exact joinAt hb hu

private theorem interceptStep {p i : Int} {a c z : Int → Int}
    (ha : a i + a (i+1) - a (i+2) = (i+2)*c (i+2))
    (hz : z i + z (i+1) - z (i+2) = p*c (i+2)) :
    intercept p a z i + intercept p a z (i+1) - intercept p a z (i+2) =
      2*z i + z (i+1) := by
  have he : p*(a i + a (i+1) - a (i+2)) =
      (i+2)*(z i+z (i+1)-z (i+2)) := by
    rw [ha, hz, Int.mul_left_comm p (i+2)]
  unfold intercept
  simp only [Int.mul_sub, Int.mul_add, Int.add_mul, Int.one_mul] at he ⊢
  omega

/-- The periodic pair identities before imposing slope bounds.
This form allows the bounds to be deduced later from extrema. -/
structure Core (p : Int) (Z B : Int → Int) : Prop where
  /-- The slopes satisfy the Fibonacci recurrence modulo p. -/
  carry : ∀ i, p ∣ Z i + Z (i+1) - Z (i+2)
  /-- The difference B i + B (i+1) - B (i+2) equals 2 * Z i + Z (i+1). -/
  linear : ∀ i, B i + B (i+1) - B (i+2) = 2*Z i + Z (i+1)
  /-- At each index i, the scaled value B i + i * Z i is divisible by p. -/
  integral : ∀ i, p ∣ B i + i*Z i
  /-- Translation by p preserves both scaled sequences. -/
  per : ∀ i, Z (i+p) = Z i ∧ B (i+p) = B i

private theorem shiftAgree {s p : Int} {f : Int → Int} (hp : 0 < p)
    (hf : Seam s p f) (i k : Int) (hk : 0 ≤ k) (hk' : k ≤ 2) :
    periodic s p f (i+k) = f (rep s p i+k) := by
  have hr := repRange hp s i
  have hd : p ∣ (i+k) - (rep s p i+k) := by
    obtain ⟨u, hu⟩ := repDiff s p i
    exact ⟨u, by omega⟩
  unfold periodic
  rw [repCongr hp s hd]
  exact repAgree hp hf (by omega) (by omega)

theorem extendCore {s p : Int} {a c z : Int → Int} (w : Window s p a c z) :
    Core p (periodic s p z) (periodic s p (intercept p a z)) := by
  have hp := w.1
  obtain ⟨sz, sb⟩ := seams w
  have step := w.2.2.2.2.2
  constructor
  · intro i
    have hr := repRange hp s i
    have he := (step _ hr.1 hr.2).2
    rw [shiftAgree hp sz i 1 (by omega) (by omega),
        shiftAgree hp sz i 2 (by omega) (by omega)]
    exact ⟨c (rep s p i+2), he⟩
  · intro i
    have hr := repRange hp s i
    have he := step _ hr.1 hr.2
    rw [shiftAgree hp sb i 1 (by omega) (by omega),
        shiftAgree hp sb i 2 (by omega) (by omega),
        shiftAgree hp sz i 1 (by omega) (by omega)]
    exact interceptStep he.1 he.2
  · intro i
    obtain ⟨k, hk⟩ := repDiff s p i
    refine ⟨a (rep s p i) + k*z (rep s p i), ?_⟩
    unfold periodic intercept
    have he := congrArg (fun v : Int => v*z (rep s p i)) hk
    change (i-rep s p i)*z (rep s p i) = p*k*z (rep s p i) at he
    rw [Int.sub_mul, Int.mul_assoc] at he
    rw [Int.mul_add]
    omega
  · intro i
    have h : rep s p (i+p) = rep s p i := repCongr hp s ⟨1, by omega⟩
    unfold periodic
    rw [h]
    exact ⟨rfl,rfl⟩

theorem extendSpec : ExtendSpec := by
  intro s p a c z w h
  have core := extendCore w
  refine ⟨?_, core.carry, core.linear, core.integral, core.per⟩
  intro i
  have hr := repRange w.1 s i
  exact h _ hr.1 hr.2

/-- The slope bounds force every term of a in the window of p + 2 terms to vanish. -/
theorem window_all_zero {s p : Int} {a c z : Int → Int} (w : Window s p a c z)
    (h : ∀ i, s ≤ i → i < s+p → 0 ≤ z i ∧ z i < p)
    (i : Int) (lo : s ≤ i) (hi : i ≤ s+p+1) : a i = 0 := by
  obtain ⟨sz, sb⟩ := seams w
  have hpair := extendSpec w h
  have he := integerPair_zero w.1 hpair i
  change z (rep s p i) = 0 ∧ intercept p a z (rep s p i) = 0 at he
  rw [repAgree w.1 sz lo hi, repAgree w.1 sb lo hi] at he
  have hb := he.2
  unfold intercept at hb
  rw [he.1] at hb
  exact cancel w.1 (show p*a i = p*0 by omega)

theorem windowZero {s p : Int} {a c z : Int → Int} (w : Window s p a c z)
    (h : ∀ i, s ≤ i → i < s+p → 0 ≤ z i ∧ z i < p) :
    a s = 0 ∧ a (s+1) = 0 := by
  have hp := w.1
  exact ⟨window_all_zero w h s (by omega) (by omega),
         window_all_zero w h (s+1) (by omega) (by omega)⟩

/-- This formulation accepts elimination as a hypothesis. The proof of windowZero
already incorporates the elimination result. -/
theorem windowZeroSpec : WindowZeroSpec := by
  intro _ s p a c z w h
  exact windowZero w h

/-! ## Reconstruction in p steps and transfer from a different denominator -/

/-- The first reconstructed coordinate after i - s steps when i is at least s. -/
@[expose] def reconstructed (a c : Int → Int) (s p i : Int) : Int :=
  (run a c s p (i-s).toNat).1

private theorem runFirst (a c : Int → Int) (s p : Int) (k : Nat) :
    reconstructed a c s p (s+(k:Int)) = (run a c s p k).1 := by
  unfold reconstructed
  rw [show (s+(k:Int)-s).toNat = k by omega]

private theorem runSecond (a c : Int → Int) (s p : Int) (k : Nat) :
    reconstructed a c s p (s+(k:Int)+1) = (run a c s p k).2 := by
  rw [show s+(k:Int)+1 = s+((k+1:Nat):Int) by omega, runFirst]
  rfl

private theorem heads (a c : Int → Int) (s p : Int) :
    reconstructed a c s p s = a (s+p)-a s ∧
    reconstructed a c s p (s+1) = a (s+p+1)-a (s+1) := by
  have h := runFirst a c s p 0
  have h' := runSecond a c s p 0
  rw [show s+((0:Nat):Int)=s by omega] at h h'
  exact ⟨h, h'⟩

theorem reconstructedStep (a c : Int → Int) (s p i : Int) (hi : s ≤ i) :
    reconstructed a c s p i + reconstructed a c s p (i+1) -
      reconstructed a c s p (i+2) = p*c (i+2) := by
  have aux : ∀ k : Nat,
      reconstructed a c s p (s+(k:Int)) + reconstructed a c s p (s+(k:Int)+1) -
        reconstructed a c s p (s+(k:Int)+2) = p*c (s+(k:Int)+2) := by
    intro k
    rw [runFirst, runSecond, show s+(k:Int)+2 = s+((k+1:Nat):Int)+1 by omega,
        runSecond]
    change (run a c s p k).1 + (run a c s p k).2 -
      ((run a c s p k).1 + (run a c s p k).2 - p*c (s+(k:Int)+2)) =
        p*c (s+((k+1:Nat):Int)+1)
    rw [show s+((k+1:Nat):Int)+1 = s+(k:Int)+2 by omega]
    omega
  have h := aux (i-s).toNat
  rw [show s+((i-s).toNat:Int) = i by omega] at h
  exact h

private theorem transferStep {D p i : Int} {U z c : Int → Int}
    (hu : U i + U (i+1) - U (i+2) = D*c (i+2))
    (hz : z i + z (i+1) - z (i+2) = p*c (i+2))
    (h0 : D*z i = p*U i) (h1 : D*z (i+1) = p*U (i+1)) :
    D*z (i+2) = p*U (i+2) := by
  have h : D*(z i+z (i+1)-z (i+2)) = p*(U i+U (i+1)-U (i+2)) := by
    rw [hz, hu, Int.mul_left_comm D p]
  simp only [Int.mul_sub, Int.mul_add] at h
  omega

/-- Propagate D * z i = p * U i and cancel the positive factor D at the end.
There is no divisibility assumption relating D and p. -/
theorem transferSpec : TransferSpec := by
  intro s p D a c U hp hd localStep seam
  let z := reconstructed a c s p
  have head : z s = a (s+p)-a s ∧ z (s+1) = a (s+p+1)-a (s+1) := heads a c s p
  have step : ∀ i, s ≤ i → z i + z (i+1) - z (i+2) = p*c (i+2) :=
    fun i hi => reconstructedStep a c s p i hi
  have a0 := seam s (Or.inl rfl)
  have a1 := seam (s+1) (Or.inr rfl)
  rw [show s+1+p=s+p+1 by omega] at a1
  have synced : ∀ k : Nat, (k:Int) ≤ p →
      D*z (s+(k:Int)) = p*U (s+(k:Int)) ∧
      D*z (s+(k:Int)+1) = p*U (s+(k:Int)+1) := by
    intro k
    induction k with
    | zero =>
      intro _
      rw [show s+((0:Nat):Int)=s by omega, head.1, head.2]
      exact ⟨a0.2, a1.2⟩
    | succ k ih =>
      intro hk
      have prev := ih (by omega)
      have he := (localStep (s+(k:Int)) (by omega) (by omega)).2.1
      have cur := transferStep he (step (s+(k:Int)) (by omega)) prev.1 prev.2
      rw [show s+((k+1:Nat):Int) = s+(k:Int)+1 by omega,
          show s+(k:Int)+1+1 = s+(k:Int)+2 by omega]
      exact ⟨prev.2, cur⟩
  have all : ∀ i, s ≤ i → i ≤ s+p+1 → D*z i = p*U i := by
    intro i hs he
    by_cases h : i ≤ s+p
    · have hh := (synced (i-s).toNat (by omega)).1
      rw [show s+((i-s).toNat:Int) = i by omega] at hh
      exact hh
    · have hh := (synced p.toNat (by omega)).2
      rw [show s+(p.toNat:Int)+1=i by omega] at hh
      exact hh
  have e0 : z (s+p) = z s := by
    apply cancel hd
    rw [all (s+p) (by omega) (by omega), all s (by omega) (by omega), a0.1]
  have e1 : z (s+p+1) = z (s+1) := by
    apply cancel hd
    rw [all (s+p+1) (by omega) (by omega), all (s+1) (by omega) (by omega), a1.1]
  refine ⟨z, ⟨hp, head.1, head.2, e0, e1, ?_⟩, ?_, all⟩
  · intro i hi hj
    exact ⟨(localStep i hi hj).1, step i hi⟩
  · intro i hi hj
    have hb := (localStep i hi hj).2.2
    have h1 := Int.mul_pos hp (show 0 < D-U i by omega)
    rw [Int.mul_sub, Int.mul_comm p D] at h1
    have h2 := Int.mul_nonneg (show 0 ≤ p by omega) hb.1
    have h := all i hi (by omega)
    exact mulPositiveBounds hd (by omega) (by omega)

theorem direct (a c : Int → Int) (s p : Int) (hp : 0 < p)
    (recA : ∀ i, s ≤ i → i < s+p →
      a i + a (i+1) - a (i+2) = (i+2)*c (i+2))
    (initial : a s ≠ 0 ∨ a (s+1) ≠ 0)
    (returns : run a c s p p.toNat = run a c s p 0) :
    ∃ k : Nat, k < p.toNat ∧ ((run a c s p k).1 < 0 ∨ p ≤ (run a c s p k).1) := by
  let z := reconstructed a c s p
  have h0 := runFirst a c s p p.toNat
  have h1 := runSecond a c s p p.toNat
  rw [show (p.toNat:Int) = p by omega, returns] at h0 h1
  have head := heads a c s p
  have w : Window s p a c z := by
    refine ⟨hp, head.1, head.2, ?_, ?_, ?_⟩
    · exact h0.trans head.1.symm
    · exact h1.trans head.2.symm
    · intro i hi hj
      exact ⟨recA i hi hj, reconstructedStep a c s p i hi⟩
  by_cases h : ∃ k : Nat, k < p.toNat ∧
      ((run a c s p k).1 < 0 ∨ p ≤ (run a c s p k).1)
  · exact h
  · have hb : ∀ i, s ≤ i → i < s+p → 0 ≤ z i ∧ z i < p := by
      intro i hi hj
      have hn : ¬ ((run a c s p (i-s).toNat).1 < 0 ∨
          p ≤ (run a c s p (i-s).toNat).1) := fun hh => h ⟨_, by omega, hh⟩
      change 0 ≤ (run a c s p (i-s).toNat).1 ∧ (run a c s p (i-s).toNat).1 < p
      omega
    obtain ⟨a0, a1⟩ := windowZero w hb
    exact False.elim (initial.elim (fun e => e a0) (fun e => e a1))

theorem directSpec : DirectSpec := by
  intro _
  exact direct

/-! ## A096535 with its prescribed initial values -/

/-- The pair of consecutive terms of A096535 at natural indices n and n + 1. -/
@[expose] def state : Nat → Int × Int :=
  Nat.rec (motive := fun _n => Int × Int) (1,1)
    (fun n v => (v.2, (v.1+v.2) % ((n:Int)+2)))

/-- The term of A096535 at a nonnegative index. Negative indices map to index zero
and play no role in the recurrence for the sequence. -/
@[expose] def seq (i : Int) : Int := (state i.toNat).1

/-- For n at least two, the carry from dividing the sum of the two preceding terms by n. -/
@[expose] def bit (n : Int) : Int := (seq (n-2) + seq (n-1)) / n

theorem initial : seq 0 = 1 ∧ seq 1 = 1 ∧ seq 2 = 0 ∧ seq 3 = 1 := by decide

theorem seqMod (i : Int) (hi : 0 ≤ i) :
    seq (i+2) = (seq i + seq (i+1)) % (i+2) := by
  unfold seq
  rw [show (i+2).toNat = i.toNat+2 by omega,
      show (i+1).toNat = i.toNat+1 by omega]
  change ((state i.toNat).1 + (state i.toNat).2) % ((i.toNat:Int)+2) =
         ((state i.toNat).1 + (state i.toNat).2) % (i+2)
  rw [show (i.toNat:Int) = i by omega]

theorem seqRec (i : Int) (hi : 0 ≤ i) :
    seq i + seq (i+1) - seq (i+2) = (i+2)*bit (i+2) := by
  unfold bit
  rw [show i+2-2=i by omega, show i+2-1=i+1 by omega, seqMod i hi]
  have e := Int.emod_add_mul_ediv (seq i + seq (i+1)) (i+2)
  omega

theorem seqBounds (i : Int) (hi : 2 ≤ i) : 0 ≤ seq i ∧ seq i < i := by
  have e := seqMod (i-2) (by omega)
  rw [show i-2+2=i by omega] at e
  rw [e]
  exact ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ (by omega)⟩

/-- Two adjacent zeros would propagate back to the prescribed pair (1, 0) at indices 1 and 2. -/
theorem noAdjacent (s : Int) (hs : 1 ≤ s) : seq s ≠ 0 ∨ seq (s+1) ≠ 0 := by
  have aux : ∀ n : Nat, seq ((n:Int)+1) ≠ 0 ∨ seq ((n:Int)+2) ≠ 0 := by
    intro n
    induction n with
    | zero => exact Or.inl (show seq 1 ≠ 0 by decide)
    | succ n ih =>
      rw [show ((n+1:Nat):Int)+1=(n:Int)+2 by omega,
          show ((n+1:Nat):Int)+2=(n:Int)+3 by omega]
      by_cases h2 : seq ((n:Int)+2) = 0
      · right
        intro h3
        have r := seqRec ((n:Int)+1) (by omega)
        rw [show (n:Int)+1+1=(n:Int)+2 by omega,
            show (n:Int)+1+2=(n:Int)+3 by omega, h2, h3] at r
        have hb : 0 ≤ seq ((n:Int)+1) ∧ seq ((n:Int)+1) < (n:Int)+3 := by
          by_cases hn : n = 0
          · subst n
            decide
          · have e := seqBounds ((n:Int)+1) (by omega)
            omega
        have hz : seq ((n:Int)+1) = 0 :=
          same (q := (n:Int)+3) hb (by omega) ⟨bit ((n:Int)+3), by omega⟩
        exact ih.elim (fun e => e hz) (fun e => e h2)
      · exact Or.inl h2
  have h := aux (s-1).toNat
  rw [show ((s-1).toNat:Int)+1 = s by omega,
      show ((s-1).toNat:Int)+2 = s+1 by omega] at h
  exact h

/-- Start from p + 2 consecutive terms of A096535. If the reconstructed pair returns after
p steps, its first coordinate lies outside [0, p) at some earlier step. -/
theorem seqDirect (s p : Int) (hs : 1 ≤ s) (hp : 0 < p)
    (returns : run seq bit s p p.toNat = run seq bit s p 0) :
    ∃ k : Nat, k < p.toNat ∧
      ((run seq bit s p k).1 < 0 ∨ p ≤ (run seq bit s p k).1) :=
  direct seq bit s p hp (fun i hi _ => seqRec i (by omega)) (noAdjacent s hs) returns

/-- A bounded window with denominator D cannot match both slopes and intercepts
of A096535 across a shift by p at both s and s + 1. -/
theorem seqTransfer {s p D : Int} {U : Int → Int}
    (hs : 1 ≤ s) (hp : 0 < p) (hd : 0 < D)
    (hu : ∀ i, s ≤ i → i < s+p →
      (U i + U (i+1) - U (i+2) = D*bit (i+2)) ∧ 0 ≤ U i ∧ U i < D)
    (he : ∀ j, (j=s ∨ j=s+1) →
      U (j+p) = U j ∧ D*(seq (j+p)-seq j) = p*U j) : False := by
  obtain ⟨z, w, hb, _⟩ := @transferSpec s p D seq bit U
    hp hd (fun i hi hj => ⟨seqRec i (by omega), hu i hi hj⟩) he
  obtain ⟨h0, h1⟩ := windowZero w hb
  exact (noAdjacent s hs).elim (fun e => e h0) (fun e => e h1)

/-! ## Bounding the slopes using the last sequence values in the window -/

private theorem finiteMax (f : Int → Int) (s : Int) (n : Nat) :
    ∃ j : Int, ∀ k : Nat, k ≤ n → f (s+(k:Int)) ≤ f j := by
  induction n with
  | zero =>
    refine ⟨s, ?_⟩
    intro k hk
    rw [show s+(k:Int) = s by omega]
    omega
  | succ n ih =>
    obtain ⟨j, hj⟩ := ih
    by_cases h : f j ≤ f (s+((n+1:Nat):Int))
    · refine ⟨s+((n+1:Nat):Int), ?_⟩
      intro k hk
      by_cases e : k = n+1
      · subst k
        omega
      · have he := hj k (by omega)
        omega
    · refine ⟨j, ?_⟩
      intro k hk
      by_cases e : k = n+1
      · subst k
        omega
      · exact hj k (by omega)

private theorem globalMax {s p : Int} (hp : 0 < p) (f : Int → Int)
    (repF : ∀ i, f i = f (rep s p i)) : ∃ j : Int, ∀ i, f i ≤ f j := by
  obtain ⟨j, hj⟩ := finiteMax f s p.toNat
  refine ⟨j, ?_⟩
  intro i
  have hr := repRange hp s i
  have he := hj (rep s p i-s).toNat (by omega)
  rw [show s+((rep s p i-s).toNat:Int) = rep s p i by omega] at he
  rw [repF i]
  exact he

private theorem triple {p : Int} {Z B : Int → Int} (core : Core p Z B) (i : Int) :
    3*(B i-Z i) - (B (i-2)-Z (i-2)) - (B (i+2)-Z (i+2)) =
      Z (i+2) + Z (i+1) + Z (i-1) - Z (i-2) := by
  have a := core.linear i
  have b := core.linear (i-1)
  have c := core.linear (i-2)
  rw [show i-1+1=i by omega, show i-1+2=i+1 by omega] at b
  rw [show i-2+1=i-1 by omega, show i-2+2=i by omega] at c
  omega

/-- For each i, the scaled line with coefficients Z i and B i agrees with the scaled
sequence at some index j at least 3 * p + 1. -/
@[expose] def Late (p : Int) (Z B : Int → Int) : Prop :=
  ∀ i, ∃ j : Int, 3*p+1 ≤ j ∧ p*seq j = B i - Z i + (j+1)*Z i

private theorem compress {p : Int} {Z B : Int → Int} (hp : 0 < p)
    (core : Core p Z B) (late : Late p Z B)
    (mn : ∃ j, ∀ i, B j - Z j ≤ B i - Z i)
    (mx : ∃ j, ∀ i, B i - Z i ≤ B j - Z j)
    (E : Int) (he : 0 ≤ E) (bound : ∀ i, -E ≤ Z i ∧ Z i ≤ p+E) :
    (∀ i, Z i < p+E) ∧ (1 ≤ E → ∀ i, -E < Z i) := by
  obtain ⟨j, hj⟩ := mn
  obtain ⟨k, hk⟩ := mx
  have lo : ∀ i, -p-4*E ≤ B i - Z i := by
    intro i
    have h0 := triple core j
    have h1 := hj (j-2)
    have h2 := hj (j+2)
    have h3 := hj i
    have a := bound (j+2)
    have b := bound (j+1)
    have c := bound (j-1)
    have d := bound (j-2)
    omega
  have upper : ∀ i, Z i < p+E := by
    intro i
    by_cases h : Z i < p+E
    · exact h
    · have hi := bound i
      have eq : Z i = p+E := by omega
      obtain ⟨n, hn, hval⟩ := late i
      have hseq := seqBounds n (by omega)
      have hmul := Int.mul_pos hp (show 0 < n-seq n by omega)
      rw [Int.mul_sub] at hmul
      have hprod := Int.mul_nonneg (show 0 ≤ n-3 by omega) he
      rw [Int.sub_mul] at hprod
      have ht := lo i
      rw [eq, Int.add_mul, Int.one_mul, Int.mul_add n, Int.mul_comm n p] at hval
      omega
  refine ⟨upper, ?_⟩
  intro he1 i
  have top : B i - Z i ≤ 3*p+4*E-3 := by
    have h0 := triple core k
    have h1 := hk (k-2)
    have h2 := hk (k+2)
    have h3 := hk i
    have a := upper (k+2)
    have b := upper (k+1)
    have c := upper (k-1)
    have d := bound (k-2)
    omega
  by_cases h : -E < Z i
  · exact h
  · have hi := bound i
    have eq : Z i = -E := by omega
    obtain ⟨n, hn, hval⟩ := late i
    have hseq := seqBounds n (by omega)
    have hmul := Int.mul_nonneg (show 0 ≤ p by omega) hseq.1
    have hprod := Int.mul_nonneg (show 0 ≤ n-3 by omega) (show 0 ≤ E-1 by omega)
    rw [Int.mul_sub, Int.mul_one, Int.sub_mul] at hprod
    rw [eq, Int.mul_neg, Int.add_mul, Int.one_mul] at hval
    omega

theorem constrain {p : Int} {Z B : Int → Int} (hp : 0 < p)
    (core : Core p Z B) (late : Late p Z B)
    (mn : ∃ j, ∀ i, B j - Z j ≤ B i - Z i)
    (mx : ∃ j, ∀ i, B i - Z i ≤ B j - Z j)
    (n : Nat) (h : ∀ i, -(n:Int) ≤ Z i ∧ Z i ≤ p+(n:Int)) :
    ∀ i, 0 ≤ Z i ∧ Z i < p := by
  induction n with
  | zero =>
    have cut := compress hp core late mn mx 0 (by omega) h
    intro i
    have a := cut.1 i
    have b := h i
    omega
  | succ n ih =>
    have cut := compress hp core late mn mx ((n+1:Nat):Int) (by omega) h
    apply ih
    intro i
    have a := cut.1 i
    have b := cut.2 (by omega) i
    omega

/-- The difference of terms at distance p, used as the scaled slope at i. -/
@[expose] def slope (p i : Int) := seq (i+p) - seq i

/-- Use the last p terms of the extended interval [s, s + 2p + 1] to realize the
scaled lines and bound their slopes. The first of these terms has index s + p + 2. -/
theorem realWindowBounds {s p : Int} (hs : 2 ≤ s) (hlate : 3*p+1 ≤ s+p+2)
    (w : Window s p seq bit (slope p)) :
    ∀ i, s ≤ i → i < s+p → 0 ≤ slope p i ∧ slope p i < p := by
  have hp := w.1
  let Z := periodic s p (slope p)
  let B := periodic s p (intercept p seq (slope p))
  have core : Core p Z B := extendCore w
  obtain ⟨sz, sb⟩ := seams w
  have rz : ∀ i, Z i = Z (rep s p i) := by
    intro i
    have hr := repRange hp s i
    dsimp only [Z, periodic]
    rw [repFixed hp hr.1 hr.2]
  have rb : ∀ i, B i = B (rep s p i) := by
    intro i
    have hr := repRange hp s i
    dsimp only [B, periodic]
    rw [repFixed hp hr.1 hr.2]
  have mn : ∃ j, ∀ i, B j - Z j ≤ B i - Z i := by
    obtain ⟨j, hj⟩ := globalMax (s:=s) hp (fun i => Z i - B i)
      (by intro i; rw [rz i, rb i])
    refine ⟨j, ?_⟩
    intro i
    have he : Z i - B i ≤ Z j - B j := hj i
    omega
  have mx : ∃ j, ∀ i, B i - Z i ≤ B j - Z j :=
    globalMax (s:=s) hp (fun i => B i - Z i) (by intro i; rw [rb i, rz i])
  have late : Late p Z B := by
    intro i
    let r := rep (s+2) p i
    have hr : s+2 ≤ r ∧ r < s+2+p := repRange hp (s+2) i
    have he : rep s p i = rep s p r := repCongr hp s (repDiff (s+2) p i)
    have hz : Z i = slope p r := by
      dsimp only [Z, periodic]
      rw [he]
      exact repAgree hp sz (by omega) (by omega)
    have hb : B i = intercept p seq (slope p) r := by
      dsimp only [B, periodic]
      rw [he]
      exact repAgree hp sb (by omega) (by omega)
    refine ⟨r+p, by omega, ?_⟩
    rw [hz, hb]
    unfold intercept
    rw [Int.add_mul, Int.one_mul, Int.add_mul]
    have hd : p*slope p r = p*seq (r+p) - p*seq r := by
      unfold slope
      rw [Int.mul_sub]
    omega
  let N := s+2*p+1
  have bounds : ∀ i, -(N.toNat:Int) ≤ Z i ∧ Z i ≤ p+(N.toNat:Int) := by
    intro i
    have hr := repRange hp s i
    have h0 := seqBounds (rep s p i) (by omega)
    have h1 := seqBounds (rep s p i+p) (by omega)
    dsimp only [Z, periodic, slope, N]
    omega
  have hb := constrain hp core late mn mx N.toNat bounds
  intro i lo hi
  have hh := hb i
  dsimp only [Z, periodic] at hh
  rw [repFixed hp lo hi] at hh
  exact hh

/-! ## The final two terms of a bounded integer Fibonacci recurrence -/

/-- The Fibonacci number of index n as an integer, with initial values zero and one. -/
@[expose] def F (n : Nat) : Int := ((CarryEnd.fibPair n).1:Int)

theorem fstep (n : Nat) : F (n+2) = F n + F (n+1) := rfl

private def mag (x : Int) := if 0 ≤ x then x else -x
private def alike (x y : Int) : Prop := (0 ≤ x ∧ 0 ≤ y) ∨ (x ≤ 0 ∧ y ≤ 0)
private def apart (x y : Int) : Prop := (0 ≤ x ∧ y ≤ 0) ∨ (x ≤ 0 ∧ 0 ≤ y)

private theorem absPositive (x : Int) : 0 ≤ mag x := by
  unfold mag
  split <;> omega

private theorem absBound {x K : Int} (h : -K ≤ x ∧ x ≤ K) : mag x ≤ K := by
  unfold mag
  split <;> omega

private theorem addLike {x y z : Int} (h : alike x y) (e : z = x+y) :
    alike y z ∧ mag z = mag x + mag y := by
  unfold alike at h ⊢
  unfold mag
  split <;> split <;> split <;> omega

private theorem subApart {x y z : Int} (h : apart x y) (e : z = x-y) :
    apart y z ∧ mag z = mag x + mag y := by
  unfold apart at h ⊢
  unfold mag
  split <;> split <;> split <;> omega

/-- Iterate forward from two consecutive terms that are both nonnegative or both
nonpositive, with at least one nonzero. -/
private theorem growForward {f : Int → Int} {l r c : Int}
    (recF : ∀ i, l ≤ i → i+2 ≤ r → f (i+2) = f i + f (i+1))
    (lc : l ≤ c) (sg : alike (f c) (f (c+1)))
    (nz : f c ≠ 0 ∨ f (c+1) ≠ 0) (n : Nat) (hn : c+(n:Int)+2 ≤ r) :
    alike (f (c+(n:Int)+1)) (f (c+(n:Int)+2)) ∧
    F n ≤ mag (f (c+(n:Int)+1)) ∧ F (n+1) ≤ mag (f (c+(n:Int)+2)) := by
  induction n with
  | zero =>
    rw [show c+((0:Nat):Int)=c by omega]
    obtain ⟨s, e⟩ := addLike sg (recF c lc (by omega))
    refine ⟨s, absPositive _, ?_⟩
    change 1 ≤ mag (f (c+2))
    rw [e]
    unfold mag
    split <;> split <;> omega
  | succ n ih =>
    obtain ⟨s, h0, h1⟩ := ih (by omega)
    have h := recF (c+(n:Int)+1) (by omega) (by omega)
    rw [show c+(n:Int)+1+2=c+(n:Int)+3 by omega,
        show c+(n:Int)+1+1=c+(n:Int)+2 by omega] at h
    obtain ⟨sg', e⟩ := addLike s h
    rw [show c+((n+1:Nat):Int)+1=c+(n:Int)+2 by omega,
        show c+((n+1:Nat):Int)+2=c+(n:Int)+3 by omega]
    refine ⟨sg', h1, ?_⟩
    rw [fstep n]
    omega

/-- Iterate backward from terms of opposite signs. After n steps the absolute value
at index c - n is at least the Fibonacci number of index n + 2. -/
private theorem growBackward {f : Int → Int} {l r c : Int}
    (recF : ∀ i, l ≤ i → i+2 ≤ r → f (i+2) = f i + f (i+1))
    (cr : c+1 ≤ r) (sg : ¬ alike (f c) (f (c+1)))
    (n : Nat) (hn : l ≤ c-(n:Int)) :
    apart (f (c-(n:Int)+1)) (f (c-(n:Int))) ∧
    F (n+1) ≤ mag (f (c-(n:Int)+1)) ∧ F (n+2) ≤ mag (f (c-(n:Int))) := by
  induction n with
  | zero =>
    rw [show c-((0:Nat):Int)=c by omega]
    change apart (f (c+1)) (f c) ∧ 1 ≤ mag (f (c+1)) ∧ 1 ≤ mag (f c)
    unfold alike at sg
    unfold apart mag
    split <;> split <;> omega
  | succ n ih =>
    obtain ⟨s, h0, h1⟩ := ih (by omega)
    have h := recF (c-(n:Int)-1) (by omega) (by omega)
    rw [show c-(n:Int)-1+2=c-(n:Int)+1 by omega,
        show c-(n:Int)-1+1=c-(n:Int) by omega] at h
    have ht : f (c-(n:Int)-1) = f (c-(n:Int)+1) - f (c-(n:Int)) := by omega
    obtain ⟨sg', e⟩ := subApart s ht
    rw [show c-((n+1:Nat):Int)+1=c-(n:Int) by omega,
        show c-((n+1:Nat):Int)=c-(n:Int)-1 by omega]
    refine ⟨sg', h1, ?_⟩
    rw [fstep (n+1), show n+1+1=n+2 by rfl]
    omega

theorem forceTail {f : Int → Int} {l r K : Int} {j : Nat}
    (hj : 2 ≤ j) (hK : K < F j) (hlen : 2*(j:Int) ≤ r-l+1)
    (bound : ∀ i, l ≤ i → i ≤ r → -K ≤ f i ∧ f i ≤ K)
    (recF : ∀ i, l ≤ i → i+2 ≤ r → f (i+2) = f i + f (i+1)) :
    f (r-1) = 0 ∧ f r = 0 := by
  let c := r-(j:Int)-1
  have hc : c = r-(j:Int)-1 := rfl
  have center : f c = 0 ∧ f (c+1) = 0 := by
    by_cases h : alike (f c) (f (c+1))
    · by_cases nz : f c ≠ 0 ∨ f (c+1) ≠ 0
      · have e := (growForward (c:=c) recF (by omega) h nz (j-1) (by omega)).2.2
        rw [show j-1+1=j by omega, show c+((j-1:Nat):Int)+2=r by omega] at e
        have b := absBound (bound r (by omega) (by omega))
        omega
      · omega
    · have e := (growBackward (c:=c) recF (by omega) h (j-2) (by omega)).2.2
      rw [show j-2+2=j by omega] at e
      have b := absBound (bound (c-((j-2:Nat):Int)) (by omega) (by omega))
      omega
  have propagate : ∀ n : Nat, n ≤ j →
      f (c+(n:Int)) = 0 ∧ f (c+(n:Int)+1) = 0 := by
    intro n
    induction n with
    | zero =>
      intro _
      rw [show c+((0:Nat):Int)=c by omega]
      exact center
    | succ n ih =>
      intro hn
      have prev := ih (by omega)
      have e := recF (c+(n:Int)) (by omega) (by omega)
      rw [show c+((n+1:Nat):Int)+1=c+(n:Int)+2 by omega,
          show c+((n+1:Nat):Int)=c+(n:Int)+1 by omega]
      exact ⟨prev.2, by omega⟩
  have ht := propagate j (by omega)
  rw [show c+(j:Int)+1=r by omega, show c+(j:Int)=r-1 by omega] at ht
  exact ht

/-! ## An explicit length bound for local periods of the carries -/

/-- The carry at k equals the carry at k + p for every k from M through N - p. -/
@[expose] def LocalPeriod (M N p : Int) : Prop :=
  ∀ k, M ≤ k → k ≤ N-p → bit k = bit (k+p)

/-- The second forward difference of A096535 at i with step p. -/
@[expose] def secondDiff (p i : Int) := seq (i+2*p) - 2*seq (i+p) + seq i

private theorem slopeStep {M N p : Int} (period : LocalPeriod M N p)
    (hp : 0 < p) (i : Int) (hi : 0 ≤ i) (lo : M ≤ i+2) (up : i+2 ≤ N-p) :
    slope p i + slope p (i+1) - slope p (i+2) = p*bit (i+2) := by
  have a := seqRec i hi
  have b := seqRec (i+p) (by omega)
  rw [show i+p+1=i+1+p by omega, show i+p+2=i+2+p by omega,
      ← period (i+2) lo up, Int.add_mul] at b
  unfold slope
  omega

private theorem secondStep {M N p : Int} (period : LocalPeriod M N p)
    (hm : 4 ≤ M) (hp : 0 < p) (i : Int) (hi : M-2 ≤ i) (he : i+2 ≤ N-2*p) :
    secondDiff p (i+2) = secondDiff p i + secondDiff p (i+1) := by
  have h0 := slopeStep period hp i (by omega) (by omega) (by omega)
  have h1 := slopeStep period hp (i+p) (by omega) (by omega) (by omega)
  rw [show i+p+1=i+1+p by omega, show i+p+2=i+2+p by omega,
      ← period (i+2) (by omega) (by omega)] at h1
  unfold slope at h0 h1
  rw [show i+p+p=i+2*p by omega, show i+1+p+p=i+1+2*p by omega,
      show i+2+p+p=i+2+2*p by omega] at h1
  unfold secondDiff
  omega

private theorem secondBound {M N p : Int} (hm : 4 ≤ M) (hp : 0 < p)
    (i : Int) (lo : M-2 ≤ i) (hi : i ≤ N-2*p) :
    -(2*N) ≤ secondDiff p i ∧ secondDiff p i ≤ 2*N := by
  have a := seqBounds i (by omega)
  have b := seqBounds (i+p) (by omega)
  have c := seqBounds (i+2*p) (by omega)
  unfold secondDiff
  omega

/-- The window argument needs only the two final second differences to vanish
to contradict local periodicity under the stated length conditions. -/
theorem noZeroTail {M N p : Int} (hm : 4 ≤ M) (hp : 0 < p)
    (hlen : 2*p ≤ N-M+1) (hN : 4*p ≤ N) (period : LocalPeriod M N p)
    (ht : secondDiff p (N-2*p-1) = 0 ∧ secondDiff p (N-2*p) = 0) : False := by
  let s := N-2*p-1
  have hs : s = N-2*p-1 := rfl
  have h0 : 2 ≤ s := by omega
  have h1 : secondDiff p s = 0 := ht.1
  have h2 : secondDiff p (s+1) = 0 := by
    rw [show s+1=N-2*p by omega]
    exact ht.2
  unfold secondDiff at h1 h2
  have win : Window s p seq bit (slope p) := by
    refine ⟨hp, rfl, ?_, ?_, ?_, ?_⟩
    · unfold slope
      rw [show s+1+p=s+p+1 by omega]
    · unfold slope
      rw [show s+p+p=s+2*p by omega]
      omega
    · unfold slope
      rw [show s+p+1+p=s+1+2*p by omega, show s+p+1=s+1+p by omega]
      omega
    · intro i a b
      exact ⟨seqRec i (by omega), slopeStep period hp i (by omega) (by omega) (by omega)⟩
  have hb := realWindowBounds h0 (by omega) win
  obtain ⟨ha, hb'⟩ := windowZero win hb
  exact (noAdjacent s (by omega)).elim (fun h => h ha) (fun h => h hb')

/-- Bound the number of terms in the inclusive interval from M to N using a Fibonacci
index j for which the corresponding Fibonacci number exceeds twice N. -/
theorem localPeriodBound {M N p : Int} {j : Nat}
    (hm : 4 ≤ M) (hp : 0 < p) (hj : 2 ≤ j) (hF : 2*N < F j)
    (period : LocalPeriod M N p) :
    N-M+1 ≤ max (4*p-4) (2*p+2*(j:Int)-3) := by
  by_cases hN : 4*p ≤ N
  · by_cases hlen : 2*p+2*(j:Int)-2 ≤ N-M+1
    · have ht := forceTail (f := secondDiff p) (l := M-2) (r := N-2*p)
        hj hF (by omega) (secondBound hm hp) (secondStep period hm hp)
      exact False.elim (noZeroTail hm hp (by omega) hN period ht)
    · omega
  · omega

private theorem fmono (n : Nat) : F n ≤ F (n+1) := by
  cases n with
  | zero => decide
  | succ k =>
    rw [fstep k]
    have h : 0 ≤ F k := by unfold F; omega
    omega

theorem fibPower (H : Nat) : (2:Int)^H ≤ F (2*H+2) := by
  induction H with
  | zero => decide
  | succ H ih =>
    have hm := fmono (2*H+2)
    rw [show 2*(H+1)+2=2*H+2+2 by omega, fstep (2*H+2), Int.pow_succ]
    omega

/-- The local repetition bound applies to any positive period p, including nonminimal ones. -/
theorem b004 {M N p : Int} {H : Nat}
    (hm : 4 ≤ M) (hp : 0 < p) (hH : 2*N < (2:Int)^H)
    (period : LocalPeriod M N p) :
    N-M+1 < max (5*p) (2*p+4*(H:Int)+5) := by
  have hf := fibPower H
  have hb := localPeriodBound (j:=2*H+2) hm hp (by omega) (by omega) period
  omega

private theorem powerDominates (H : Nat) (h : 8 ≤ H) :
    16*(H:Int) < (2:Int)^H := by
  induction H with
  | zero => omega
  | succ H ih =>
    by_cases e : H = 7
    · subst H
      decide
    · have hh := ih (by omega)
      rw [Int.pow_succ]
      omega

/-- For any M and any positive shift p, the carries at i and i + p differ for some
i at least max M 2. -/
theorem notEventuallyPeriodic (M p : Int) (hp : 0 < p) :
    ∃ i : Int, M ≤ i ∧ 2 ≤ i ∧ bit i ≠ bit (i+p) := by
  let m := max M 4
  have hm : 4 ≤ m ∧ M ≤ m := by dsimp only [m]; omega
  let H := (m+4*p+20).toNat
  have hh : (H:Int) = m+4*p+20 := by dsimp only [H]; omega
  let N := m+5*p+4*(H:Int)+5
  have hn : N = m+5*p+4*(H:Int)+5 := rfl
  have hpow := powerDominates H (by omega)
  by_cases e : ∃ i : Int, M ≤ i ∧ 2 ≤ i ∧ bit i ≠ bit (i+p)
  · exact e
  · have localP : LocalPeriod m N p := by
      intro i hi _
      by_cases eq : bit i = bit (i+p)
      · exact eq
      · exact False.elim (e ⟨i, by omega, by omega, eq⟩)
    have h := b004 (H:=H) hm.1 hp (by omega) localP
    omega

end CarryBridge
