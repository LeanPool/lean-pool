/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Range
public import LeanPool.SunFourSquareCubic.A273568Axis
public import LeanPool.SunFourSquareCubic.A273568Sieve
public import LeanPool.SunFourSquareCubic.A273568Witnesses

/-! # Verified -/

@[expose] public section

/- Core -/
namespace Rotation273568

/-- The good condition used in the verified argument. -/
def Good (n : ℕ) : Prop :=
  ∃ w x y z : ℤ, w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = (n : ℤ) ∧ 0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z ∧
    ∃ m : ℕ, w + x + 2 * y - 4 * z = 2 * (m : ℤ) ^ 3

theorem lift (n m : ℕ) (t a b c : ℤ)
    (ht : t = 2 * (m : ℤ) ^ 3)
    (hn : t ^ 2 + a ^ 2 + b ^ 2 + c ^ 2 = 22 * (n : ℤ))
    (dw : 22 ∣ t - a - 2 * b + 4 * c) (dx : 22 ∣ t + a - 4 * b - 2 * c)
    (dy : 22 ∣ 2 * t + 4 * a + b + c) (dz : 22 ∣ -4 * t + 2 * a - b + c)
    (hs : 0 ≤ t - a - 2 * b + 4 * c ∨ 0 ≤ t + a - 4 * b - 2 * c)
    (hy : 0 ≤ 2 * t + 4 * a + b + c) (hz : 0 ≤ -4 * t + 2 * a - b + c) : Good n := by
  obtain ⟨w,hw⟩ := dw
  obtain ⟨x,hx⟩ := dx
  obtain ⟨y,hyy⟩ := dy
  obtain ⟨z,hzz⟩ := dz
  have hnorm : 484 * (w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2) = 484 * (n : ℤ) := by
    calc
      _ = (22 * w) ^ 2 + (22 * x) ^ 2 + (22 * y) ^ 2 + (22 * z) ^ 2 := by ring
      _ = 484 * (n : ℤ) := by
        rw [← hw, ← hx, ← hyy, ← hzz]
        linear_combination 22 * hn
  have he : w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = (n : ℤ) := by omega
  have hd : w + x + 2 * y - 4 * z = 2 * (m : ℤ) ^ 3 := by omega
  rcases hs with hw' | hx'
  · refine ⟨x,w,y,z,?_,by omega,by omega,by omega,m,by omega⟩
    rwa [add_comm (x ^ 2) (w ^ 2)]
  · exact ⟨w,x,y,z,he,by omega,by omega,by omega,m,hd⟩


/-- Sufficient conditions used by the rational rotation tests.
    The last two coordinates of the ternary vector have matching parity. -/
theorem of_rotation (n m : ℕ) (t a b c C : ℤ)
    (ht : t = 2 * (m : ℤ) ^ 3) (ht0 : 0 ≤ t)
    (hn : t ^ 2 + a ^ 2 + b ^ 2 + c ^ 2 = 22 * (n : ℤ))
    (ha : 2 ∣ a) (hbc : 2 ∣ b + c)
    (dw : 11 ∣ t - a - 2 * b + 4 * c) (dx : 11 ∣ t + a - 4 * b - 2 * c)
    (hs : 0 ≤ -a - 2 * b + 4 * c ∨ 0 ≤ a - 4 * b - 2 * c)
    (hy : 0 ≤ 4 * a + b + c) (hz : 0 ≤ 2 * a - b + c)
    (hC : 0 < C) (hr : (C * t) ^ 2 ≤ a ^ 2 + b ^ 2 + c ^ 2)
    (he : 16 * (a ^ 2 + b ^ 2 + c ^ 2) ≤ (C * (2 * a - b + c)) ^ 2) : Good n := by
  have hsq : (C * (4 * t)) ^ 2 ≤ (C * (2 * a - b + c)) ^ 2 := by
    rw [show (C * (4 * t)) ^ 2 = 16 * (C * t) ^ 2 by ring]
    omega
  have hsign : 4 * t ≤ 2 * a - b + c := by
    by_contra! h
    have hu := mul_lt_mul_of_pos_left h hC
    have hv := mul_nonneg hC.le hz
    have hp := mul_pos (sub_pos.mpr hu) (show 0 < C * (4 * t) + C * (2 * a - b + c) by omega)
    rw [show (C * (4 * t) - C * (2 * a - b + c)) * (C * (4 * t) + C * (2 * a - b + c)) =
      (C * (4 * t)) ^ 2 - (C * (2 * a - b + c)) ^ 2 by ring] at hp
    omega
  apply lift n m t a b c ht hn <;> omega


/-- Each shifted bit corresponds to a witness of the original equations. -/
theorem shifted_bit (n m : ℕ) (y z d b s : ℤ)
    (hs : s = (m : ℤ) ^ 3 - y + 2 * z)
    (hb : b = 2 * s ^ 2 + y ^ 2 + z ^ 2)
    (hn : (n : ℤ) = b + 2 * d ^ 2)
    (hs0 : 0 ≤ s) (hy : 0 ≤ y) (hz : 0 ≤ z) (hd : 0 ≤ d) :
    Good n := by
  refine ⟨s - d,s + d,y,z,?_,by omega,hy,hz,m,by omega⟩
  rw [hn, hb]
  ring

theorem scale (n : ℕ) (h : Good n) : Good (64 * n) := by
  obtain ⟨w,x,y,z,hs,hx,hy,hz,m,hm⟩ := h
  refine ⟨8 * w,8 * x,8 * y,8 * z,?_,by omega,by omega,by omega,2 * m,?_⟩
  · push_cast
    rw [← hs]
    ring
  · push_cast
    linear_combination 8 * hm

theorem reduction (T B : ℕ)
    (small : ∀ n ≤ T, ¬ 64 ∣ n → Good n)
    (evenCore : ∀ n : ℕ, T < n → ¬ 64 ∣ n → n % 2 = 0 → Good n)
    (oddTail : ∀ n : ℕ, B ≤ n → n % 2 = 1 → Good n) :
    (∀ n : ℕ, Good n) ↔ (∀ n : ℕ, T < n → n < B → n % 2 = 1 → Good n) := by
  constructor
  · exact fun h n _ _ _ => h n
  intro gap n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases h0 : n = 0
    · subst n
      exact ⟨0,0,0,0,by norm_num,by norm_num,by norm_num,by norm_num,0,by norm_num⟩
    by_cases h64 : 64 ∣ n
    · obtain ⟨a, ha⟩ := h64
      exact ha.symm ▸ scale a (ih a (by omega))
    by_cases hsmall : n ≤ T
    · exact small n hsmall h64
    by_cases hev : n % 2 = 0
    · exact evenCore n (by omega) h64 hev
    by_cases hB : B ≤ n
    · exact oddTail n hB (by omega)
    exact gap n (by omega) (by omega) (by omega)


/-- The three inputs supplied by the external computations and the cycle
argument. The two ranges meet at the same threshold. -/
theorem assemble
    (evenCore : ∀ n : ℕ, ¬ 64 ∣ n → n % 2 = 0 → Good n)
    (oddFinite : ∀ n : ℕ, n ≤ 100000000000 → n % 2 = 1 → Good n)
    (oddCycles : ∀ n : ℕ, 100000000000 < n → n % 2 = 1 → Good n) :
    ∀ n : ℕ, ∃ w x y z : ℤ, w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = (n : ℤ) ∧
      0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z ∧ ∃ m : ℕ, w + x + 2 * y - 4 * z = 2 * (m : ℤ) ^ 3 := by
  have small : ∀ n ≤ 100000000000, ¬ 64 ∣ n → Good n := by
    intro n hn h64
    by_cases he : n % 2 = 0
    · exact evenCore n h64 he
    · exact oddFinite n hn (by omega)
  apply (reduction 100000000000 100000000001 small
    (fun n _ h64 he => evenCore n h64 he)
    (fun n hn ho => oddCycles n hn ho)).mpr
  intro n h₁ h₂ _
  omega

end Rotation273568

namespace Sun273568
open Rotation273568

theorem provided_witness (n : ℕ) (h : n ∈ records.map wn) : Good n := by
  obtain ⟨k,hk,rfl⟩ := List.mem_map.mp h
  have htest := List.all_eq_true.mp records_ok k hk
  simp only [witnessTest,Bool.and_eq_true,beq_iff_eq] at htest
  exact ⟨ww k,wx k,wy k,wz k,htest.1,by unfold wx; omega,
    by unfold wy; omega,by unfold wz; omega,wm k,htest.2⟩

/-- The start condition used in the verified argument. -/
def Start (N : ℕ) (v : Vec) : Prop :=
  dot v v = (N : ℤ) ∧ Primitive v.1 v.2.1 v.2.2 ∧
  v.1 % 2 = 0 ∧ v.2.1 % 2 = 1 ∧ v.2.2 % 2 = 1

lemma sq_four (x : ℤ) : x ^ 2 % 4 = x % 2 := by
  rw [sq, Int.mul_emod]
  have h : x % 4 = 0 ∨ x % 4 = 1 ∨ x % 4 = 2 ∨ x % 4 = 3 := by omega
  rcases h with h|h|h|h <;> rw [h] <;> norm_num <;> omega

theorem make_start (N : ℕ) (h4 : N % 4 = 2) : ∃ v, Start N v := by
  obtain ⟨x,y,z,hn,h⟩ := primitive_two_mod_four N h4
  have hx := sq_four x
  have hy := sq_four y
  have hz := sq_four z
  by_cases e : x % 2 = 0
  · exact ⟨(x,y,z),by simpa only [dot,sq] using hn,h,e,by dsimp; omega,by dsimp; omega⟩
  by_cases e' : y % 2 = 0
  · refine ⟨(y,x,z),?_,fun q hq u v w => h q hq v u w,e',by dsimp; omega,by dsimp; omega⟩
    simp only [dot,← sq]
    omega
  · refine ⟨(z,x,y),?_,fun q hq u v w => h q hq v w u,by dsimp; omega,
      by dsimp; omega,by dsimp; omega⟩
    simp only [dot,← sq]
    omega

theorem start_large (n : ℕ) (hn : 100000000000 < n) (ho : n % 2 = 1) :
    ∃ (m N : ℕ) (v : Vec), 1 ≤ m ∧ m ≤ 45 ∧ m % 11 ≠ 0 ∧ Pattern (Root n m) ∧
      131205 < N ∧ (8 * (2 * (m : ℤ) ^ 3)) ^ 2 ≤ (N : ℤ) ∧
      (2 * (m : ℤ) ^ 3) ^ 2 + (N : ℤ) = 22 * (n : ℤ) ∧ Start N v := by
  obtain ⟨m,h1,h2,h3,hp⟩ := residue_coverage n
  let N := 22 * n - 4 * m ^ 6
  have hm : m ^ 6 ≤ 45 ^ 6 := Nat.pow_le_pow_left h2 _
  have h4 : N % 4 = 2 := by dsimp [N]; omega
  obtain ⟨v,hv⟩ := make_start N h4
  have hN : (N : ℤ) + 4 * (m : ℤ) ^ 6 = 22 * (n : ℤ) := by
    exact_mod_cast (show N + 4 * m ^ 6 = 22 * n by dsimp [N]; omega)
  have hL : 256 * (m : ℤ) ^ 6 ≤ (N : ℤ) := by
    exact_mod_cast (show 256 * m ^ 6 ≤ N by dsimp [N]; omega)
  refine ⟨m,N,v,h1,h2,h3,hp,by dsimp [N]; omega,?_,?_,hv⟩
  · convert hL using 1
    ring
  · linear_combination hN

theorem close_walk {α : Type} [Finite α] (f : α → α) (a : α) :
    ∃ v : ℤ → α, ∀ i, f (v i) = v (i + 1) := by
  let u (j : ℕ) := f^[j] a
  have h := not_injective_infinite_finite u
  unfold Function.Injective at h
  push Not at h
  obtain ⟨i,j,e,ne⟩ := h
  have hp : ∃ b d : ℕ, 0 < d ∧ u (b + d) = u b := by
    rcases lt_or_gt_of_ne ne with lt|gt
    · exact ⟨i,j - i,by omega,by rw [show i + (j - i) = j by omega,e]⟩
    · exact ⟨j,i - j,by omega,by rw [show j + (i - j) = i by omega,e]⟩
  obtain ⟨b,d,hd,eb⟩ := hp
  let r (x : ℤ) := (x % (d : ℤ)).toNat
  refine ⟨fun x => u (b + r x),?_⟩
  intro x
  have hd' : 0 < (d : ℤ) := by omega
  have h0 := Int.emod_nonneg x hd'.ne'
  have h1 := Int.emod_lt_of_pos x hd'
  have h2 : (x + 1) % (d : ℤ) = (x % (d : ℤ) + 1) % d := by rw [Int.emod_add_emod]
  have step : f (u (b + r x)) = u (b + r x + 1) := (Function.iterate_succ_apply' f _ a).symm
  dsimp only
  rw [step]
  by_cases last : x % (d : ℤ) + 1 = d
  · rw [show b + r x + 1 = b + d by dsimp [r]; omega, eb]
    simp [r,h2,last]
  · rw [Int.emod_eq_of_lt (a := x % (d : ℤ) + 1) (by omega) (by omega)] at h2
    congr 1
    dsimp [r]
    omega

/-- The trapped condition used in the verified argument. -/
def Trapped (N : ℕ) : Prop :=
  ∃ c ∈ cycles, ∃ S : Finset Vec, S.Nonempty ∧ ∀ v ∈ S,
    dot v v = (N : ℤ) ∧ Primitive v.1 v.2.1 v.2.2 ∧
    ∃ w ∈ S, act c.W v = scale c.D w

theorem trapped_bound (N : ℕ) (h : Trapped N) : N ≤ 131205 := by
  obtain ⟨c,hc,S,⟨v,hv⟩,hs⟩ := h
  have next (x : ↥S) : ∃ y : ↥S, act c.W x.val = scale c.D y.val := by
    obtain ⟨w,hw,e⟩ := (hs x.val x.property).2.2
    exact ⟨⟨w,hw⟩,e⟩
  choose f hf using next
  obtain ⟨u,hu⟩ := close_walk f ⟨v,hv⟩
  have step (i : ℤ) : act c.W (u i).val = scale c.D (u (i + 1)).val := by
    rw [hf,hu]
  obtain ⟨e,hpr,_⟩ := hs _ (u 0).property
  have bound := cycle_bound c hc (fun i => (u i).val) step hpr
  omega

end Sun273568

/- Final -/
namespace Sun273568
open Rotation273568

/-- The exact arithmetic condition at a point certified by the direction tests. -/
def Fits (N m : ℕ) : Prop :=
  let t := 2 * (m : ℤ) ^ 3
  ∃ a b c C : ℤ, a ^ 2 + b ^ 2 + c ^ 2 = N ∧ 2 ∣ a ∧ 2 ∣ b + c ∧
    11 ∣ t - a - 2 * b + 4 * c ∧ 11 ∣ t + a - 4 * b - 2 * c ∧
    (0 ≤ -a - 2 * b + 4 * c ∨ 0 ≤ a - 4 * b - 2 * c) ∧ 0 ≤ 4 * a + b + c ∧ 0 ≤ 2 * a - b + c ∧
    0 < C ∧ (C * t) ^ 2 ≤ (N : ℤ) ∧ 16 * (N : ℤ) ≤ (C * (2 * a - b + c)) ^ 2

theorem fits_good {n m N : ℕ} (e : (2 * (m : ℤ) ^ 3) ^ 2 + N = 22 * (n : ℤ))
    (h : Fits N m) : Good n := by
  obtain ⟨a,b,c,C,hn,ha,hb,dw,dx,hs,hy,hz,hC,hr,he⟩ := h
  exact of_rotation n m _ a b c C rfl (by positivity) (by omega) ha hb dw dx
    hs hy hz hC (by omega) (by omega)

theorem direct_good {n : ℕ} (h : Direct n) : Good n := by
  obtain ⟨m,y,z,d,s,hs,hx,hn⟩ := h
  refine ⟨s - d,s + d,y,z,?_,hx,by omega,by omega,m,by omega⟩
  rw [hn]
  ring

/-- Each set bit supplies an odd base number at that offset. -/
def Bases (offset mask : ℕ) : Prop :=
  ∀ i, mask.testBit i = true → ∃ (m y z : ℕ) (s : ℤ),
    s = (m : ℤ) ^ 3 - y + 2 * z ∧ 0 ≤ s ∧
    (2 : ℤ) * (offset + i) + 1 = 2 * s ^ 2 + (y : ℤ) ^ 2 + (z : ℤ) ^ 2

/-- The spread data for the verified construction. -/
def spread (mask : ℕ) : ℕ → ℕ
  | 0 => 0
  | d + 1 => spread mask d ||| (mask <<< (d ^ 2))

theorem spread_sound {offset mask : ℕ} (hb : Bases offset mask) (limit j : ℕ)
    (h : (spread mask limit).testBit j = true) : Direct (2 * (offset + j) + 1) := by
  induction limit with
  | zero => simp [spread] at h
  | succ d ih =>
    simp only [spread, Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_eq_true,
      Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with h|⟨hd,h⟩
    · exact ih h
    obtain ⟨m,y,z,s,hs,h0,he⟩ := hb (j - d ^ 2) h
    refine ⟨m,y,z,d,s,hs,by omega,?_⟩
    rw [Nat.cast_sub hd,Nat.cast_pow] at he
    push_cast
    linear_combination he

/-- The interval coverage condition used in the verified argument. -/
def IntervalCoverage : Prop :=
  ∀ n : ℕ, 36000000 < n → n ≤ 100000000000 → n % 2 = 1 →
    ∃ offset mask limit j : ℕ, n = 2 * (offset + j) + 1 ∧ Bases offset mask ∧
      (spread mask limit).testBit j = true

/-- Coverage by the even-side rotation construction. -/
def EvenCoverage : Prop :=
  ∀ n : ℕ, 36000000 < n → n % 2 = 0 → ¬ 64 ∣ n → ¬Extra n → n ∉ records.map wn →
    ∃ m N : ℕ, (2 * (m : ℤ) ^ 3) ^ 2 + N = 22 * (n : ℤ) ∧
      (∀ a b : ℕ, N ≠ 4 ^ a * (8 * b + 7)) ∧
      (∀ x y z : ℕ, x ^ 2 + y ^ 2 + z ^ 2 = N → Fits N m)

/-- The graph coverage condition used in the verified argument. -/
def GraphCoverage : Prop :=
  ∀ (n m N : ℕ) (v : Vec), 100000000000 < n → n % 2 = 1 →
    1 ≤ m → m ≤ 45 → m % 11 ≠ 0 → Pattern (Root n m) →
    (8 * (2 * (m : ℤ) ^ 3)) ^ 2 ≤ (N : ℤ) → (2 * (m : ℤ) ^ 3) ^ 2 + N = 22 * (n : ℤ) →
    Start N v → Fits N m ∨ Trapped N

theorem large_odd (graph : GraphCoverage) (n : ℕ) (hn : 100000000000 < n)
    (ho : n % 2 = 1) : Good n := by
  obtain ⟨m,N,v,h1,h2,h3,hp,hl,hb,he,hv⟩ := start_large n hn ho
  rcases graph n m N v hn ho h1 h2 h3 hp hb he hv with h|h
  · exact fits_good he h
  · exact False.elim ((Nat.not_le_of_lt hl) (trapped_bound N h))

theorem all_even (direct : DirectCoverage) (even : EvenCoverage)
    (n : ℕ) (h64 : ¬64 ∣ n) (ho : n % 2 = 0) : Good n := by
  classical
  by_cases h : n ≤ 36000000 ∨ Extra n
  · exact direct_good (direct n h64 h)
  by_cases w : n ∈ records.map wn
  · exact provided_witness n w
  obtain ⟨m,N,he,hl,hf⟩ := even n (by omega) ho h64 (fun e => h (.inr e)) w
  obtain ⟨x,y,z,hxyz⟩ := OMAmo302507R1H1Legendre.legendre_three_squares N hl
  exact fits_good he (hf x y z hxyz)

/-- Conditional assembly for the exact statement of OEIS A273568. -/
theorem conditional (direct : DirectCoverage) (intervals : IntervalCoverage)
    (even : EvenCoverage) (graph : GraphCoverage) :
    ∀ n : ℕ, ∃ w x y z : ℤ, w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = (n : ℤ) ∧
      0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z ∧ ∃ m : ℕ, w + x + 2 * y - 4 * z = 2 * (m : ℤ) ^ 3 := by
  apply assemble (all_even direct even) _ (large_odd graph)
  intro n hn ho
  by_cases h : n ≤ 36000000
  · exact direct_good (direct n (by omega) (.inl h))
  obtain ⟨offset,mask,limit,j,rfl,hb,hj⟩ := intervals n (by omega) hn ho
  exact direct_good (spread_sound hb limit j hj)

end Sun273568

/- Geometry -/
namespace Sun273568

/- Integer form of the dyadic face test. A radius of zero fixes a coordinate,
   a radius of one allows either boundary of the current square. -/

/-- The inside data for the verified construction. -/
def inside (k l v b r : ℤ) := |k * v - l * b| ≤ l * r
/-- The in box condition used in the verified argument. -/
def InBox (k l : ℤ) (v b r : Vec) : Prop :=
  inside k l v.1 b.1 r.1 ∧ inside k l v.2.1 b.2.1 r.2.1 ∧ inside k l v.2.2 b.2.2 r.2.2
/-- The lower data for the verified construction. -/
def lower (f b r : Vec) : ℤ :=
  dot f b - (|f.1| * r.1 + |f.2.1| * r.2.1 + |f.2.2| * r.2.2)
/-- The upper data for the verified construction. -/
def upper (b r : Vec) : ℤ :=
  (|b.1|+r.1) ^ 2 + (|b.2.1|+r.2.1) ^ 2 + (|b.2.2|+r.2.2) ^ 2

lemma lower_one {k l v b r : ℤ} (h : inside k l v b r) (f : ℤ) :
    l * (f * b-|f| * r) ≤ k * (f * v) := by
  have ha := mul_le_mul_of_nonneg_left h (abs_nonneg f)
  rw [← abs_mul] at ha
  have hh := (abs_le.mp ha).1
  linear_combination hh

lemma lower_dot {k l : ℤ} {v b r : Vec} (h : InBox k l v b r) (f : Vec) :
    l * lower f b r ≤ k * dot f v := by
  unfold lower dot
  linear_combination lower_one h.1 f.1 + lower_one h.2.1 f.2.1 + lower_one h.2.2 f.2.2

lemma upper_one {k l v b r : ℤ} (hl : 0 < l) (h : inside k l v b r) :
    k ^ 2 * (v * v) ≤ l ^ 2 * (|b|+r) ^ 2 := by
  have ha : |k * v| ≤ l * (|b|+r) := by
    have hx := abs_add_le (k * v - l * b) (l * b)
    rw [sub_add_cancel, abs_mul l b, abs_of_pos hl] at hx
    unfold inside at h
    linarith
  have he := pow_le_pow_left₀ (abs_nonneg _) ha 2
  simpa only [sq_abs,mul_pow,← sq] using he

lemma upper_dot {k l : ℤ} {v b r : Vec} (hl : 0 < l) (h : InBox k l v b r) :
    k ^ 2 * dot v v ≤ l ^ 2 * upper b r := by
  unfold upper dot
  linear_combination upper_one hl h.1 + upper_one hl h.2.1 + upper_one hl h.2.2

lemma row_nonneg {k l H a : ℤ} {v b r f : Vec}
    (hk : 0 < k) (hl : 0 < l) (hH : 0 < H) (h : InBox k l v b r)
    (ha : dot f v = H * a) (hf : 0 ≤ lower f b r) : 0 ≤ a := by
  have hh := lower_dot h f
  rw [ha] at hh
  have ht := le_trans (mul_nonneg hl.le hf) hh
  exact nonneg_of_mul_nonneg_right (nonneg_of_mul_nonneg_right ht hk) hH

theorem box_bound {k l H C e : ℤ} {v b r f : Vec}
    (hk : 0 < k) (hl : 0 < l) (hH : 0 < H) (h : InBox k l v b r)
    (he : dot f v = H * e) (hf : 0 ≤ lower f b r)
    (hen : 16 * H ^ 2 * upper b r ≤ (C * lower f b r) ^ 2) :
    16 * dot v v ≤ (C * e) ^ 2 := by
  have hh := lower_dot h f
  rw [he] at hh
  have hs := pow_le_pow_left₀ (mul_nonneg hl.le hf) hh 2
  apply le_of_mul_le_mul_left _ (show 0 < k ^ 2 * H ^ 2 by positivity)
  calc
    _ = 16 * H ^ 2 * (k ^ 2 * dot v v) := by ring
    _ ≤ 16 * H ^ 2 * (l ^ 2 * upper b r) :=
      mul_le_mul_of_nonneg_left (upper_dot hl h) (by positivity)
    _ = l ^ 2 * (16 * H ^ 2 * upper b r) := by ring
    _ ≤ l ^ 2 * (C * lower f b r) ^ 2 := mul_le_mul_of_nonneg_left hen (sq_nonneg _)
    _ = C ^ 2 * (l * lower f b r) ^ 2 := by ring
    _ ≤ C ^ 2 * (k * (H * e)) ^ 2 := mul_le_mul_of_nonneg_left hs (sq_nonneg _)
    _ = _ := by ring

/-- Enough data to apply the same inequality on the even and odd grids. -/
theorem fits_of_box (m N : ℕ) (a b c C k l H : ℤ) (v center radius f g j u : Vec)
    (hk : 0 < k) (hl : 0 < l) (hH : 0 < H) (hb : InBox k l v center radius)
    (hv : dot v v = (N : ℤ)) (hn : a ^ 2 + b ^ 2 + c ^ 2 = (N : ℤ))
    (ha : 2 ∣ a) (hbc : 2 ∣ b + c)
    (dw : 11 ∣ 2 * (m : ℤ) ^ 3 - a - 2 * b + 4 * c) (dx : 11 ∣ 2 * (m : ℤ) ^ 3 + a - 4 * b - 2 * c)
    (hC : 0 < C) (ht : (C * (2 * (m : ℤ) ^ 3)) ^ 2 ≤ (N : ℤ))
    (ef : dot f v = H * (-a - 2 * b + 4 * c)) (eg : dot g v = H * (a - 4 * b - 2 * c))
    (ej : dot j v = H * (4 * a + b + c)) (eu : dot u v = H * (2 * a - b + c))
    (hs : 0 ≤ lower f center radius ∨ 0 ≤ lower g center radius)
    (hj : 0 ≤ lower j center radius) (hu : 0 ≤ lower u center radius)
    (hen : 16 * H ^ 2 * upper center radius ≤ (C * lower u center radius) ^ 2) : Fits N m := by
  refine ⟨a,b,c,C,hn,ha,hbc,dw,dx,
    Or.imp (row_nonneg hk hl hH hb ef) (row_nonneg hk hl hH hb eg) hs,
    row_nonneg hk hl hH hb ej hj,row_nonneg hk hl hH hb eu hu,hC,ht,?_⟩
  rw [← hv]
  exact box_bound hk hl hH hb eu hu hen

/-- Abstract pruning lemma. A realized state must have an available successor
    for every permitted move. Hence it survives every deletion round. -/
def survives {S A : Type} (initial : S → Prop) (allowed : S → A → Prop)
    (edge : S → A → S → Prop) : ℕ → S → Prop
  | 0, s => initial s
  | k + 1, s => survives initial allowed edge k s ∧
      ∀ a, allowed s a → ∃ t, edge s a t ∧ survives initial allowed edge k t

theorem pruning_sound {S A : Type} (realized initial : S → Prop)
    (allowed : S → A → Prop) (edge : S → A → S → Prop)
    (start : ∀ s, realized s → initial s)
    (move : ∀ s, realized s → ∀ a, allowed s a → ∃ t, edge s a t ∧ realized t)
    (k : ℕ) (s : S) (h : realized s) : survives initial allowed edge k s := by
  induction k generalizing s with
  | zero => exact start s h
  | succ k ih =>
    refine ⟨ih s h,?_⟩
    intro a ha
    obtain ⟨t,ht,hr⟩ := move s h a ha
    exact ⟨t,ht,ih t hr⟩

end Sun273568



namespace Sun273568.D
open Rotation273568

/-- Every input through 36 million, including zero and all multiples of 64. -/
theorem first_range (n : ℕ) (hn : n ≤ 36000000) : Good n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hz : n = 0
    · subst n
      exact ⟨0,0,0,0,by decide,by decide,by decide,by decide,0,by decide⟩
    by_cases hd : 64 ∣ n
    · obtain ⟨a,ha⟩ := hd
      rw [ha]
      exact Rotation273568.scale a (ih a (by omega) (by omega))
    exact direct_good (direct_coverage n hd (.inl hn))

theorem certified_inputs (n : ℕ)
    (h : n ≤ 36000000 ∨ Extra n ∨ n ∈ records.map wn) (k : ℕ) :
    Good (64 ^ k * n) := by
  induction k with
  | zero =>
    rw [pow_zero,one_mul]
    rcases h with h | h | h
    · exact first_range n h
    · apply direct_good
      refine direct_coverage n ?_ (.inr h)
      obtain ⟨a,ha,he⟩ := h
      omega
    · exact provided_witness n h
  | succ k ih =>
    rw [pow_succ',mul_assoc]
    exact Rotation273568.scale (64 ^ k * n) ih

theorem remaining (intervals : IntervalCoverage) (even : EvenCoverage)
    (graph : GraphCoverage) :
    ∀ n : ℕ, ∃ w x y z : ℤ, w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = (n : ℤ) ∧
      0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z ∧ ∃ m : ℕ, w + x + 2 * y - 4 * z = 2 * (m : ℤ) ^ 3 :=
  conditional direct_coverage intervals even graph

end Sun273568.D



namespace Sun273568.D
open Rotation273568

/-- The exact size condition is checked at the selected value of m. -/
def Eligible (n : ℕ) : Prop :=
  ∃ m : ℕ, 1 ≤ m ∧ m ≤ 45 ∧ m % 11 ≠ 0 ∧ Pattern (Root n m) ∧ 260 * m ^ 6 ≤ 22 * n

/-- The finite part left over after applying the size test individually. -/
def SparseCoverage : Prop :=
  ∀ n : ℕ, 36000000 < n → n ≤ 100000000000 → n % 2 = 1 → ¬ Eligible n → Direct n

/-- A stronger graph hypothesis than GraphCoverage. Its numerical inputs use
    the actual size and norm inequalities, including in the intermediate range. -/
def LocalGraph : Prop :=
  ∀ (n m N : ℕ) (v : Vec), 36000000 < n → n % 2 = 1 →
    1 ≤ m → m ≤ 45 → m % 11 ≠ 0 → Pattern (Root n m) →
    131205 < N → (8 * (2 * (m : ℤ) ^ 3)) ^ 2 ≤ (N : ℤ) →
    (2 * (m : ℤ) ^ 3) ^ 2 + N = 22 * (n : ℤ) → Start N v → Fits N m ∨ Trapped N

theorem above_cutoff (n : ℕ) (h : 100000000000 < n) : Eligible n := by
  obtain ⟨m,h₁,h₂,h₃,h₄⟩ := residue_coverage n
  have h₅ : m ^ 6 ≤ 45 ^ 6 := Nat.pow_le_pow_left h₂ _
  exact ⟨m,h₁,h₂,h₃,h₄,by omega⟩

theorem eligible_good (graph : LocalGraph) (n : ℕ) (hn : 36000000 < n)
    (ho : n % 2 = 1) (he : Eligible n) : Good n := by
  obtain ⟨m,h1,h2,h3,hp,hl⟩ := he
  let N := 22 * n - 4 * m ^ 6
  have h4 : N % 4 = 2 := by dsimp [N]; omega
  obtain ⟨v,hv⟩ := make_start N h4
  have hN : (N : ℤ) + 4 * (m : ℤ) ^ 6 = 22 * (n : ℤ) := by
    exact_mod_cast (show N + 4 * m ^ 6 = 22 * n by dsimp [N]; omega)
  have hL : 256 * (m : ℤ) ^ 6 ≤ (N : ℤ) := by
    exact_mod_cast (show 256 * m ^ 6 ≤ N by dsimp [N]; omega)
  have bound : 131205 < N := by dsimp [N]; omega
  have hsq : (8 * (2 * (m : ℤ) ^ 3)) ^ 2 ≤ (N : ℤ) := by
    convert hL using 1
    ring
  have heq : (2 * (m : ℤ) ^ 3) ^ 2 + N = 22 * (n : ℤ) := by linear_combination hN
  rcases graph n m N v hn ho h1 h2 h3 hp bound hsq heq hv with hf | ht
  · exact fits_good heq hf
  · exact False.elim ((Nat.not_le_of_lt bound) (trapped_bound N ht))

theorem sparse_assembly (sparse : SparseCoverage) (even : EvenCoverage)
    (graph : LocalGraph) :
    ∀ n : ℕ, ∃ w x y z : ℤ, w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = (n : ℤ) ∧
      0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z ∧ ∃ m : ℕ, w + x + 2 * y - 4 * z = 2 * (m : ℤ) ^ 3 := by
  apply assemble (all_even direct_coverage even)
  · intro n hn ho
    by_cases hs : n ≤ 36000000
    · exact first_range n hs
    by_cases he : Eligible n
    · exact eligible_good graph n (by omega) ho he
    · exact direct_good (sparse n (by omega) hn ho he)
  · intro n hn ho
    exact eligible_good graph n (by omega) ho (above_cutoff n hn)

end Sun273568.D
