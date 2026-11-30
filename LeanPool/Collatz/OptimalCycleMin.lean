/-
Copyright (c) 2026 Vis Virial. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vis Virial
-/

module

public import Mathlib.Data.Nat.Nth
public import Mathlib.Data.List.GetD
public import LeanPool.Collatz.Terras

/-!
# Optimal bounds for the minimum of a Collatz cycle (Halbeisen–Hungerbühler)

Reference: L. Halbeisen, N. Hungerbühler, *Optimal bounds for the length of rational Collatz
cycles*, Acta Arith. **78** (1997), no. 3, 227–239.

We use the accelerated map `T = kstepT` and words `s ∈ {0,1}^l` (`List Bool`, `true = 1`).

* `phiW s`: the paper's `φ(s)`, with `φ([]) = 0`, `φ(s0) = φ(s)`, `φ(s1) = 3 φ(s) + 2^|s|`
  (`phiW_append_false`, `phiW_append_true`); equivalently `φ(s) = ∑_{i<k} 3^(k-1-i) 2^(p_i)`
  where `p_i` is the position of the `(i+1)`-th `1` (`phiW_eq_sum`). The concatenation rule
  (paper eq. (4)) is `phiW_append`.
* `hhM l k = ∑_{i<k} 3^(k-1-i) 2^⌊il/k⌋`: the paper's `M_{l,k}`, i.e. `φ` of the (ceiling)
  Christoffel word `s'(l,k)` with `s'_j = ⌈(j+1)k/l⌉ - ⌈jk/l⌉` (`christoffel`,
  `phiW_christoffel`).

Main results (namespace `Collatz.HH`):
* Lemma 2 (`two_pow_mul_iterate`): `2^j T^j x = 3^(s_j x) x + φ(parity word of x of length j)`;
  on a cycle this gives `(2^l - 3^k) x = φ(s)` (`sub_mul_eq_phiW`).
* Lemma 4 (`phiW_le_phiW_of_pos_le`), in position form: moving every `1` to the left
  decreases `φ`.
* Lemma 5 / Corollary 1:
  - upper half (`exists_rotate_phiW_le`): every word of length `l ≥ 1` with `k` ones has a
    rotation `t` with `φ(t) ≤ M_{l,k}`;
  - lower half (`hhM_le_phiW_rotate_christoffel`): every rotation of `s'(l,k)` has
    `φ ≥ M_{l,k}`, and `φ(s'(l,k)) = M_{l,k}`;
  - together (`isGreatest_min_rotate`): `M_{l,k} = max_s min_r φ(rot_r s)`.
* Lemma 7 (`hhM_strictMono`): `k ↦ M_{l,k}` is strictly increasing (for all `k`, not only
  `k ≤ l`).
* The cycle minimum estimates behind the criterion in Theorem 4:
  - `exists_le_hhM`: some element `x` of a `T`-cycle of length `l` with `k` odd steps satisfies
    `(2^l - 3^k) x ≤ M_{l,k}`;
  - `le_hhM_of_forall_ge`: if every element is `≥ N`, then `N (2^l - 3^k) ≤ M_{l,k}`;
  - `le_hhM_log`: the same with `k` replaced by `K = Nat.log 3 (2^l) = ⌊l log_3 2⌋`, a criterion
    depending on `l` only: `N (2^l - 3^K) ≤ M_{l,K}`.
* Lemma 9 (`gcd_rotate`): if `1 ≤ k`, `1 ≤ l` and `3^k < 2^l`, then
  `gcd_r φ(rot_r s) = gcd(φ(s), 2^l - 3^k)`.

The paper works with rational cycles of `x ↦ (3x + 1)/2, x/2`. The Lean estimates
formalize the inequalities underlying (11) for cycles in `ℕ`. They give the positive-integer
instance of the exclusion criterion in Theorem 4 by ruling out proposed lengths that fail
the necessary inequality. The combinatorial lemmas apply to arbitrary words. The proof of
Lemma 4 uses the position form, and the proof of the upper half of Lemma 5 uses the
cycle-lemma argument with the integer potential `m k - l · (number of ones in the first m letters)`.

The criterion is optimal as a structural statement, but combined with the known lower bounds
on cycle elements it does not improve the existing numeric bound on cycle lengths; we make no
numeric claim here.
-/

@[expose] public section

namespace Collatz.HH

open Finset

/-! ## The weight `φ` of a word -/

/-- The paper's `φ(s)`, written by recursion on the first letter:
`φ(0 s) = 2 φ(s)`, `φ(1 s) = 3^(#1 in s) + 2 φ(s)`. -/
def phiW : List Bool → ℕ
  | [] => 0
  | false :: s => 2 * phiW s
  | true :: s => 3 ^ s.count true + 2 * phiW s

@[simp] lemma phiW_nil : phiW [] = 0 := rfl

lemma phiW_cons_false (s : List Bool) : phiW (false :: s) = 2 * phiW s := rfl

lemma phiW_cons_true (s : List Bool) : phiW (true :: s) = 3 ^ s.count true + 2 * phiW s := rfl

/-- `φ(s0) = φ(s)` (paper, definition of `φ`). -/
theorem phiW_append_false (s : List Bool) : phiW (s ++ [false]) = phiW s := by
  induction s with
  | nil => rfl
  | cons b s ih =>
    cases b
    · simp only [List.cons_append, phiW_cons_false, ih]
    · simp only [List.cons_append, phiW_cons_true, ih, List.count_append]
      simp

/-- `φ(s1) = 3 φ(s) + 2^|s|` (paper, definition of `φ`). -/
theorem phiW_append_true (s : List Bool) : phiW (s ++ [true]) = 3 * phiW s + 2 ^ s.length := by
  induction s with
  | nil => rfl
  | cons b s ih =>
    cases b
    · simp only [List.cons_append, phiW_cons_false, ih, List.length_cons]; ring
    · simp only [List.cons_append, phiW_cons_true, ih, List.length_cons, List.count_append,
        List.count_singleton_self]
      ring

/-- Paper eq. (4): `φ(s s') = 3^(#1 in s') φ(s) + 2^|s| φ(s')`. -/
theorem phiW_append (s t : List Bool) :
    phiW (s ++ t) = 3 ^ t.count true * phiW s + 2 ^ s.length * phiW t := by
  induction s with
  | nil => simp
  | cons b s ih =>
    cases b
    · simp only [List.cons_append, phiW_cons_false, ih, List.length_cons]; ring
    · simp only [List.cons_append, phiW_cons_true, ih, List.length_cons, List.count_append]
      ring

lemma phiW_pos {s : List Bool} (h : s.count true ≠ 0) : 0 < phiW s := by
  induction s with
  | nil => simp at h
  | cons b s ih =>
    cases b
    · rw [phiW_cons_false]
      have : s.count true ≠ 0 := by simpa using h
      have := ih this; omega
    · rw [phiW_cons_true]; positivity

/-! ## Words read off a function `ℕ → Bool` -/

/-- The word `f 0, f 1, …, f (n-1)`. -/
def W (f : ℕ → Bool) (n : ℕ) : List Bool := (List.range n).map f

lemma W_succ (f : ℕ → Bool) (n : ℕ) : W f (n + 1) = W f n ++ [f n] := by
  simp [W, List.range_succ]

@[simp] lemma W_zero (f : ℕ → Bool) : W f 0 = [] := rfl

@[simp] lemma length_W (f : ℕ → Bool) (n : ℕ) : (W f n).length = n := by simp [W]

lemma getElem_W (f : ℕ → Bool) (n i : ℕ) (h : i < (W f n).length) : (W f n)[i] = f i := by
  simp [W]

/-- Number of `1`s among `f 0, …, f (n-1)`. -/
def cnt (f : ℕ → Bool) (n : ℕ) : ℕ := Nat.count (fun j => f j = true) n

/-- Position of the `(i+1)`-th `1` of `f` (0-based). -/
noncomputable def pos (f : ℕ → Bool) (i : ℕ) : ℕ := Nat.nth (fun j => f j = true) i

lemma cnt_succ (f : ℕ → Bool) (n : ℕ) : cnt f (n + 1) = cnt f n + if f n = true then 1 else 0 :=
  Nat.count_succ _ n

lemma count_W (f : ℕ → Bool) (n : ℕ) : (W f n).count true = cnt f n := by
  induction n with
  | zero => simp [cnt]
  | succ n ih =>
    rw [W_succ, List.count_append, ih, cnt_succ]
    cases f n <;> simp

/-- The position formula: `φ(f 0 … f (n-1)) = ∑_{i<k} 3^(k-1-i) 2^(p_i)`. -/
theorem phiW_W (f : ℕ → Bool) (n : ℕ) :
    phiW (W f n) = ∑ i ∈ range (cnt f n), 3 ^ (cnt f n - 1 - i) * 2 ^ pos f i := by
  induction n with
  | zero => simp [cnt]
  | succ n ih =>
    rw [W_succ, cnt_succ]
    cases h : f n
    · simp only [phiW_append_false, ih]; simp
    · simp only [phiW_append_true, ih, length_W, ite_true, sum_range_succ]
      have hp : pos f (cnt f n) = n := Nat.nth_count (p := fun j => f j = true) h
      rw [hp, mul_sum, show cnt f n + 1 - 1 - cnt f n = 0 by omega, pow_zero, one_mul]
      congr 1
      refine sum_congr rfl fun i hi => ?_
      have hi := mem_range.1 hi
      rw [show cnt f n + 1 - 1 - i = (cnt f n - 1 - i) + 1 by omega, pow_succ]
      ring

/-- Every word is `W` of its own letters. -/
lemma W_getD (s : List Bool) : W (fun j => s.getD j false) s.length = s := by
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  rw [getElem_W]
  simp [List.getElem?_eq_getElem h2]

/-- The paper's formula `φ(s) = ∑_{i<k} 3^(k-1-i) 2^(p_i)`, `p_i` the position of the
`(i+1)`-th `1` of `s`. -/
theorem phiW_eq_sum (s : List Bool) :
    phiW s = ∑ i ∈ range (s.count true),
      3 ^ (s.count true - 1 - i) * 2 ^ Nat.nth (fun j => s.getD j false = true) i := by
  conv_lhs => rw [← W_getD s]
  rw [phiW_W]
  have : cnt (fun j => s.getD j false) s.length = s.count true := by
    rw [← count_W, W_getD]
  rw [this]
  rfl

/-! ## Lemma 4: moving ones to the left decreases `φ` -/

/-- **Lemma 4** (position form). If `g` and `f` have the same number of `1`s and the `i`-th `1`
of `g` is never later than that of `f`, then `φ(g) ≤ φ(f)`. -/
theorem phiW_le_phiW_of_pos_le {f g : ℕ → Bool} {m n : ℕ} (hk : cnt g n = cnt f m)
    (h : ∀ i < cnt f m, pos g i ≤ pos f i) : phiW (W g n) ≤ phiW (W f m) := by
  rw [phiW_W, phiW_W, hk]
  refine sum_le_sum fun i hi => Nat.mul_le_mul_left _ ?_
  exact Nat.pow_le_pow_right (by norm_num) (h i (mem_range.1 hi))

/-! ## The bound `M_{l,k}` -/

/-- The paper's `M_{l,k} = ∑_{i<k} 3^(k-1-i) 2^⌊il/k⌋`. -/
def hhM (l k : ℕ) : ℕ := ∑ i ∈ range k, 3 ^ (k - 1 - i) * 2 ^ (i * l / k)

lemma phiW_W_le_hhM {g : ℕ → Bool} {n l k : ℕ} (hk : cnt g n = k)
    (hpos : ∀ i < k, pos g i ≤ i * l / k) : phiW (W g n) ≤ hhM l k := by
  rw [phiW_W, hk, hhM]
  refine sum_le_sum fun i hi => Nat.mul_le_mul_left _ ?_
  exact Nat.pow_le_pow_right (by norm_num) (hpos i (mem_range.1 hi))

lemma hhM_le_phiW_W {g : ℕ → Bool} {n l k : ℕ} (hk : cnt g n = k)
    (hpos : ∀ i < k, i * l / k ≤ pos g i) : hhM l k ≤ phiW (W g n) := by
  rw [phiW_W, hk, hhM]
  refine sum_le_sum fun i hi => Nat.mul_le_mul_left _ ?_
  exact Nat.pow_le_pow_right (by norm_num) (hpos i (mem_range.1 hi))

/-- If at least `jk/l` of the first `j` letters are `1` (for every `j`), the `(i+1)`-th `1`
sits at position `≤ ⌊il/k⌋`. -/
lemma pos_le_of_cnt {g : ℕ → Bool} {l k : ℕ} (hpref : ∀ j, j * k ≤ l * cnt g j) {i : ℕ}
    (hi : i < k) : pos g i ≤ i * l / k := by
  have hk : 0 < k := by omega
  have h1 : i * l < (i * l / k + 1) * k := by
    have := Nat.div_add_mod (i * l) k
    have := Nat.mod_lt (i * l) hk
    rw [add_mul, one_mul, mul_comm (i * l / k)]
    omega
  have h2 : i < cnt g (i * l / k + 1) := by
    have := hpref (i * l / k + 1)
    have h3 : l * i < l * cnt g (i * l / k + 1) := by rw [mul_comm l i]; omega
    exact Nat.lt_of_mul_lt_mul_left h3
  have := Nat.nth_lt_of_lt_count (p := fun j => g j = true) h2
  exact Nat.lt_succ_iff.1 this

/-- If `count g m ≤ i < count g n`, then the `(i+1)`-th `1` of `g` is at position `≥ m`. -/
lemma le_pos_of_cnt_le {g : ℕ → Bool} {n m i : ℕ} (hi : i < cnt g n) (hc : cnt g m ≤ i) :
    m ≤ pos g i := by
  by_contra h
  push Not at h
  have h1 := Nat.count_nth_succ (p := fun j => g j = true) (n := i)
    (fun hf => lt_of_lt_of_le hi (Nat.count_le_card hf n))
  have h2 := Nat.count_monotone (fun j => g j = true) (show pos g i + 1 ≤ m from h)
  unfold cnt at hc
  unfold pos at h2
  omega

/-! ## Periodic functions and rotations -/

section Periodic

variable {f : ℕ → Bool} {l : ℕ}

lemma periodic_add_mul (hper : ∀ j, f (j + l) = f j) (s : ℕ) : ∀ q, f (s + l * q) = f s
  | 0 => by simp
  | q + 1 => by rw [mul_add, mul_one, ← add_assoc, hper, periodic_add_mul hper s q]

lemma periodic_mod (hper : ∀ j, f (j + l) = f j) (m : ℕ) : f (m % l) = f m := by
  conv_rhs => rw [← Nat.mod_add_div m l]
  rw [periodic_add_mul hper]

lemma cnt_add_period (hper : ∀ j, f (j + l) = f j) : ∀ m, cnt f (m + l) = cnt f m + cnt f l
  | 0 => by simp [cnt]
  | m + 1 => by
    rw [show m + 1 + l = (m + l) + 1 by omega, cnt_succ, cnt_succ, cnt_add_period hper m, hper]
    omega

lemma cnt_shift (f : ℕ → Bool) (r n : ℕ) :
    cnt f (r + n) = cnt f r + cnt (fun j => f (r + j)) n :=
  Nat.count_add _ r n

/-- Rotating `W f l` by `r` is `W` of the shifted function, for `l`-periodic `f`. -/
lemma rotate_W (hper : ∀ j, f (j + l) = f j) (r : ℕ) :
    (W f l).rotate r = W (fun j => f (r + j)) l := by
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  rw [List.getElem_rotate, getElem_W, getElem_W, length_W, periodic_mod hper, add_comm]

/-- The potential `A m = m k - l · cnt f m` of the cycle lemma. -/
def pot (f : ℕ → Bool) (l m : ℕ) : ℤ := (m : ℤ) * cnt f l - l * cnt f m

lemma pot_add_mul (hper : ∀ j, f (j + l) = f j) (s : ℕ) : ∀ q, pot f l (s + l * q) = pot f l s
  | 0 => by simp
  | q + 1 => by
    rw [show s + l * (q + 1) = (s + l * q) + l by ring, ← pot_add_mul hper s q]
    unfold pot
    rw [cnt_add_period hper]
    push_cast; ring

/-- **Cycle lemma.** Some rotation of an `l`-periodic `f` has, in every prefix of length `j`,
at least `jk/l` ones. -/
theorem exists_shift_prefix (hl : 1 ≤ l) (hper : ∀ j, f (j + l) = f j) :
    ∃ r < l, cnt (fun j => f (r + j)) l = cnt f l ∧
      ∀ j, j * cnt f l ≤ l * cnt (fun j => f (r + j)) j := by
  obtain ⟨r, hr, hmax⟩ := exists_max_image (range l) (pot f l) ⟨0, by simp; omega⟩
  have hr := mem_range.1 hr
  have hall : ∀ m, pot f l m ≤ pot f l r := by
    intro m
    have : pot f l m = pot f l (m % l) := by
      conv_lhs => rw [← Nat.mod_add_div m l]
      exact pot_add_mul hper _ _
    rw [this]
    exact hmax _ (mem_range.2 (Nat.mod_lt _ (by omega)))
  refine ⟨r, hr, ?_, fun j => ?_⟩
  · have h1 := cnt_shift f r l
    rw [cnt_add_period hper] at h1
    omega
  · have h1 := hall (r + j)
    have h2 := cnt_shift f r j
    unfold pot at h1
    rw [h2] at h1
    push_cast at h1
    have : ((j * cnt f l : ℕ) : ℤ) ≤ ((l * cnt (fun j => f (r + j)) j : ℕ) : ℤ) := by
      push_cast; nlinarith
    exact_mod_cast this

/-- **Lemma 5, upper half** (for periodic functions). -/
theorem exists_shift_phiW_le (hl : 1 ≤ l) (hper : ∀ j, f (j + l) = f j) :
    ∃ r < l, cnt (fun j => f (r + j)) l = cnt f l ∧
      phiW (W (fun j => f (r + j)) l) ≤ hhM l (cnt f l) := by
  obtain ⟨r, hr, hc, hpref⟩ := exists_shift_prefix hl hper
  exact ⟨r, hr, hc, phiW_W_le_hhM hc fun i hi => pos_le_of_cnt hpref hi⟩

end Periodic

/-! ## Lemma 5 for words -/

/-- **Lemma 5, upper half** (Halbeisen–Hungerbühler). Every word `s` of length `l ≥ 1` with `k`
ones has a rotation `t` with `φ(t) ≤ M_{l,k}`. -/
theorem exists_rotate_phiW_le (s : List Bool) (hl : 1 ≤ s.length) :
    ∃ r < s.length, phiW (s.rotate r) ≤ hhM s.length (s.count true) := by
  set l := s.length
  let f : ℕ → Bool := fun j => s.getD (j % l) false
  have hper : ∀ j, f (j + l) = f j := fun j => by simp [f]
  have hW : W f l = s := by
    refine List.ext_getElem (by simp [l]) fun i h1 h2 => ?_
    rw [getElem_W]
    simp only [f]
    rw [Nat.mod_eq_of_lt h2, List.getD_eq_getElem _ _ h2]
  obtain ⟨r, hr, -, hle⟩ := exists_shift_phiW_le hl hper
  refine ⟨r, hr, ?_⟩
  have hrot : s.rotate r = W (fun j => f (r + j)) l := by rw [← rotate_W hper, hW]
  have : cnt f l = s.count true := by rw [← count_W, hW]
  rw [hrot, ← this]
  exact hle

/-! ### The Christoffel word -/

/-- `⌈jk/l⌉`. -/
def chC (l k j : ℕ) : ℕ := (j * k + l - 1) / l

/-- The ceiling Christoffel sequence `s'_j = ⌈(j+1)k/l⌉ - ⌈jk/l⌉`. -/
def chr (l k : ℕ) (j : ℕ) : Bool := decide (chC l k j < chC l k (j + 1))

/-- The ceiling Christoffel word `s'(l,k)` (the paper's extremal word). -/
def christoffel (l k : ℕ) : List Bool := W (chr l k) l

section Christoffel

variable {l k : ℕ}

lemma ceil_le_iff (hl : 1 ≤ l) (a q : ℕ) : (a + l - 1) / l ≤ q ↔ a ≤ l * q := by
  rw [Nat.div_le_iff_le_mul_add_pred (by omega)]
  omega

lemma le_mul_ceil (hl : 1 ≤ l) (a : ℕ) : a ≤ l * ((a + l - 1) / l) :=
  (ceil_le_iff hl a _).1 le_rfl

lemma ceil_add_le (hl : 1 ≤ l) (a b : ℕ) :
    (a + b + l - 1) / l ≤ (a + l - 1) / l + (b + l - 1) / l := by
  rw [ceil_le_iff hl, mul_add]
  have := le_mul_ceil hl a
  have := le_mul_ceil hl b
  omega

lemma chC_zero (hl : 1 ≤ l) : chC l k 0 = 0 := by
  simp only [chC, zero_mul, zero_add]
  exact Nat.div_eq_of_lt (by omega)

lemma chC_mono (j : ℕ) : chC l k j ≤ chC l k (j + 1) := by
  unfold chC
  exact Nat.div_le_div_right (by rw [add_mul]; omega)

lemma chC_succ_le (hl : 1 ≤ l) (hkl : k ≤ l) (j : ℕ) : chC l k (j + 1) ≤ chC l k j + 1 := by
  unfold chC
  rw [ceil_le_iff hl, add_mul, one_mul, mul_add, mul_one]
  have := le_mul_ceil hl (j * k)
  omega

lemma chC_add_period (hl : 1 ≤ l) (j : ℕ) : chC l k (j + l) = chC l k j + k := by
  unfold chC
  rw [show (j + l) * k + l - 1 = (j * k + l - 1) + k * l by
    rw [add_mul, mul_comm l k]; omega]
  exact Nat.add_mul_div_right _ _ (by omega)

lemma chC_mul_ge (hl : 1 ≤ l) (j : ℕ) : j * k ≤ l * chC l k j := le_mul_ceil hl _

lemma cnt_chr (hl : 1 ≤ l) (hkl : k ≤ l) : ∀ j, cnt (chr l k) j = chC l k j
  | 0 => by simp [cnt, chC_zero hl]
  | j + 1 => by
    rw [cnt_succ, cnt_chr hl hkl j]
    have h1 := chC_mono (l := l) (k := k) j
    have h2 := chC_succ_le hl hkl j
    by_cases h : chC l k j < chC l k (j + 1)
    · simp [chr, h]; omega
    · simp [chr, h]; omega

lemma chC_self (hl : 1 ≤ l) : chC l k l = k := by
  have := chC_add_period (k := k) hl 0
  rw [zero_add, chC_zero hl, zero_add] at this
  exact this

lemma chr_periodic (hl : 1 ≤ l) (j : ℕ) : chr l k (j + l) = chr l k j := by
  unfold chr
  rw [show j + l + 1 = (j + 1) + l by omega, chC_add_period hl, chC_add_period hl]
  simp

@[simp] lemma length_christoffel : (christoffel l k).length = l := by simp [christoffel]

lemma count_christoffel (hl : 1 ≤ l) (hkl : k ≤ l) : (christoffel l k).count true = k := by
  rw [christoffel, count_W, cnt_chr hl hkl, chC_self hl]

/-- **Lemma 5, lower half** (for shifts). Every rotation of the Christoffel sequence has its
`(i+1)`-th `1` at position `≥ ⌊il/k⌋`, hence `φ ≥ M_{l,k}`. -/
theorem hhM_le_phiW_shift (hl : 1 ≤ l) (hkl : k ≤ l) (r : ℕ) :
    hhM l k ≤ phiW (W (fun j => chr l k (r + j)) l) := by
  have hc : ∀ j, cnt (fun j => chr l k (r + j)) j = chC l k (r + j) - chC l k r := by
    intro j
    have := cnt_shift (chr l k) r j
    rw [cnt_chr hl hkl, cnt_chr hl hkl] at this
    omega
  have hcl : cnt (fun j => chr l k (r + j)) l = k := by
    rw [hc, chC_add_period hl]; omega
  refine hhM_le_phiW_W hcl fun i hi => le_pos_of_cnt_le (n := l) (by omega) ?_
  rw [hc]
  have h1 : chC l k (r + i * l / k) ≤ chC l k r + chC l k (i * l / k) := by
    unfold chC; rw [add_mul]; exact ceil_add_le hl _ _
  have h2 : chC l k (i * l / k) ≤ i := by
    unfold chC
    rw [ceil_le_iff hl, mul_comm l i]
    exact Nat.div_mul_le_self _ _
  omega

/-- **Lemma 5, lower half** (Halbeisen–Hungerbühler). For `k ≤ l`, `l ≥ 1`, every rotation `t`
of the Christoffel word `s'(l,k)` satisfies `φ(t) ≥ M_{l,k}`. -/
theorem hhM_le_phiW_rotate_christoffel (hl : 1 ≤ l) (hkl : k ≤ l) (r : ℕ) :
    hhM l k ≤ phiW ((christoffel l k).rotate r) := by
  rw [christoffel, rotate_W (chr_periodic hl)]
  exact hhM_le_phiW_shift hl hkl r

/-- `φ(s'(l,k)) = M_{l,k}`: the `(i+1)`-th `1` of the Christoffel word is at `⌊il/k⌋`. -/
theorem phiW_christoffel (hl : 1 ≤ l) (hkl : k ≤ l) : phiW (christoffel l k) = hhM l k := by
  refine le_antisymm ?_ ?_
  · refine phiW_W_le_hhM (cnt_chr hl hkl l |>.trans (chC_self hl)) fun i hi =>
      pos_le_of_cnt (fun j => ?_) hi
    rw [cnt_chr hl hkl]; exact chC_mul_ge hl j
  · have := hhM_le_phiW_rotate_christoffel hl hkl 0
    rwa [List.rotate_zero] at this

end Christoffel

/-- **Lemma 5 / Corollary 1** (Halbeisen–Hungerbühler): `M_{l,k}` is the maximum, over words
`s` of length `l` with `k` ones, of `min_r φ(rot_r s)`. Here `m` belongs to the set iff it is
the minimum of `φ` over the rotations of such a word. -/
theorem isGreatest_min_rotate {l k : ℕ} (hl : 1 ≤ l) (hkl : k ≤ l) :
    IsGreatest {m | ∃ s : List Bool, s.length = l ∧ s.count true = k ∧
      (∃ r < l, phiW (s.rotate r) = m) ∧ ∀ r < l, m ≤ phiW (s.rotate r)} (hhM l k) := by
  refine ⟨⟨christoffel l k, length_christoffel, count_christoffel hl hkl,
    ⟨0, by omega, by rw [List.rotate_zero, phiW_christoffel hl hkl]⟩,
    fun r _ => hhM_le_phiW_rotate_christoffel hl hkl r⟩, ?_⟩
  rintro m ⟨s, hs, hk, -, hmin⟩
  obtain ⟨r, hr, hle⟩ := exists_rotate_phiW_le s (by omega)
  rw [hs, hk] at hle
  exact (hmin r (hs ▸ hr)).trans hle

/-! ## Lemma 7: monotonicity in `k` -/

lemma hhM_lt_succ (l k : ℕ) : hhM l k < hhM l (k + 1) := by
  have key : hhM l k + 3 ^ k ≤ hhM l (k + 1) := by
    rw [hhM, hhM, sum_range_succ']
    simp only [zero_mul, Nat.zero_div, pow_zero, mul_one, Nat.sub_zero, show k + 1 - 1 = k by omega]
    refine Nat.add_le_add_right (sum_le_sum fun i hi => ?_) _
    have hi := mem_range.1 hi
    rw [show k - (i + 1) = k - 1 - i by omega]
    refine Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) ?_)
    rw [Nat.le_div_iff_mul_le (by omega)]
    have h1 : i * l / k * k ≤ i * l := Nat.div_mul_le_self _ _
    have h2 : i * l / k ≤ l := Nat.div_le_of_le_mul (by nlinarith)
    nlinarith
  have := Nat.one_le_pow k 3 (by norm_num)
  omega

/-- **Lemma 7** (Halbeisen–Hungerbühler): `k ↦ M_{l,k}` is strictly increasing. (The paper
states it for `k ≤ l`; it holds for every `k`.) -/
theorem hhM_strictMono (l : ℕ) : StrictMono (hhM l) :=
  strictMono_nat_of_lt_succ (hhM_lt_succ l)

/-! ## Lemma 2: the cycle identity -/

/-- Parity sequence of the `T`-orbit of `x`. -/
def par (x : ℕ) (j : ℕ) : Bool := decide (kstepT^[j] x % 2 = 1)

lemma oddCount_eq_cnt (x : ℕ) : ∀ j, oddCount j x = cnt (par x) j
  | 0 => by simp [oddCount, cnt]
  | j + 1 => by
    rw [oddCount_succ, cnt_succ, oddCount_eq_cnt x j]
    rcases Nat.mod_two_eq_zero_or_one (kstepT^[j] x) with h | h <;> simp [par, h]

/-- **Lemma 2** (Halbeisen–Hungerbühler): `2^j T^j x = 3^(s_j x) x + φ(w)`, where `w` is the
parity word of `x, T x, …, T^(j-1) x` and `s_j x` its number of ones. -/
theorem two_pow_mul_iterate (x : ℕ) :
    ∀ j, 2 ^ j * kstepT^[j] x = 3 ^ oddCount j x * x + phiW (W (par x) j)
  | 0 => by simp [oddCount]
  | j + 1 => by
    have ih := two_pow_mul_iterate x j
    rw [Function.iterate_succ_apply', W_succ, oddCount_succ]
    rcases Nat.mod_two_eq_zero_or_one (kstepT^[j] x) with h | h
    · have hp : par x j = false := by simp [par, h]
      rw [hp, phiW_append_false, h, kstepT_of_even h, show oddCount j x + 0 = oddCount j x from rfl,
        ← ih, pow_succ]
      have : 2 * (kstepT^[j] x / 2) = kstepT^[j] x := by omega
      rw [mul_assoc, this]
    · have hp : par x j = true := by simp [par, h]
      rw [hp, phiW_append_true, length_W, h, kstepT_of_odd h]
      have : 2 * ((3 * kstepT^[j] x + 1) / 2) = 3 * kstepT^[j] x + 1 := by omega
      calc 2 ^ (j + 1) * ((3 * kstepT^[j] x + 1) / 2)
          = 2 ^ j * (2 * ((3 * kstepT^[j] x + 1) / 2)) := by ring
        _ = 3 * (2 ^ j * kstepT^[j] x) + 2 ^ j := by rw [this]; ring
        _ = _ := by rw [ih]; ring

lemma par_iterate (x i : ℕ) : par (kstepT^[i] x) = fun j => par x (i + j) := by
  funext j
  simp only [par]
  rw [← Function.iterate_add_apply, add_comm]

lemma par_periodic {x l : ℕ} (hper : kstepT^[l] x = x) (j : ℕ) : par x (j + l) = par x j := by
  simp only [par]
  rw [Function.iterate_add_apply, hper]

/-- Lemma 2 on a cycle: `(2^l - 3^k) x = φ(s)`, `s` the parity word of the cycle read from `x`. -/
theorem sub_mul_eq_phiW {x l : ℕ} (hper : kstepT^[l] x = x) :
    (2 ^ l - 3 ^ oddCount l x) * x = phiW (W (par x) l) := by
  have := two_pow_mul_iterate x l
  rw [hper] at this
  rw [Nat.sub_mul]
  omega

/-- On a `T`-cycle of length `l ≥ 1` with `k` odd steps, `3^k < 2^l` (for `n = 0`, `k = 0`). -/
theorem three_pow_lt_two_pow_of_cycle {n l : ℕ} (hl : 1 ≤ l)
    (hper : kstepT^[l] n = n) : 3 ^ oddCount l n < 2 ^ l := by
  have h := two_pow_mul_iterate n l
  rw [hper] at h
  by_cases hk : oddCount l n = 0
  · have : 2 ≤ 2 ^ l := Nat.le_self_pow (by omega) 2
    rw [hk, pow_zero]
    omega
  · have hc : (W (par n) l).count true ≠ 0 := by rw [count_W, ← oddCount_eq_cnt]; exact hk
    have := phiW_pos hc
    by_contra hge
    push Not at hge
    nlinarith

/-! ## Cycle minimum estimates for the criterion in Theorem 4 -/

/-- The cycle minimum bound used in (11) of Halbeisen–Hungerbühler. A natural-number cycle
of length `l ≥ 1` with `k` odd steps has an element `x` with `(2^l - 3^k) x ≤ M_{l,k}`.
The statement includes the fixed point `0`, where `k = 0`. -/
theorem exists_le_hhM' {n l : ℕ} (hl : 1 ≤ l) (hper : kstepT^[l] n = n) :
    ∃ i < l, (2 ^ l - 3 ^ oddCount l n) * kstepT^[i] n ≤ hhM l (oddCount l n) := by
  obtain ⟨r, hr, hc, hle⟩ := exists_shift_phiW_le hl (par_periodic hper)
  refine ⟨r, hr, ?_⟩
  have hx : kstepT^[l] (kstepT^[r] n) = kstepT^[r] n := by
    rw [← Function.iterate_add_apply, add_comm, Function.iterate_add_apply, hper]
  have h := sub_mul_eq_phiW hx
  have hk : oddCount l (kstepT^[r] n) = oddCount l n := by
    rw [oddCount_eq_cnt, par_iterate, hc, ← oddCount_eq_cnt]
  rw [hk, par_iterate] at h
  rw [h, oddCount_eq_cnt]
  exact hle

/-- The cycle minimum estimate used in (11) for positive integer cycles. -/
theorem exists_le_hhM {n l : ℕ} (_hn : 1 ≤ n) (hl : 1 ≤ l) (hper : kstepT^[l] n = n) :
    ∃ i < l, (2 ^ l - 3 ^ oddCount l n) * kstepT^[i] n ≤ hhM l (oddCount l n) :=
  exists_le_hhM' hl hper

/-- A necessary inequality from (11). If every element of a `T`-cycle of length `l ≥ 1` with `k`
odd steps is `≥ N`, then `N (2^l - 3^k) ≤ M_{l,k}`. -/
theorem le_hhM_of_forall_ge {N n l : ℕ} (hl : 1 ≤ l) (hper : kstepT^[l] n = n)
    (hN : ∀ i, N ≤ kstepT^[i] n) : N * (2 ^ l - 3 ^ oddCount l n) ≤ hhM l (oddCount l n) := by
  obtain ⟨i, -, hi⟩ := exists_le_hhM' hl hper
  calc N * (2 ^ l - 3 ^ oddCount l n) = (2 ^ l - 3 ^ oddCount l n) * N := mul_comm _ _
    _ ≤ (2 ^ l - 3 ^ oddCount l n) * kstepT^[i] n := Nat.mul_le_mul_left _ (hN i)
    _ ≤ _ := hi

/-- The necessary length-only bound in (11), obtained using Lemma 7. With
`K = Nat.log 3 (2^l) = ⌊l log_3 2⌋`: if a `T`-cycle of length `l ≥ 1` has all
elements `≥ N`, then `N (2^l - 3^K) ≤ M_{l,K}`. -/
theorem le_hhM_log {N n l : ℕ} (hl : 1 ≤ l) (hper : kstepT^[l] n = n)
    (hN : ∀ i, N ≤ kstepT^[i] n) :
    N * (2 ^ l - 3 ^ Nat.log 3 (2 ^ l)) ≤ hhM l (Nat.log 3 (2 ^ l)) := by
  have h1 := le_hhM_of_forall_ge hl hper hN
  have h3 := three_pow_lt_two_pow_of_cycle hl hper
  have hkK : oddCount l n ≤ Nat.log 3 (2 ^ l) := Nat.le_log_of_pow_le (by norm_num) h3.le
  have hM : hhM l (oddCount l n) ≤ hhM l (Nat.log 3 (2 ^ l)) := (hhM_strictMono l).monotone hkK
  have hp : 3 ^ oddCount l n ≤ 3 ^ Nat.log 3 (2 ^ l) := Nat.pow_le_pow_right (by norm_num) hkK
  calc N * (2 ^ l - 3 ^ Nat.log 3 (2 ^ l)) ≤ N * (2 ^ l - 3 ^ oddCount l n) :=
        Nat.mul_le_mul_left _ (by omega)
    _ ≤ _ := h1.trans hM

/-! ## Lemma 9: the gcd of the rotations -/

lemma count_rotate (s : List Bool) (r : ℕ) : (s.rotate r).count true = s.count true :=
  (List.rotate_perm s r).count_eq true

lemma coprime_two_sub {l k : ℕ} (hl : 1 ≤ l)
    (h : 3 ^ k < 2 ^ l) : Nat.Coprime 2 (2 ^ l - 3 ^ k) := by
  rw [Nat.coprime_two_left]
  have h1 := three_pow_mod_two k
  have h2 : 2 ^ l % 2 = 0 := by
    obtain ⟨e, rfl⟩ : ∃ e, l = e + 1 := ⟨l - 1, by omega⟩
    rw [pow_succ]; simp
  rw [Nat.odd_iff]; omega

lemma coprime_three_sub {l k : ℕ} (hk : 1 ≤ k) (h : 3 ^ k < 2 ^ l) :
    Nat.Coprime 3 (2 ^ l - 3 ^ k) := by
  rw [Nat.Prime.coprime_iff_not_dvd Nat.prime_three]
  intro hd
  have h3 : 3 ∣ 3 ^ k := dvd_pow_self 3 (by omega)
  have : 3 ∣ 2 ^ l := by
    have := Nat.dvd_add hd h3
    rwa [Nat.sub_add_cancel h.le] at this
  have := Nat.Prime.dvd_of_dvd_pow Nat.prime_three this
  omega

/-- Paper eq. (13): `3 φ(1u) + (2^l - 3^k) = 2 φ(u1)`. -/
lemma phiW_rotate_true (u : List Bool) (h : 3 ^ (true :: u).count true < 2 ^ (u.length + 1)) :
    3 * phiW (true :: u) + (2 ^ (u.length + 1) - 3 ^ (true :: u).count true)
      = 2 * phiW (u ++ [true]) := by
  rw [phiW_cons_true, phiW_append_true]
  rw [List.count_cons_self] at h ⊢
  rw [pow_succ, pow_succ] at h ⊢
  omega

/-- One rotation step preserves `gcd(φ, 2^l - 3^k)`. -/
lemma gcd_rotate_one (t : List Bool) (hk : 1 ≤ t.count true)
    (h : 3 ^ t.count true < 2 ^ t.length) :
    Nat.gcd (phiW (t.rotate 1)) (2 ^ t.length - 3 ^ t.count true)
      = Nat.gcd (phiW t) (2 ^ t.length - 3 ^ t.count true) := by
  have hl : 1 ≤ t.length := by
    rcases t with _ | ⟨b, u⟩
    · simp at hk
    · simp
  have c2 := coprime_two_sub hl h
  have c3 := coprime_three_sub hk h
  rcases t with _ | ⟨b, u⟩
  · simp at hl
  rw [List.rotate_cons_succ, List.rotate_zero]
  cases b
  · rw [phiW_cons_false, phiW_append_false, Nat.Coprime.gcd_mul_left_cancel _ c2]
  · have key := phiW_rotate_true u h
    rw [List.length_cons] at c2 c3 ⊢
    rw [← Nat.Coprime.gcd_mul_left_cancel (phiW (u ++ [true])) c2, ← key,
      Nat.gcd_add_self_left, Nat.Coprime.gcd_mul_left_cancel _ c3]

/-- **Lemma 9** (Halbeisen–Hungerbühler). For a word `s` of length `l ≥ 1` with `k ≥ 1` ones and
`3^k < 2^l`, the gcd of `φ` over all rotations of `s` is `gcd(φ(s), 2^l - 3^k)`. -/
theorem gcd_rotate (s : List Bool) (hl : 1 ≤ s.length) (hk : 1 ≤ s.count true)
    (h : 3 ^ s.count true < 2 ^ s.length) :
    (range s.length).gcd (fun r => phiW (s.rotate r))
      = Nat.gcd (phiW s) (2 ^ s.length - 3 ^ s.count true) := by
  set D := 2 ^ s.length - 3 ^ s.count true
  have inv : ∀ r, Nat.gcd (phiW (s.rotate r)) D = Nat.gcd (phiW s) D := by
    intro r
    induction r with
    | zero => rw [List.rotate_zero]
    | succ r ih =>
      rw [← List.rotate_rotate, ← ih]
      have := gcd_rotate_one (s.rotate r) (by rwa [count_rotate])
        (by rwa [count_rotate, List.length_rotate])
      rwa [count_rotate, List.length_rotate] at this
  apply Nat.dvd_antisymm
  · -- the gcd of the rotations divides `φ(s)` and `D`
    have hG0 : (range s.length).gcd (fun r => phiW (s.rotate r)) ∣ phiW s := by
      have := Finset.gcd_dvd (s := range s.length) (f := fun r => phiW (s.rotate r))
        (mem_range.2 (show 0 < s.length by omega))
      rwa [List.rotate_zero] at this
    refine Nat.dvd_gcd hG0 ?_
    obtain ⟨r, hr, hsr⟩ : ∃ r, ∃ hr : r < s.length, s[r] = true := by
      have : true ∈ s := List.count_pos_iff.1 (show 0 < s.count true by omega)
      obtain ⟨r, hr, e⟩ := List.mem_iff_getElem.1 this
      exact ⟨r, hr, e⟩
    obtain ⟨u, hu⟩ : ∃ u, s.rotate r = true :: u := by
      rcases ht : s.rotate r with _ | ⟨b, u⟩
      · have := congrArg List.length ht
        rw [List.length_rotate, List.length_nil] at this; omega
      · refine ⟨u, ?_⟩
        have h0 : (s.rotate r)[0]'(by simp; omega) = s[r] := by
          rw [List.getElem_rotate]; congr 1; rw [zero_add, Nat.mod_eq_of_lt hr]
        simp only [ht, List.getElem_cons_zero] at h0
        rw [h0, hsr]
    have hlen : u.length + 1 = s.length := by
      have := congrArg List.length hu; simp at this; omega
    have hcnt : (true :: u).count true = s.count true := by rw [← hu, count_rotate]
    have key := phiW_rotate_true u (by rw [hcnt, hlen]; exact h)
    rw [hlen, hcnt] at key
    have hx : (range s.length).gcd (fun r => phiW (s.rotate r)) ∣ phiW (true :: u) := by
      rw [← hu]; exact Finset.gcd_dvd (mem_range.2 hr)
    have hy : (range s.length).gcd (fun r => phiW (s.rotate r)) ∣ phiW (u ++ [true]) := by
      have e : u ++ [true] = s.rotate ((r + 1) % s.length) := by
        rw [List.rotate_mod, ← List.rotate_rotate, hu, List.rotate_cons_succ, List.rotate_zero]
      rw [e]; exact Finset.gcd_dvd (mem_range.2 (Nat.mod_lt _ (by omega)))
    have h3x := Dvd.dvd.mul_left hx 3
    have h2y := Dvd.dvd.mul_left hy 2
    rw [← key] at h2y
    exact (Nat.dvd_add_right h3x).1 h2y
  · refine Finset.dvd_gcd fun r _ => ?_
    rw [← inv r]
    exact Nat.gcd_dvd_left _ _

/-! ## Small sanity checks -/

example : phiW [true, false, true] = 7 := by decide
example : hhM 5 3 = 3 ^ 2 * 2 ^ 0 + 3 * 2 ^ 1 + 2 ^ 3 := by decide
example : christoffel 5 3 = [true, true, false, true, false] := by decide
example : phiW (christoffel 5 3) = hhM 5 3 := by decide

end Collatz.HH

/-! ## Axioms -/
