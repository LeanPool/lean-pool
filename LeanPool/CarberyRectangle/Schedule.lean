/-
Copyright (c) 2026 Vjekoslav Kovač. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vjekoslav Kovač
-/

-- Adapted from the upstream formalization for Lean Pool.

module

public import Mathlib.Data.Nat.Log
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum

/-!
# The reserved digits and terminal blocks of the quantitative construction

Rounds are numbered from zero. The label in round `r` stores the first `r`
ternary digits and encodes the final, nonzero digit by an element of `Fin 2`.
All word and field coordinates in this module are indexed from zero.
-/

@[expose] public section
namespace Carbery.Schedule

/-- A ternary digit, represented in the field of order three. -/
abbrev Digit := ZMod 3
/-- The word prefix and nonzero last digit of a tag in round `r`. -/
abbrev Tags (r : ℕ) := (Fin r → Digit) × Fin 2
/-- A round index and a tag in that round. -/
abbrev Label (R : ℕ) := (r : Fin R) × Tags r.val

/-- The height of the first field whose degree is at least twice the block length. -/
def start (s : ℕ) := Nat.clog 2 (2 * s)

/-- The field height after the rounds strictly preceding the given round. -/
def before (s r : ℕ) := start s + (3 ^ r - 1)

theorem before_succ (s r : ℕ) :
    before s (r + 1) = before s r + 2 * 3 ^ r := by
  have hp := Nat.pow_pos (by decide : 0 < 3) (n := r)
  unfold before
  rw [pow_succ]
  omega

theorem before_strict (s : ℕ) : StrictMono (before s) := by
  apply strictMono_nat_of_lt_succ
  intro r
  rw [before_succ]
  have := Nat.pow_pos (by decide : 0 < 3) (n := r)
  omega

/-- Enumerate the tags in one round to assign successive field levels. -/
noncomputable def tagIndex (r : ℕ) : Tags r ≃ Fin (2 * 3 ^ r) :=
  Fintype.equivFinOfCardEq (by simp [Tags, ZMod.card, mul_comm])

/-- The field height assigned to a label in the schedule. -/
noncomputable def level {R} (s : ℕ) (l : Label R) : ℕ :=
  before s l.1.val + 1 + (tagIndex _ l.2).val

theorem before_lt_level {R} (s : ℕ) (l : Label R) :
    before s l.1.val < level s l := by unfold level; omega

theorem level_le_after {R} (s : ℕ) (l : Label R) :
    level s l ≤ before s (l.1.val + 1) := by
  rw [before_succ]
  unfold level
  have := (tagIndex _ l.2).isLt
  omega

theorem level_le_ambient {R} (s : ℕ) (l : Label R) :
    level s l ≤ before s R :=
  (level_le_after s l).trans ((before_strict s).monotone l.1.isLt)

theorem level_le_later {R} (s : ℕ) {a b : Label R} (hab : a.1 < b.1) :
    level s a ≤ before s b.1.val :=
  (level_le_after s a).trans ((before_strict s).monotone hab)

theorem round_mono {R s} {a b : Label R} (hab : level s a ≤ level s b) : a.1 ≤ b.1 := by
  by_contra! h
  have := level_le_later s h
  have := before_lt_level s a
  omega

theorem level_inj {R} (s : ℕ) : Function.Injective (@level R s) := by
  rintro ⟨r, a⟩ ⟨t, b⟩ h
  have e : r = t := le_antisymm (round_mono h.le) (round_mono h.ge)
  subst t
  have h' : tagIndex r a = tagIndex r b := Fin.ext (by simpa [level] using h)
  have := (tagIndex r).injective h'
  subst b
  rfl

/-- Height upper bound used in the triple-logarithm estimate. -/
theorem height_le (s R : ℕ) : before s R ≤ 2 * s + 3 ^ R := by
  have h : start s ≤ 2 * s := Nat.clog_le_of_le_pow (Nat.le_of_lt (Nat.lt_two_pow_self))
  have := Nat.pow_pos (by decide : 0 < 3) (n := R)
  unfold before
  omega

theorem s_le_height (s : ℕ) (_hs : 0 < s) : s ≤ before s (3 ^ s) := by
  have h : s < 3 ^ s :=
    (Nat.lt_two_pow_self).trans_le (Nat.pow_le_pow_left (by decide : 2 ≤ 3) _)
  have h' : 3 ^ s < 3 ^ (3 ^ s) :=
    (Nat.lt_two_pow_self).trans_le (Nat.pow_le_pow_left (by decide : 2 ≤ 3) _)
  unfold before
  omega

theorem degree_strict : StrictMono (fun k : ℕ ↦ (2 : ℕ) ^ k) :=
  pow_right_strictMono₀ (by decide : 1 < 2)

theorem initial_degree (s : ℕ) : 2 * s ≤ 2 ^ start s :=
  Nat.le_pow_clog (by decide) _

theorem initial_le_before (s r : ℕ) : start s ≤ before s r := by unfold before; omega

theorem degree_before (s r : ℕ) : 2 * s ≤ 2 ^ before s r :=
  (initial_degree s).trans (degree_strict.monotone (initial_le_before s r))

theorem s_le_degree {R} (s : ℕ) (l : Label R) : s ≤ 2 ^ level s l := by
  have := degree_before s l.1.val
  have h : 2 ^ before s l.1.val < 2 ^ level s l := degree_strict (before_lt_level s l)
  omega

/-- The full digit word in the ambient field after the schedule. -/
abbrev Word (s R : ℕ) := Fin (2 ^ before s R) → Digit

/-- The coordinate reserved for the specified round. -/
def reserved {R} (s : ℕ) (i : Fin R) : Fin (2 ^ before s R) :=
  ⟨2 ^ before s i.val, degree_strict ((before_strict s) i.isLt)⟩

/-- A coordinate in the last block of the field assigned to a label. -/
noncomputable def top {R} (s : ℕ) (_hs : 0 < s) (l : Label R) (j : Fin s) :
    Fin (2 ^ before s R) :=
  ⟨2 ^ level s l - s + j.val, by
    have := s_le_degree s l
    have := degree_strict.monotone (level_le_ambient s l)
    have := j.isLt
    omega⟩

theorem top_lt_end {R s} (hs : 0 < s) (l : Label R) (j : Fin s) :
    (top s hs l j).val < 2 ^ level s l := by
  have := s_le_degree s l
  have := j.isLt
  unfold top
  dsimp only
  omega

theorem top_above {s k h : ℕ} (hs : 0 < s) (hh : 2 * s ≤ 2 ^ h) (hk : h < k) :
    2 ^ h < 2 ^ k - s := by
  have H := degree_strict.monotone (show h + 1 ≤ k by omega)
  change 2 ^ (h + 1) ≤ 2 ^ k at H
  rw [pow_succ] at H
  omega

theorem top_after_before {R s} (hs : 0 < s) (l : Label R) :
    2 ^ before s l.1.val < 2 ^ level s l - s :=
  top_above hs (degree_before _ _) (before_lt_level s l)

theorem top_after_earlier {R s} (hs : 0 < s) {a b : Label R} (h : level s a < level s b) :
    2 ^ level s a < 2 ^ level s b - s :=
  top_above hs ((degree_before s a.1.val).trans
    (degree_strict.monotone (before_lt_level s a).le)) h

theorem reserved_inj {R} (s : ℕ) : Function.Injective (@reserved R s) := by
  intro i j h
  exact Fin.ext ((before_strict s).injective (degree_strict.injective (congrArg Fin.val h)))

theorem top_inj {R s} (hs : 0 < s) :
    Function.Injective (fun p : Label R × Fin s ↦ top s hs p.1 p.2) := by
  rintro ⟨a, i⟩ ⟨b, j⟩ h
  have eqv : (top s hs a i).val = (top s hs b j).val := congrArg Fin.val h
  have e : level s a = level s b := by
    rcases lt_trichotomy (level s a) (level s b) with hlt | he | hgt
    · have hlow := top_lt_end hs a i
      have hhigh := top_after_earlier hs hlt
      rw [eqv] at hlow
      change 2 ^ level s b - s + j.val < _ at hlow
      omega
    · exact he
    · have hlow := top_lt_end hs b j
      have hhigh := top_after_earlier hs hgt
      rw [← eqv] at hlow
      change 2 ^ level s a - s + i.val < _ at hlow
      omega
  have := level_inj s e
  subst b
  have e' : i = j := Fin.ext (by simpa [top] using eqv)
  subst j
  rfl

theorem reserved_ne_top {R s} (hs : 0 < s) (i : Fin R) (l : Label R) (j : Fin s) :
    reserved s i ≠ top s hs l j := by
  intro h
  have e := congrArg Fin.val h
  by_cases hi : i ≤ l.1
  · have hlow := degree_strict.monotone ((before_strict s).monotone (show i.val ≤ l.1.val from hi))
    have hhigh := top_after_before hs l
    change 2 ^ before s i.val = 2 ^ level s l - s + j.val at e
    omega
  · have hlow := degree_strict.monotone ((level_le_after s l).trans
      ((before_strict s).monotone (show l.1.val + 1 ≤ i.val by exact lt_of_not_ge hi)))
    have hhigh := top_lt_end hs l j
    change 2 ^ before s i.val = _ at e
    omega

/-- Interpret the two possible terminal digits as one and two in the ternary field. -/
def nonzeroDigit (j : Fin 2) : Digit := (j.val + 1 : ℕ)

theorem nonzeroDigit_ne (j : Fin 2) : nonzeroDigit j ≠ 0 := by
  fin_cases j <;> decide

theorem nonzeroDigit_inj : Function.Injective nonzeroDigit := by
  intro i j h
  fin_cases i <;> fin_cases j <;> first | rfl | exact ((by decide : ¬ _) h).elim

/-- Read a label as its tag, extended by zeros beyond its terminal digit. -/
def word {R} (l : Label R) (i : ℕ) : Digit :=
  if h : i < l.1.val then l.2.1 ⟨i, h⟩
  else if i = l.1.val then nonzeroDigit l.2.2 else 0

@[simp] theorem word_last {R} (l : Label R) : word l l.1.val = nonzeroDigit l.2.2 := by
  simp [word]

theorem word_prefix_inj {R} {a b : Label R}
    (h : ∀ i : Fin R, i ≤ a.1 → i ≤ b.1 → word a i.val = word b i.val)
    (he : a.1 = b.1) : a = b := by
  rcases a with ⟨r, f, j⟩
  rcases b with ⟨t, g, k⟩
  change r = t at he
  subst t
  have e : f = g := by
    funext i
    let i' : Fin R := ⟨i.val, i.isLt.trans r.isLt⟩
    simpa [i', word, i.isLt] using h i' (show i.val ≤ r.val from i.isLt.le)
      (show i.val ≤ r.val from i.isLt.le)
  have d : j = k := nonzeroDigit_inj (by simpa [word] using h r le_rfl le_rfl)
  subst g
  subst k
  rfl

theorem word_injective {R} {a b : Label R} (h : ∀ i : Fin R, word a i.val = word b i.val) :
    a = b := by
  apply word_prefix_inj (fun i _ _ ↦ h i)
  apply le_antisymm
  · by_contra! hn
    have hh := h a.1
    have hr : ¬ a.1.val = b.1.val := Nat.ne_of_gt hn
    exact nonzeroDigit_ne a.2.2 (by simpa [word, hr, Nat.not_lt_of_ge hn.le] using hh)
  · by_contra! hn
    have hh := (h b.1).symm
    have hr : ¬ b.1.val = a.1.val := Nat.ne_of_gt hn
    exact nonzeroDigit_ne b.2.2 (by simpa [word, hr, Nat.not_lt_of_ge hn.le] using hh)

/-- The prescribed terminal block is one followed by zeros. -/
def marker {s : ℕ} (j : Fin s) : Digit := if j.val = 0 then 1 else 0

/-- A cylinder fixes the tag and marker and excludes earlier matching markers. -/
def Cyl {R} (s : ℕ) (hs : 0 < s) (l : Label R) (x : Word s R) : Prop :=
  (∀ i : Fin R, i ≤ l.1 → x (reserved s i) = word l i.val) ∧
  (∀ j, x (top s hs l j) = marker j) ∧
  (∀ a : Label R, a.1 < l.1 →
    (∀ i : Fin R, i ≤ a.1 → word l i.val = word a i.val) →
    ¬ ∀ j, x (top s hs a j) = marker j)

/-- The words in the cylinder supported in the field assigned to the label. -/
def X {R} (s : ℕ) (hs : 0 < s) (l : Label R) (x : Word s R) : Prop :=
  Cyl s hs l x ∧ ∀ j, 2 ^ level s l ≤ j.val → x j = 0

theorem cyl_disjoint {R s} {hs : 0 < s} {a b : Label R} {x : Word s R}
    (ha : Cyl s hs a x) (hb : Cyl s hs b x) : a = b := by
  rcases lt_trichotomy a.1 b.1 with h | h | h
  · exact (hb.2.2 a h (fun i hi ↦ (hb.1 i (hi.trans h.le)).symm.trans (ha.1 i hi)) ha.2.1).elim
  · exact word_prefix_inj (fun i hi hj ↦ (ha.1 i hi).symm.trans (hb.1 i hj)) h
  · exact (ha.2.2 b h (fun i hi ↦ (ha.1 i (hi.trans h.le)).symm.trans (hb.1 i hi)) hb.2.1).elim

theorem cyl_congr {R s} {hs : 0 < s} {a : Label R} {x y : Word s R}
    (h : ∀ j, j.val < 2 ^ level s a → x j = y j) (hy : Cyl s hs a y) : Cyl s hs a x := by
  refine ⟨fun i hi ↦ ?_, fun j ↦ ?_, fun b hba hw hbx ↦ ?_⟩
  · exact (h _ (degree_strict (((before_strict s).monotone (show i.val ≤ a.1.val from hi)).trans_lt
      (before_lt_level s a)))).trans (hy.1 i hi)
  · exact (h _ (top_lt_end hs a j)).trans (hy.2.1 j)
  · apply hy.2.2 b hba hw
    intro j
    have hj := (top_lt_end hs b j).trans_le (degree_strict.monotone
      ((level_le_later s hba).trans (before_lt_level s a).le))
    rw [← h _ hj]
    exact hbx j

theorem X_reserved {R s} {hs : 0 < s} {a : Label R} {x : Word s R} (hx : X s hs a x) (i : Fin R) :
    x (reserved s i) = word a i.val := by
  by_cases h : i ≤ a.1
  · exact hx.1.1 i h
  · have hi : a.1.val < i.val := lt_of_not_ge h
    have he := (level_le_after s a).trans ((before_strict s).monotone hi)
    rw [hx.2 _ (degree_strict.monotone he)]
    simp [word, Nat.not_lt_of_ge hi.le, Nat.ne_of_gt hi]

theorem X_high {R s} {hs : 0 < s} {a : Label R} {x : Word s R} (hx : X s hs a x) :
    ∀ i, 2 ^ level s a - s + 1 ≤ i.val → x i = 0 := by
  intro i hi
  by_cases hb : 2 ^ level s a ≤ i.val
  · exact hx.2 i hb
  · let j : Fin s := ⟨i.val - (2 ^ level s a - s), by
      have := s_le_degree s a
      omega⟩
    have he : top s hs a j = i := by apply Fin.ext; dsimp [top, j]; omega
    have hj : j.val ≠ 0 := by dsimp [j]; omega
    rw [← he, hx.1.2.1, marker, ite_eq_right hj]

theorem X_one {R s} {hs : 0 < s} {a : Label R} {x : Word s R} (hx : X s hs a x) :
    ∀ i, i.val = 2 ^ level s a - s → x i = 1 := by
  intro i hi
  let z : Fin s := ⟨0, hs⟩
  have h : top s hs a z = i := by apply Fin.ext; simpa [top, z] using hi.symm
  rw [← h, hx.1.2.1]
  rfl

theorem X_parallel_tags {R s} {hs : 0 < s} {k a b : Label R} {x y z u : Word s R}
    (hx : X s hs k x) (hy : X s hs k y) (hz : X s hs a z) (hu : X s hs b u)
    (he : x - y = z - u) : a = b := by
  apply word_injective
  intro i
  have ed := congrFun he (reserved s i)
  simp only [Pi.sub_apply, X_reserved hx, X_reserved hy, X_reserved hz, X_reserved hu,
    sub_self] at ed
  exact sub_eq_zero.mp ed.symm

theorem X_cylinder_disjoint {R s} {hs : 0 < s} {a b : Label R} {x y : Word s R}
    (hx : X s hs a x) (hy : X s hs b y)
    (h : ∀ i, i.val < 2 ^ level s b → x i = y i) : a = b :=
  cyl_disjoint hx.1 (cyl_congr h hy.1)

end Carbery.Schedule
