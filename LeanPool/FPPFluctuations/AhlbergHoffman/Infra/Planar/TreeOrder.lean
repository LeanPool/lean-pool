/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Infra.Planar.LineOrient
public import Mathlib.Order.PiLex
import Mathlib.Tactic.Ring

/-!
# The circular order of rays from a common root

Rays from a common root which never meet again once they part (`TreeLike`) form a plane tree.
Its circular order of ends is the cyclic order of the lexicographic codes `rayCode g`, whose
`k`-th digit records the counterclockwise rank of the `k`-th step of `g` after the step back.

* `eq_of_rayCode_eq`, `eq_of_rayCode_mem_Icc`: a code determines its ray, and the rays sharing a
  prefix have codes forming an interval;
* `lineOfRays`: the line in along one ray and out along another;
* `rayCode_add`, `treeSBtw_rot90_iff`, `treeSBtw_reflect_iff`: invariance of the circular order
  under translations, quarter turns and reflection.
-/

@[expose] public section

open Filter SimpleGraph

namespace AhlbergHoffman.Planar

/-- Once they part, `g` and `h` never meet again: a common vertex is reached at the same index,
after the same prefix. -/
def TreeLike (g h : ℕ → ℤ × ℤ) : Prop := ∀ i j, g i = h j → i = j ∧ ∀ k ≤ i, g k = h k

/-- The last index at which `g` and `h` agree. The theorems assume `g 0 = h 0` and `g ≠ h`; for
equal sequences the value is `0`. -/
noncomputable def splitIndex (g h : ℕ → ℤ × ℤ) : ℕ := sInf {n | g (n + 1) ≠ h (n + 1)}

section Split

variable {g h : ℕ → ℤ × ℤ}

theorem splitIndex_spec (h0 : g 0 = h 0) (hne : g ≠ h) :
    (∀ k ≤ splitIndex g h, g k = h k) ∧ g (splitIndex g h + 1) ≠ h (splitIndex g h + 1) := by
  have hex : {n | g (n + 1) ≠ h (n + 1)}.Nonempty := by
    by_contra hcon
    simp only [Set.not_nonempty_iff_eq_empty, Set.eq_empty_iff_forall_notMem, Set.mem_ofPred_eq,
      not_not] at hcon
    exact hne (funext fun n => by cases n with | zero => exact h0 | succ n => exact hcon n)
  refine ⟨fun k hk => ?_, Nat.sInf_mem hex⟩
  cases k with
  | zero => exact h0
  | succ k =>
    have := Nat.notMem_of_lt_sInf (show k < splitIndex g h by omega)
    simpa using this

theorem splitIndex_eq {d : ℕ} (hagree : ∀ k ≤ d, g k = h k) (hne : g (d + 1) ≠ h (d + 1)) :
    splitIndex g h = d := by
  apply le_antisymm (Nat.sInf_le hne)
  apply le_csInf ⟨d, hne⟩
  intro m hm
  by_contra hlt
  simp only [not_le] at hlt
  exact hm (hagree (m + 1) (by omega))

theorem splitIndex_comm (h0 : g 0 = h 0) (hne : g ≠ h) : splitIndex h g = splitIndex g h := by
  obtain ⟨h1, h2⟩ := splitIndex_spec h0 hne
  exact splitIndex_eq (fun k hk => (h1 k hk).symm) (Ne.symm h2)

theorem TreeLike.ne_of_lt_left (ht : TreeLike g h) (h0 : g 0 = h 0) (hne : g ≠ h) {i j : ℕ}
    (hi : splitIndex g h < i) : g i ≠ h j := by
  intro e
  obtain ⟨rfl, hk⟩ := ht i j e
  exact (splitIndex_spec h0 hne).2 (hk _ hi)

theorem TreeLike.ne_of_lt_right (ht : TreeLike g h) (h0 : g 0 = h 0) (hne : g ≠ h) {i j : ℕ}
    (hj : splitIndex g h < j) : g i ≠ h j := by
  intro e
  obtain ⟨rfl, hk⟩ := ht i j e
  exact (splitIndex_spec h0 hne).2 (hk _ hj)

end Split

/-! ### The line formed by two rays -/

/-- The line running in along `a` from infinity to the vertex where `a` and `b` part, then out
along `b`. -/
noncomputable def lineOfRays (a b : ℕ → ℤ × ℤ) : ℤ → ℤ × ℤ := fun n =>
  if 0 ≤ n then b (splitIndex a b + n.toNat) else a (splitIndex a b + n.natAbs)

theorem lineOfRays_natCast (a b : ℕ → ℤ × ℤ) (n : ℕ) :
    lineOfRays a b n = b (splitIndex a b + n) := by
  simp [lineOfRays]

theorem lineOfRays_neg (a b : ℕ → ℤ × ℤ) {n : ℕ} (hn : 1 ≤ n) :
    lineOfRays a b (-(n : ℤ)) = a (splitIndex a b + n) := by
  simp only [lineOfRays]
  rw [ite_eq_right (by omega)]
  simp

theorem lineOfRays_neg' {a b : ℕ → ℤ × ℤ} (h0 : a 0 = b 0) (hne : a ≠ b) (n : ℕ) :
    lineOfRays a b (-(n : ℤ)) = a (splitIndex a b + n) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [Nat.cast_zero, neg_zero, add_zero] at *
    exact ((splitIndex_spec h0 hne).1 _ le_rfl).symm
  · exact lineOfRays_neg a b hn

theorem range_lineOfRays_subset (a b : ℕ → ℤ × ℤ) :
    Set.range (lineOfRays a b) ⊆ Set.range a ∪ Set.range b := by
  rintro _ ⟨n, rfl⟩
  unfold lineOfRays
  split_ifs
  · exact Or.inr ⟨_, rfl⟩
  · exact Or.inl ⟨_, rfl⟩

theorem isLine_lineOfRays {a b : ℕ → ℤ × ℤ} (ha : IsRay squareLattice a)
    (hb : IsRay squareLattice b) (h0 : a 0 = b 0) (hab : TreeLike a b) (hne : a ≠ b) :
    IsLine squareLattice (lineOfRays a b) := by
  set d := splitIndex a b
  have hval : ∀ n : ℤ, lineOfRays a b n =
      if 0 ≤ n then b (d + n.toNat) else a (d + n.natAbs) := fun n => rfl
  constructor
  · intro n
    rw [hval, hval]
    split_ifs with h1 h2 h2
    · rw [show (n + 1).toNat = n.toNat + 1 by omega, ← add_assoc]; exact hb.adj _
    · omega
    · have : n = -1 := by omega
      subst this
      simp only [Int.reduceNeg, Int.natAbs_neg, Int.natAbs_one, show (-1 + 1 : ℤ).toNat = 0 by rfl,
        add_zero]
      rw [← (splitIndex_spec h0 hne).1 d le_rfl]
      exact (ha.adj d).symm
    · rw [show n.natAbs = (n + 1).natAbs + 1 by omega, ← add_assoc]; exact (ha.adj _).symm
  · intro n m hnm
    rw [hval, hval] at hnm
    split_ifs at hnm with h1 h2 h2
    · have := hb.injective hnm; omega
    · -- `b (d + i) = a (d + j)` with `j ≥ 1`
      exfalso
      exact hab.ne_of_lt_left h0 hne (i := d + m.natAbs) (j := d + n.toNat) (by omega) hnm.symm
    · exfalso
      exact hab.ne_of_lt_left h0 hne (i := d + n.natAbs) (j := d + m.toNat) (by omega) hnm
    · have := ha.injective hnm; omega

/-! ### Codes of rays -/

/-- The `k`-th digit of the code of `g`: the direction of the first step for `k = 0`, and for
`k ≥ 1` the counterclockwise rank (`0`, `1`, `2`) of the step out of `g k` among the three
directions after the step back to `g (k - 1)`. -/
def turnDigit (g : ℕ → ℤ × ℤ) (k : ℕ) : Fin 4 :=
  if k = 0 then dirIndex (g 1 - g 0)
  else dirIndex (g (k + 1) - g k) - dirIndex (g (k - 1) - g k) - 1

/-- The code of a ray, ordered lexicographically: the planar order of the ends of a tree. -/
def rayCode (g : ℕ → ℤ × ℤ) : Lex (ℕ → Fin 4) := toLex (turnDigit g)

/-- Counterclockwise circular order of three rays in a plane tree: `g₂` is strictly between `g₁`
and `g₃`. -/
def TreeSBtw (g₁ g₂ g₃ : ℕ → ℤ × ℤ) : Prop :=
  rayCode g₁ < rayCode g₂ ∧ rayCode g₂ < rayCode g₃ ∨
    rayCode g₂ < rayCode g₃ ∧ rayCode g₃ < rayCode g₁ ∨
    rayCode g₃ < rayCode g₁ ∧ rayCode g₁ < rayCode g₂

theorem treeSBtw_iff_sbtw (g₁ g₂ g₃ : ℕ → ℤ × ℤ) :
    TreeSBtw g₁ g₂ g₃ ↔
      letI := LinearOrder.toCircularOrder (Lex (ℕ → Fin 4))
      sbtw (rayCode g₁) (rayCode g₂) (rayCode g₃) := Iff.rfl

theorem rayCode_lt_iff (g h : ℕ → ℤ × ℤ) :
    rayCode g < rayCode h ↔
      ∃ i, (∀ j < i, turnDigit g j = turnDigit h j) ∧ turnDigit g i < turnDigit h i := Iff.rfl

section Digits

variable {g h : ℕ → ℤ × ℤ}

theorem turnDigit_congr {k : ℕ} (e0 : g k = h k) (e1 : g (k + 1) = h (k + 1))
    (e2 : g (k - 1) = h (k - 1)) : turnDigit g k = turnDigit h k := by
  unfold turnDigit
  split_ifs with hk
  · subst hk; simp only [zero_add] at e1; rw [e1, e0]
  · rw [e0, e1, e2]

theorem turnDigit_eq_of_agree {m : ℕ} (hgh : ∀ i ≤ m, g i = h i) {k : ℕ} (hk : k < m) :
    turnDigit g k = turnDigit h k :=
  turnDigit_congr (hgh k hk.le) (hgh (k + 1) hk) (hgh (k - 1) (by omega))

theorem turnDigit_ne_of (hg : ∀ n, squareLattice.Adj (g n) (g (n + 1)))
    (hh : ∀ n, squareLattice.Adj (h n) (h (n + 1))) {k : ℕ} (hagree : ∀ i ≤ k, g i = h i)
    (hne : g (k + 1) ≠ h (k + 1)) : turnDigit g k ≠ turnDigit h k := by
  intro he
  apply hne
  have e0 := hagree k le_rfl
  unfold turnDigit at he
  split_ifs at he with hk
  · subst hk
    rw [hagree 0 le_rfl] at he
    exact eq_of_dirIndex_sub_eq (by rw [← e0]; exact hg 0) (hh 0) (by simpa using he)
  · have e2 := hagree (k - 1) (by omega)
    rw [e0, e2] at he
    have he' : dirIndex (g (k + 1) - h k) = dirIndex (h (k + 1) - h k) := by
      have := congrArg (· + dirIndex (h (k - 1) - h k) + 1) he
      simpa using this
    exact eq_of_dirIndex_sub_eq (by rw [← e0]; exact hg k) (hh k) he'

theorem rayCode_lt_iff_of_split {k : ℕ} (hagree : ∀ i < k, turnDigit g i = turnDigit h i)
    (hne : turnDigit g k ≠ turnDigit h k) :
    rayCode g < rayCode h ↔ turnDigit g k < turnDigit h k := by
  rw [rayCode_lt_iff]
  constructor
  · rintro ⟨i, hi, hlt⟩
    rcases lt_trichotomy i k with h1 | rfl | h1
    · exact absurd (hagree i h1) hlt.ne
    · exact hlt
    · exact absurd (hi k h1) hne
  · intro hlt
    exact ⟨k, hagree, hlt⟩

end Digits

theorem eq_of_rayCode_eq {g h : ℕ → ℤ × ℤ} (hg : ∀ n, squareLattice.Adj (g n) (g (n + 1)))
    (hh : ∀ n, squareLattice.Adj (h n) (h (n + 1))) (h0 : g 0 = h 0)
    (hc : rayCode g = rayCode h) : g = h := by
  have hd : turnDigit g = turnDigit h := toLex.injective hc
  have key : ∀ n, ∀ i ≤ n, g i = h i := by
    intro n
    induction n with
    | zero => intro i hi; rw [Nat.le_zero.1 hi]; exact h0
    | succ n ih =>
      intro i hi
      rcases Nat.lt_or_ge i (n + 1) with h1 | h1
      · exact ih i (by omega)
      · have : i = n + 1 := by omega
        subst this
        by_contra hne
        exact turnDigit_ne_of hg hh ih hne (congrFun hd n)
  exact funext fun n => key n n le_rfl

/-- Cylinders are intervals: a code between the codes of two rays sharing the first `m` steps
belongs to a ray sharing them too. -/
theorem eq_of_rayCode_mem_Icc {g h k : ℕ → ℤ × ℤ} (hg : ∀ n, squareLattice.Adj (g n) (g (n + 1)))
    (hh : ∀ n, squareLattice.Adj (h n) (h (n + 1)))
    (h0 : h 0 = g 0) {m : ℕ} (hgk : ∀ i ≤ m, g i = k i) (hgh : rayCode g ≤ rayCode h)
    (hhk : rayCode h ≤ rayCode k) : ∀ i ≤ m, h i = g i := by
  -- the digits of `h` below `m` are those of `g`
  have hdig : ∀ i < m, turnDigit h i = turnDigit g i := by
    intro i hi
    induction i using Nat.strong_induction_on with
    | _ i ih =>
      by_contra hne
      have hgk' : turnDigit g i = turnDigit k i := turnDigit_eq_of_agree hgk hi
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · -- `h < g`
        have : rayCode h < rayCode g :=
          (rayCode_lt_iff_of_split (fun j hj => ih j hj (by omega)) hne).2 hlt
        exact absurd hgh (not_le.2 this)
      · -- `k < h`
        have hne' : turnDigit k i ≠ turnDigit h i := by rw [← hgk']; exact Ne.symm hne
        have : rayCode k < rayCode h := by
          refine (rayCode_lt_iff_of_split (fun j hj => ?_) hne').2 (by rw [← hgk']; exact hgt)
          rw [← turnDigit_eq_of_agree hgk (by omega)]
          exact (ih j hj (by omega)).symm
        exact absurd hhk (not_le.2 this)
  have key : ∀ n ≤ m, ∀ i ≤ n, h i = g i := by
    intro n
    induction n with
    | zero => intro _ i hi; rw [Nat.le_zero.1 hi]; exact h0
    | succ n ihn =>
      intro hn i hi
      rcases Nat.lt_or_ge i (n + 1) with h1 | h1
      · exact ihn (by omega) i (by omega)
      · have : i = n + 1 := by omega
        subst this
        by_contra hne
        exact turnDigit_ne_of hh hg (ihn (by omega)) hne (hdig n (by omega))
  exact fun i hi => key m le_rfl i hi

/-! ### Translations, quarter turns and reflection -/

/-- Cyclic betweenness for a linear order. -/
def Cyc {α : Type*} [LinearOrder α] (a b c : α) : Prop := a < b ∧ b < c ∨ b < c ∧ c < a ∨ c < a ∧ a
< b

theorem treeSBtw_iff_cyc (g₁ g₂ g₃ : ℕ → ℤ × ℤ) :
    TreeSBtw g₁ g₂ g₃ ↔ Cyc (rayCode g₁) (rayCode g₂) (rayCode g₃) := Iff.rfl

/-- Moving a top block of a linear order to the bottom preserves the cyclic order. -/
theorem cyc_iff_of_rotate {α : Type*} [LinearOrder α] (f : α → α) (P : α → Prop)
    (hP : ∀ x y, P x → ¬ P y → y < x) (hf1 : ∀ x y, P x → ¬ P y → f x < f y)
    (hf2 : ∀ x y, (P x ↔ P y) → (f x < f y ↔ x < y)) (x y z : α) :
    Cyc (f x) (f y) (f z) ↔ Cyc x y z := by
  have T : ∀ a b, P a → ¬ P b → (f a < f b) = True ∧ (f b < f a) = False ∧ (a < b) = False ∧
      (b < a) = True := fun a b ha hb => by
    have h1 := hf1 a b ha hb; have h2 := hP a b ha hb
    refine ⟨eq_true h1, eq_false (not_lt.2 h1.le), eq_false (not_lt.2 h2.le), eq_true h2⟩
  have S : ∀ a b, (P a ↔ P b) → (f a < f b) = (a < b) := fun a b h => propext (hf2 a b h)
  unfold Cyc
  by_cases px : P x <;> by_cases py : P y <;> by_cases pz : P z
  · simp only [S x y (by tauto), S y z (by tauto), S z x (by tauto)]
  · obtain ⟨-, -, b3, b4⟩ := T x z px pz
    obtain ⟨c1, -, c3, -⟩ := T y z py pz
    obtain ⟨-, a2, -, -⟩ := T x z px pz
    simp only [S x y (by tauto), c1, c3, a2, b4]; tauto
  · obtain ⟨a1, -, a3, -⟩ := T x y px py
    obtain ⟨-, c2, -, c4⟩ := T z y pz py
    simp only [a1, a3, c2, c4, S z x (by tauto)]; tauto
  · obtain ⟨a1, -, a3, -⟩ := T x y px py
    obtain ⟨-, b2, -, b4⟩ := T x z px pz
    simp only [a1, a3, S y z (by tauto), b2, b4]; tauto
  · obtain ⟨-, a2, -, a4⟩ := T y x py px
    obtain ⟨b1, -, b3, -⟩ := T z x pz px
    simp only [a2, a4, S y z (by tauto), b1, b3]; tauto
  · obtain ⟨-, a2, -, a4⟩ := T y x py px
    obtain ⟨b1, -, b3, -⟩ := T y z py pz
    simp only [a2, a4, b1, b3, S z x (by tauto)]; tauto
  · obtain ⟨-, b2, -, b4⟩ := T z y pz py
    obtain ⟨c1, -, c3, -⟩ := T z x pz px
    simp only [S x y (by tauto), b2, b4, c1, c3]; tauto
  · simp only [S x y (by tauto), S y z (by tauto), S z x (by tauto)]

theorem cyc_of_antitone {α : Type*} [LinearOrder α] (f : α → α) (S : Set α)
    (hf : ∀ x ∈ S, ∀ y ∈ S, f x < f y ↔ y < x) {x y z : α} (hx : x ∈ S) (hy : y ∈ S)
    (hz : z ∈ S) : Cyc (f x) (f y) (f z) ↔ Cyc z y x := by
  unfold Cyc
  rw [hf x hx y hy, hf y hy z hz, hf z hz x hx]
  tauto

theorem rayCode_add (g : ℕ → ℤ × ℤ) (v : ℤ × ℤ) : rayCode (fun n => g n + v) = rayCode g := by
  unfold rayCode turnDigit
  congr 1
  funext k
  simp only [add_sub_add_right_eq_sub]

theorem toLex_lt_iff (x y : ℕ → Fin 4) :
    toLex x < toLex y ↔ ∃ i, (∀ j < i, x j = y j) ∧ x i < y i := Iff.rfl

/-- Adding one to the first digit (a quarter turn of all first steps). -/
def shiftFirst (c : ℕ → Fin 4) : ℕ → Fin 4 := fun k => if k = 0 then c 0 + 1 else c k

theorem cyc_shiftFirst (x y z : ℕ → Fin 4) :
    Cyc (toLex (shiftFirst x)) (toLex (shiftFirst y)) (toLex (shiftFirst z)) ↔
      Cyc (toLex x) (toLex y) (toLex z) := by
  have key := cyc_iff_of_rotate (α := Lex (ℕ → Fin 4)) (fun c => toLex (shiftFirst (ofLex c)))
    (fun c => ofLex c 0 = 3) ?_ ?_ ?_ (toLex x) (toLex y) (toLex z)
  · exact key
  · intro a b ha hb
    refine ⟨0, fun j hj => absurd hj (Nat.not_lt_zero _), ?_⟩
    change ofLex b 0 < ofLex a 0
    rw [ha]; revert hb; generalize ofLex b 0 = t; revert t; decide
  · intro a b ha hb
    refine ⟨0, fun j hj => absurd hj (Nat.not_lt_zero _), ?_⟩
    change shiftFirst (ofLex a) 0 < shiftFirst (ofLex b) 0
    simp only [shiftFirst, ite_true]
    rw [ha]; revert hb; generalize ofLex b 0 = t; revert t; decide
  · intro a b hab
    change toLex (shiftFirst (ofLex a)) < toLex (shiftFirst (ofLex b)) ↔
      toLex (ofLex a) < toLex (ofLex b)
    rw [toLex_lt_iff, toLex_lt_iff]
    by_cases h0 : ofLex a 0 = ofLex b 0
    · constructor
      · rintro ⟨i, hi, hlt⟩
        refine ⟨i, fun j hj => ?_, ?_⟩
        · have := hi j hj
          simp only [shiftFirst] at this
          split_ifs at this with hj0
          · subst hj0; exact h0
          · exact this
        · simp only [shiftFirst] at hlt
          split_ifs at hlt with hi0
          · subst hi0; rw [h0] at hlt; exact absurd hlt (lt_irrefl _)
          · exact hlt
      · rintro ⟨i, hi, hlt⟩
        refine ⟨i, fun j hj => ?_, ?_⟩
        · simp only [shiftFirst]; split_ifs with hj0
          · rw [h0]
          · exact hi j hj
        · simp only [shiftFirst]; split_ifs with hi0
          · subst hi0; rw [h0] at hlt; exact absurd hlt (lt_irrefl _)
          · exact hlt
    · have hne : ofLex a 0 ≠ 3 ∧ ofLex b 0 ≠ 3 := by
        constructor <;> intro h <;> apply h0 <;> [rw [h, hab.1 h]; rw [h, hab.2 h]]
      constructor
      · rintro ⟨i, hi, hlt⟩
        rcases Nat.eq_zero_or_pos i with rfl | hi0
        · refine ⟨0, fun j hj => absurd hj (Nat.not_lt_zero _), ?_⟩
          simp only [shiftFirst, ite_true] at hlt
          revert hlt hne; generalize ofLex a 0 = s; generalize ofLex b 0 = t; revert s t; decide
        · have := hi 0 hi0; simp only [shiftFirst, ite_true] at this
          exact absurd (add_right_cancel this) h0
      · rintro ⟨i, hi, hlt⟩
        rcases Nat.eq_zero_or_pos i with rfl | hi0
        · refine ⟨0, fun j hj => absurd hj (Nat.not_lt_zero _), ?_⟩
          simp only [shiftFirst, ite_true]
          revert hlt hne; generalize ofLex a 0 = s; generalize ofLex b 0 = t; revert s t; decide
        · exact absurd (hi 0 hi0) h0

theorem turnDigit_rot90 {g : ℕ → ℤ × ℤ} (hg : ∀ n, squareLattice.Adj (g n) (g (n + 1))) :
    turnDigit (rot90 ∘ g) = shiftFirst (turnDigit g) := by
  funext k
  simp only [turnDigit, shiftFirst, Function.comp_apply]
  split_ifs with hk
  · subst hk; rw [dirIndex_rot90_sub (hg 0)]
  · have h1 := hg k
    have h2 : squareLattice.Adj (g k) (g (k - 1)) := by
      have := hg (k - 1); rw [Nat.sub_add_cancel (by omega)] at this; exact this.symm
    rw [dirIndex_rot90_sub h1, dirIndex_rot90_sub h2, add_sub_add_right_eq_sub]

theorem treeSBtw_rot90_iff {g₁ g₂ g₃ : ℕ → ℤ × ℤ}
    (h₁ : ∀ n, squareLattice.Adj (g₁ n) (g₁ (n + 1))) (h₂ : ∀ n, squareLattice.Adj (g₂ n) (g₂ (n +
    1)))
    (h₃ : ∀ n, squareLattice.Adj (g₃ n) (g₃ (n + 1))) :
    TreeSBtw (rot90 ∘ g₁) (rot90 ∘ g₂) (rot90 ∘ g₃) ↔ TreeSBtw g₁ g₂ g₃ := by
  rw [treeSBtw_iff_cyc, treeSBtw_iff_cyc, rayCode, rayCode, rayCode, turnDigit_rot90 h₁,
    turnDigit_rot90 h₂, turnDigit_rot90 h₃]
  exact cyc_shiftFirst _ _ _

/-- Reversing all digits: `3 - c 0` and `2 - c k` for `k ≥ 1`. -/
def reverseDigits (c : ℕ → Fin 4) : ℕ → Fin 4 := fun k => if k = 0 then 3 - c 0 else 2 - c k

theorem toLex_reverseDigits_lt_iff {x y : ℕ → Fin 4} (hx : ∀ k, 1 ≤ k → x k ≠ 3)
    (hy : ∀ k, 1 ≤ k → y k ≠ 3) :
    toLex (reverseDigits x) < toLex (reverseDigits y) ↔ toLex y < toLex x := by
  have inj : ∀ k, reverseDigits x k = reverseDigits y k ↔ y k = x k := by
    intro k
    simp only [reverseDigits]
    split_ifs with hk
    · subst hk
      generalize x 0 = s; generalize y 0 = t; revert s t; decide
    · have h1 := hx k (by omega); have h2 := hy k (by omega)
      revert h1 h2; generalize x k = s; generalize y k = t; revert s t; decide
  have rev : ∀ k, reverseDigits x k < reverseDigits y k ↔ y k < x k := by
    intro k
    simp only [reverseDigits]
    split_ifs with hk
    · subst hk
      generalize x 0 = s; generalize y 0 = t; revert s t; decide
    · have h1 := hx k (by omega); have h2 := hy k (by omega)
      revert h1 h2; generalize x k = s; generalize y k = t; revert s t; decide
  rw [toLex_lt_iff, toLex_lt_iff]
  constructor
  · rintro ⟨i, hi, hlt⟩; exact ⟨i, fun j hj => (inj j).1 (hi j hj), (rev i).1 hlt⟩
  · rintro ⟨i, hi, hlt⟩; exact ⟨i, fun j hj => (inj j).2 (hi j hj), (rev i).2 hlt⟩

theorem turnDigit_ne_three {g : ℕ → ℤ × ℤ} (hg : IsRay squareLattice g) {k : ℕ} (hk : 1 ≤ k) :
    turnDigit g k ≠ 3 := by
  intro h
  unfold turnDigit at h
  rw [ite_eq_right (show ¬ (k = 0) by omega)] at h
  have h2 : squareLattice.Adj (g k) (g (k - 1)) := by
    have := hg.adj (k - 1); rw [Nat.sub_add_cancel hk] at this; exact this.symm
  have he : dirIndex (g (k + 1) - g k) = dirIndex (g (k - 1) - g k) := by
    have key : ∀ a b : Fin 4, a - b - 1 = 3 → a = b := by decide
    exact key _ _ h
  have := hg.injective (eq_of_dirIndex_sub_eq (hg.adj k) h2 he)
  omega

theorem turnDigit_reflect {g : ℕ → ℤ × ℤ} (hg : ∀ n, squareLattice.Adj (g n) (g (n + 1))) :
    turnDigit (reflect ∘ g) = shiftFirst (reverseDigits (turnDigit g)) := by
  funext k
  simp only [turnDigit, shiftFirst, reverseDigits, Function.comp_apply]
  split_ifs with hk
  · subst hk; rw [dirIndex_reflect_sub (hg 0)]
    generalize dirIndex (g 1 - g 0) = t; revert t; decide
  · have h1 := hg k
    have h2 : squareLattice.Adj (g k) (g (k - 1)) := by
      have := hg (k - 1); rw [Nat.sub_add_cancel (by omega)] at this; exact this.symm
    rw [dirIndex_reflect_sub h1, dirIndex_reflect_sub h2]
    generalize dirIndex (g (k + 1) - g k) = s
    generalize dirIndex (g (k - 1) - g k) = t
    revert s t; decide

theorem treeSBtw_reflect_iff {g₁ g₂ g₃ : ℕ → ℤ × ℤ} (h₁ : IsRay squareLattice g₁)
    (h₂ : IsRay squareLattice g₂) (h₃ : IsRay squareLattice g₃) :
    TreeSBtw (reflect ∘ g₁) (reflect ∘ g₂) (reflect ∘ g₃) ↔ TreeSBtw g₁ g₃ g₂ := by
  rw [treeSBtw_iff_cyc, treeSBtw_iff_cyc, rayCode, rayCode, rayCode, turnDigit_reflect h₁.adj,
    turnDigit_reflect h₂.adj, turnDigit_reflect h₃.adj, cyc_shiftFirst]
  have hS := cyc_of_antitone (α := Lex (ℕ → Fin 4)) (fun c => toLex (reverseDigits (ofLex c)))
    {c | ∀ k, 1 ≤ k → ofLex c k ≠ 3} (fun x hx y hy => toLex_reverseDigits_lt_iff hx hy)
    (x := toLex (turnDigit g₁)) (y := toLex (turnDigit g₂)) (z := toLex (turnDigit g₃))
    (fun k hk => turnDigit_ne_three h₁ hk) (fun k hk => turnDigit_ne_three h₂ hk)
    (fun k hk => turnDigit_ne_three h₃ hk)
  simp only [ofLex_toLex] at hS
  rw [hS]
  unfold Cyc
  tauto

end AhlbergHoffman.Planar
