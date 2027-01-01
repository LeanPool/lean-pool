/-
Copyright (c) 2026 Matthew Fong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Fong
-/
module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Tactic
public import LeanPool.NestedOA.P044B

/-!
# Binary subarrays in cyclic difference schemes

This module contains the full general construction for the Niu--Lei--Tian
nested orthogonal array conjecture.
-/

@[expose] public section

namespace P044

/-- A row has four entries indexed by `Fin 4`. -/
abbrev Row (α : Type) := Fin 4 → α

/-- A cyclic difference scheme with entries in `ZMod s`. -/
abbrev Scheme (s : ℕ) := ZMod s × ZMod s → Row (ZMod s)

variable {s : ℕ}

/-- Every three-column difference map of `D` is bijective. -/
def IsD3 (D : Scheme s) : Prop :=
  ∀ i j k : Fin 4, i ≠ j → i ≠ k → j ≠ k →
    Function.Bijective (fun r => (D r j - D r i, D r k - D r i))

/-- Develop a difference-scheme row by translating it in `ZMod s`. -/
def develop (D : Scheme s) (p : (ZMod s × ZMod s) × ZMod s) : Row (ZMod s) :=
  fun i => D p.1 i + p.2

/-- Project one row onto three selected columns. -/
def project {ι α : Type} (A : ι → Row α) (i j k : Fin 4) (r : ι) :=
  (A r i, A r j, A r k)

/-- The array `A` is orthogonal on every triple of columns. -/
def IndexOneOA {ι α : Type} (A : ι → Row α) : Prop :=
  ∀ i j k : Fin 4, i ≠ j → i ≠ k → j ≠ k →
    Function.Bijective (project A i j k)

/-- The array contains the eight even-weight binary words after relabelling. -/
def ContainsBinary {ι : Type} (A : ι → Row (ZMod s)) : Prop :=
  ∃ (B : Fin 8 → Row (Fin 2)) (pick : Fin 8 ↪ ι)
    (label : Fin 4 → (Fin 2 ↪ ZMod s)),
    IndexOneOA B ∧ ∀ r i, A (pick r) i = label i (B r i)

/-- A single projection covering every triple already forces the lower bound. -/
def RunBound (s : ℕ) : Prop :=
  ∀ (N : ℕ) (A : Fin N → Row (ZMod s)),
    Function.Surjective (project A 0 1 2) → s ^ 3 ≤ N

lemma bound [NeZero s] : RunBound s := by
  intro N A h
  have h' := Fintype.card_le_of_surjective _ h
  simp only [Fintype.card_prod, ZMod.card, Fintype.card_fin] at h'
  simpa [pow_succ, mul_assoc] using h'

lemma size [NeZero s] : Nat.card ((ZMod s × ZMod s) × ZMod s) = s ^ 3 := by
  simp [Nat.card_eq_fintype_card, ZMod.card, pow_succ]

lemma developed {D : Scheme s} (h : IsD3 D) : IndexOneOA (develop D) := by
  intro i j k ij ik jk
  obtain ⟨hi, hs⟩ := h i j k ij ik jk
  constructor
  · rintro ⟨r,a⟩ ⟨t,b⟩ he
    simp only [project, develop, Prod.mk.injEq] at he
    obtain ⟨e,f,g⟩ := he
    have ht : r = t := by
      apply hi
      simp only [Prod.mk.injEq]
      rw [← add_sub_add_right_eq_sub (D r j) (D r i) a,
          ← add_sub_add_right_eq_sub (D r k) (D r i) a, e, f, g]
      simp
    subst t
    simp [add_left_cancel e]
  · rintro ⟨a,b,c⟩
    obtain ⟨r,hr⟩ := hs (b-a,c-a)
    simp only [Prod.mk.injEq] at hr
    refine ⟨(r,a-D r i), ?_⟩
    simp only [project, develop, Prod.mk.injEq]
    obtain ⟨e,f⟩ := hr
    rw [show D r j = b-a+D r i from (sub_eq_iff_eq_add.mp e),
        show D r k = c-a+D r i from (sub_eq_iff_eq_add.mp f)]
    exact ⟨by abel, by abel, by abel⟩

/-! ## Lemma 1: translation-closed relations with unique completion give a difference scheme -/

lemma fin4_fourth : ∀ i j k : Fin 4, i ≠ j → i ≠ k → j ≠ k →
    ∃ l : Fin 4, ∀ m : Fin 4, m ≠ l → m = i ∨ m = j ∨ m = k := by decide

lemma isD3_of [NeZero s] (D : Scheme s) (P : Row (ZMod s) → Prop)
    (hP : ∀ p, P (D p)) (htr : ∀ r c, P r → P (fun i => r i + c))
    (hcomp : ∀ r r', P r → P r' → ∀ l : Fin 4, (∀ m, m ≠ l → r m = r' m) → r = r')
    (h0 : ∀ p, D p 0 = 0) (hinj : Function.Injective D) : IsD3 D := by
  intro i j k hij hik hjk
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨?_, rfl⟩
  intro p q hpq
  simp only [Prod.mk.injEq] at hpq
  obtain ⟨e1, e2⟩ := hpq
  obtain ⟨l, hl⟩ := fin4_fourth i j k hij hik hjk
  have key := hcomp (D p) (fun m => D q m + (D p i - D q i)) (hP p) (htr _ _ (hP q)) l (by
    intro m hm
    rcases hl m hm with rfl | rfl | rfl
    · ring
    · linear_combination e1
    · linear_combination e2)
  have hc : D p i - D q i = 0 := by
    have := congrFun key 0
    simp only [h0] at this
    linear_combination -this
  apply hinj
  funext m
  have := congrFun key m
  simp only [hc, add_zero] at this
  exact this

/-! ## Lemma 2: an orthomorphism whose square has an intercalate -/

/-- The diagonally cyclic Latin square `F(x,y) = x + f(y-x)`. -/
def Fsq (f : ZMod s → ZMod s) (x y : ZMod s) : ZMod s := x + f (y - x)

/-- A row whose two opposite entries have equal `Fsq` values. -/
def Rel (f : ZMod s → ZMod s) (r : Row (ZMod s)) : Prop :=
  Fsq f (r 0) (r 1) = Fsq f (r 2) (r 3)

lemma Fsq_add (f : ZMod s → ZMod s) (x y c : ZMod s) :
    Fsq f (x + c) (y + c) = Fsq f x y + c := by
  simp only [Fsq]
  rw [show y + c - (x + c) = y - x by ring]
  ring

lemma rel_tr (f : ZMod s → ZMod s) (r : Row (ZMod s)) (c : ZMod s) (h : Rel f r) :
    Rel f (fun i => r i + c) := by
  simp only [Rel] at *
  rw [Fsq_add, Fsq_add, h]

lemma rel_complete (f : ZMod s → ZMod s) (hf : Function.Injective f)
    (hg : Function.Injective fun t => f t - t) (r r' : Row (ZMod s))
    (hr : Rel f r) (hr' : Rel f r') (l : Fin 4) (hl : ∀ m, m ≠ l → r m = r' m) :
    r = r' := by
  funext m
  by_cases hm : m = l
  swap
  · exact hl m hm
  subst hm
  simp only [Rel, Fsq] at hr hr'
  fin_cases m
  · rw [← hl 1 (by decide), ← hl 2 (by decide), ← hl 3 (by decide)] at hr'
    have := hg (show f (r 1 - r 0) - (r 1 - r 0) = f (r 1 - r' 0) - (r 1 - r' 0) by
      linear_combination hr - hr')
    change r 0 = r' 0
    linear_combination -this
  · rw [← hl 0 (by decide), ← hl 2 (by decide), ← hl 3 (by decide)] at hr'
    have := hf (show f (r 1 - r 0) = f (r' 1 - r 0) by linear_combination hr - hr')
    change r 1 = r' 1
    linear_combination this
  · rw [← hl 0 (by decide), ← hl 1 (by decide), ← hl 3 (by decide)] at hr'
    have := hg (show f (r 3 - r 2) - (r 3 - r 2) = f (r 3 - r' 2) - (r 3 - r' 2) by
      linear_combination hr' - hr)
    change r 2 = r' 2
    linear_combination -this
  · rw [← hl 0 (by decide), ← hl 1 (by decide), ← hl 2 (by decide)] at hr'
    have := hf (show f (r 3 - r 2) = f (r' 3 - r 2) by linear_combination hr' - hr)
    change r 3 = r' 3
    linear_combination this

/-- Normalised rows `(0, y, a, b)` of the relation `F(0,y) = F(a,b)`. -/
def schemeOf (f : ZMod s ≃ ZMod s) : Scheme s :=
  fun p => ![0, f.symm (Fsq f p.1 p.2), p.1, p.2]

lemma rel_schemeOf (f : ZMod s ≃ ZMod s) (p : ZMod s × ZMod s) : Rel f (schemeOf f p) := by
  simp [Rel, schemeOf, Fsq]

lemma isD3_schemeOf [NeZero s] (f : ZMod s ≃ ZMod s)
    (hg : Function.Injective fun t => f t - t) : IsD3 (schemeOf f) := by
  refine isD3_of (schemeOf f) (Rel f) (rel_schemeOf f) (rel_tr f)
    (rel_complete f f.injective hg) (fun p => rfl) ?_
  intro p q h
  have h2 := congrFun h 2
  have h3 := congrFun h 3
  simp only [schemeOf, Matrix.cons_val] at h2 h3
  exact Prod.ext h2 h3

/-- The even-weight binary code: an `OA(8,4,2,3)`. -/
def evenB : Fin 8 → Row (Fin 2) :=
  ![![0,0,0,0], ![0,0,1,1], ![0,1,0,1], ![0,1,1,0],
    ![1,0,0,1], ![1,0,1,0], ![1,1,0,0], ![1,1,1,1]]

lemma evenB_oa : IndexOneOA evenB := by
  unfold IndexOneOA project
  decide

lemma evenB_inj : Function.Injective evenB := by
  unfold evenB
  decide

/-- Two distinct levels as a labelling of `Fin 2`. -/
def lab (u v : ZMod s) (h : u ≠ v) : Fin 2 ↪ ZMod s :=
  ⟨![u, v], by
    intro x y hxy
    fin_cases x <;> fin_cases y <;> simp_all [eq_comm]⟩

/-- Labels for the four columns: `L1` on columns 0 and 2, `L2` on columns 1 and 3. -/
def labelOf (L1 L2 : Fin 2 ↪ ZMod s) (i : Fin 4) : Fin 2 ↪ ZMod s :=
  if i.val % 2 = 0 then L1 else L2

/-- The labelled even-weight word `r`. -/
def wordOf (L1 L2 : Fin 2 ↪ ZMod s) (r : Fin 8) (i : Fin 4) : ZMod s :=
  labelOf L1 L2 i (evenB r i)

lemma labelOf_0 (L1 L2 : Fin 2 ↪ ZMod s) : labelOf L1 L2 0 = L1 := by simp [labelOf]
lemma labelOf_1 (L1 L2 : Fin 2 ↪ ZMod s) : labelOf L1 L2 1 = L2 := by simp [labelOf]
lemma labelOf_2 (L1 L2 : Fin 2 ↪ ZMod s) : labelOf L1 L2 2 = L1 := by simp [labelOf]
lemma labelOf_3 (L1 L2 : Fin 2 ↪ ZMod s) : labelOf L1 L2 3 = L2 := by simp [labelOf]

lemma evenB_par (r : Fin 8) :
    (evenB r 0 = evenB r 1 ↔ evenB r 2 = evenB r 3) := by
  revert r; unfold evenB; decide

lemma binary_of (f : ZMod s ≃ ZMod s) {b c : ZMod s} (L1 L2 : Fin 2 ↪ ZMod s)
    (hv : ∀ x y : Fin 2, Fsq f (L1 x) (L2 y) = if x = y then f b else f c) :
    ContainsBinary (develop (schemeOf f)) := by
  have hkey : ∀ r, Fsq f (wordOf L1 L2 r 0) (wordOf L1 L2 r 1) =
      Fsq f (wordOf L1 L2 r 2) (wordOf L1 L2 r 3) := by
    intro r
    simp only [wordOf, labelOf_0, labelOf_1, labelOf_2, labelOf_3]
    have hp := evenB_par r
    generalize evenB r 0 = x0 at hp ⊢
    generalize evenB r 1 = x1 at hp ⊢
    generalize evenB r 2 = x2 at hp ⊢
    generalize evenB r 3 = x3 at hp ⊢
    rw [hv, hv]
    by_cases h : x0 = x1
    · simp only [h, ite_true, hp.mp h]
    · have h' : ¬ x2 = x3 := fun h' => h (hp.mpr h')
      simp only [h, h', ite_false]
  let pickFun : Fin 8 → (ZMod s × ZMod s) × ZMod s := fun r =>
    ((wordOf L1 L2 r 2 - wordOf L1 L2 r 0, wordOf L1 L2 r 3 - wordOf L1 L2 r 0),
      wordOf L1 L2 r 0)
  have hpick : ∀ r i, develop (schemeOf f) (pickFun r) i = wordOf L1 L2 r i := by
    intro r i
    fin_cases i
    · change 0 + wordOf L1 L2 r 0 = wordOf L1 L2 r 0
      ring
    · change f.symm (Fsq f _ _) + wordOf L1 L2 r 0 = wordOf L1 L2 r 1
      have e : Fsq f (wordOf L1 L2 r 2 - wordOf L1 L2 r 0)
          (wordOf L1 L2 r 3 - wordOf L1 L2 r 0) = f (wordOf L1 L2 r 1 - wordOf L1 L2 r 0) := by
        have := Fsq_add f (wordOf L1 L2 r 2 - wordOf L1 L2 r 0)
          (wordOf L1 L2 r 3 - wordOf L1 L2 r 0) (wordOf L1 L2 r 0)
        simp only [sub_add_cancel] at this
        rw [← hkey r] at this
        simp only [Fsq] at this ⊢
        linear_combination -this
      rw [e, Equiv.symm_apply_apply]
      ring
    · change (wordOf L1 L2 r 2 - wordOf L1 L2 r 0) + wordOf L1 L2 r 0 = wordOf L1 L2 r 2
      ring
    · change (wordOf L1 L2 r 3 - wordOf L1 L2 r 0) + wordOf L1 L2 r 0 = wordOf L1 L2 r 3
      ring
  have pinj : Function.Injective pickFun := by
    intro r r' h
    apply evenB_inj
    funext i
    have := hpick r i
    rw [h, hpick r' i] at this
    exact (labelOf L1 L2 i).injective this.symm
  exact ⟨evenB, ⟨pickFun, pinj⟩, labelOf L1 L2, evenB_oa, hpick⟩

lemma construct [NeZero s] (f : ZMod s ≃ ZMod s) (hg : Function.Injective fun t => f t - t)
    (a b c : ZMod s) (ha : a ≠ 0) (hbc : b ≠ c)
    (h1 : f b = a + f (c - a)) (h2 : f c = a + f (b - a)) :
    ∃ D : Scheme s, IsD3 D ∧ IndexOneOA (develop D) ∧
      ContainsBinary (develop D) ∧
      Nat.card ((ZMod s × ZMod s) × ZMod s) = s ^ 3 := by
  have hD := isD3_schemeOf f hg
  refine ⟨schemeOf f, hD, developed hD, ?_, size⟩
  set L1 := lab 0 a (Ne.symm ha) with hL1
  set L2 := lab b c hbc with hL2
  have hv : ∀ x y : Fin 2, Fsq f (L1 x) (L2 y) = if x = y then f b else f c := by
    intro x y
    have e1 : ∀ x, L1 x = ![0, a] x := fun _ => rfl
    have e2 : ∀ x, L2 x = ![b, c] x := fun _ => rfl
    rw [e1, e2]
    fin_cases x <;> fin_cases y
    · simp [Fsq]
    · simp [Fsq]
    · simpa [Fsq] using h2.symm
    · simpa [Fsq] using h1.symm
  exact binary_of f L1 L2 hv




/-! ## Existence via block reflections -/

/- For s = 8k + r, use eight intervals of length k numbered 0 through 7.
Swap 0 with 1, 2 with 7, 3 with 6 and 4 with 5, reversing each interval.
The r other positions supply singleton pairs and one fixed point. Consecutive
pieces with equal reflection sums are merged below. The graph description
spec records each reflection sum so that omega can compare two differences
modulo s, including the two possible directions of wraparound. -/
private def Orth (n : ℕ) : Prop :=
  ∃ (f : ZMod n ≃ ZMod n) (a b c : ZMod n), (Function.Injective fun t => f t - t) ∧
    a ≠ 0 ∧ b ≠ c ∧ f b = a + f (c - a) ∧ f c = a + f (b - a)

private def Cong (n x y : ℕ) := x = y ∨ x + n = y ∨ x = y + n

private lemma castCong {n x y : ℕ} (h : Cong n x y) : (x : ZMod n) = y := by
  rcases h with h|h|h
  · rw [h]
  · rw [← h, Nat.cast_add, ZMod.natCast_self, add_zero]
  · rw [h, Nat.cast_add, ZMod.natCast_self, add_zero]

private lemma addVal {n : ℕ} [NeZero n] (x y : ZMod n) :
    (x + y).val = x.val + y.val ∨ (x + y).val + n = x.val + y.val := by
  by_cases h : x.val + y.val < n
  · exact Or.inl (ZMod.val_add_of_lt h)
  · right
    rw [ZMod.val_add_of_le (by omega)]
    omega

private lemma fromBlocks (n : ℕ) [NeZero n] (g : ℕ → ℕ) (a b c u v : ℕ)
    (bd : ∀ x, x < n → g x < n)
    (inj : ∀ x y, x < n → y < n →
      (g x = g y ∨ Cong n (g x + y) (g y + x)) → x = y)
    (lt : 0 < a ∧ a < n ∧ b < n ∧ c < n ∧ u < n ∧ v < n ∧ b ≠ c)
    (ic : Cong n c (a + u) ∧ Cong n b (a + v) ∧
      Cong n (g b) (a + g u) ∧ Cong n (g c) (a + g v)) : Orth n := by
  obtain ⟨ha,an,bn,cn,un,vn,bc⟩ := lt
  let F : ZMod n → ZMod n := fun x => ↑(g x.val)
  have valF (x : ZMod n) : (F x).val = g x.val :=
    ZMod.val_natCast_of_lt (bd _ x.val_lt)
  have extV {x y : ZMod n} (h : x.val = y.val) : x = y := by
    simpa using congrArg (fun z : ℕ => (z : ZMod n)) h
  have fi : Function.Injective F := by
    intro x y h
    apply extV
    apply inj _ _ x.val_lt y.val_lt
    left
    rw [← valF, ← valF, h]
  let f := Equiv.ofBijective F (Finite.injective_iff_bijective.mp fi)
  have ev (x : ℕ) (hx : x < n) : f x = ↑(g x) := by
    change (↑(g (x : ZMod n).val) : ZMod n) = _
    rw [ZMod.val_natCast_of_lt hx]
  refine ⟨f, a, b, c, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y h
    change F x - x = F y - y at h
    have e : F x + y = F y + x := by linear_combination h
    apply extV
    apply inj _ _ x.val_lt y.val_lt
    right
    have p := addVal (F x) y
    have q := addVal (F y) x
    rw [e, valF] at p
    rw [valF] at q
    unfold Cong
    omega
  · intro h
    have t := congrArg ZMod.val h
    rw [ZMod.val_natCast_of_lt an, ZMod.val_zero] at t
    omega
  · intro h
    have t := congrArg ZMod.val h
    rw [ZMod.val_natCast_of_lt bn, ZMod.val_natCast_of_lt cn] at t
    exact bc t
  · have e := castCong ic.1
    rw [Nat.cast_add] at e
    rw [e, add_sub_cancel_left, ev b bn, ev u un, ← Nat.cast_add]
    exact castCong ic.2.2.1
  · have e := castCong ic.2.1
    rw [Nat.cast_add] at e
    rw [e, add_sub_cancel_left, ev c cn, ev v vn, ← Nat.cast_add]
    exact castCong ic.2.2.2

private lemma blocks3 (k : ℕ) (hk : 8 ≤ k) : Orth (8 * k + 3) := by
  let g : ℕ → ℕ := fun x =>
    if x < 2 * k + 0 then (0 + (2 * k - 1)) - x else
    if x < 4 * k + 0 then (2 * k + 0 + (8 * k + 1)) - x else
    if x < 6 * k + 1 then (4 * k + 0 + (6 * k + 0)) - x else
    if x < 6 * k + 2 then (6 * k + 1 + (8 * k + 2)) - x else
    if x < 8 * k + 2 then (6 * k + 2 + (4 * k - 1)) - x else
    (8 * k + 2 + (6 * k + 1)) - x
  have spec (x : ℕ) (hx : x < 8 * k + 3) :
      (0 ≤ x ∧ x < 2 * k + 0 ∧ x + g x = (0 + (2 * k - 1))) ∨
      (2 * k + 0 ≤ x ∧ x < 4 * k + 0 ∧ x + g x = (2 * k + 0 + (8 * k + 1))) ∨
      (4 * k + 0 ≤ x ∧ x < 6 * k + 1 ∧ x + g x = (4 * k + 0 + (6 * k + 0))) ∨
      (6 * k + 1 ≤ x ∧ x < 6 * k + 2 ∧ x + g x = (6 * k + 1 + (8 * k + 2))) ∨
      (6 * k + 2 ≤ x ∧ x < 8 * k + 2 ∧ x + g x = (6 * k + 2 + (4 * k - 1))) ∨
      (8 * k + 2 ≤ x ∧ x < 8 * k + 3 ∧ x + g x = (8 * k + 2 + (6 * k + 1))) := by
    generalize he : g x = z
    unfold g at he
    by_cases h0 : x < 2 * k + 0
    · rw [ite_eq_left h0] at he; left; omega
    rw [ite_eq_right h0] at he
    by_cases h1 : x < 4 * k + 0
    · rw [ite_eq_left h1] at he; right; left; omega
    rw [ite_eq_right h1] at he
    by_cases h2 : x < 6 * k + 1
    · rw [ite_eq_left h2] at he; right; right; left; omega
    rw [ite_eq_right h2] at he
    by_cases h3 : x < 6 * k + 2
    · rw [ite_eq_left h3] at he; right; right; right; left; omega
    rw [ite_eq_right h3] at he
    by_cases h4 : x < 8 * k + 2
    · rw [ite_eq_left h4] at he; right; right; right; right; left; omega
    rw [ite_eq_right h4] at he
    right; right; right; right; right; omega
  apply fromBlocks _ g (2 * k + 1) (2 * k + 0) (6 * k + 1) (4 * k + 0) (8 * k + 2)
  · intro x hx
    have := spec x hx
    omega
  · intro x y hx hy h
    unfold Cong at h
    have p := spec x hx
    have q := spec y hy
    omega
  · omega
  · unfold Cong
    have h0 := spec (2 * k + 0) (by omega)
    have h1 := spec (6 * k + 1) (by omega)
    have h2 := spec (4 * k + 0) (by omega)
    have h3 := spec (8 * k + 2) (by omega)
    omega

private lemma blocks7 (k : ℕ) (hk : 8 ≤ k) : Orth (8 * k + 7) := by
  let g : ℕ → ℕ := fun x =>
    if x < 2 * k + 0 then (0 + (2 * k - 1)) - x else
    if x < 3 * k + 0 then (2 * k + 0 + (8 * k + 5)) - x else
    if x < 3 * k + 1 then (3 * k + 0 + (7 * k + 4)) - x else
    if x < 4 * k + 1 then (3 * k + 1 + (7 * k + 2)) - x else
    if x < 4 * k + 2 then (4 * k + 1 + (8 * k + 6)) - x else
    if x < 5 * k + 2 then (4 * k + 2 + (6 * k + 2)) - x else
    if x < 5 * k + 3 then (5 * k + 2 + (7 * k + 3)) - x else
    if x < 6 * k + 3 then (5 * k + 3 + (5 * k + 1)) - x else
    if x < 7 * k + 3 then (6 * k + 3 + (4 * k + 0)) - x else
    if x < 7 * k + 4 then (7 * k + 3 + (5 * k + 2)) - x else
    if x < 7 * k + 5 then (7 * k + 4 + (3 * k + 0)) - x else
    if x < 7 * k + 6 then (7 * k + 5 + (7 * k + 5)) - x else
    if x < 8 * k + 6 then (7 * k + 6 + (3 * k - 1)) - x else
    (8 * k + 6 + (4 * k + 1)) - x
  have spec (x : ℕ) (hx : x < 8 * k + 7) :
      (0 ≤ x ∧ x < 2 * k + 0 ∧ x + g x = (0 + (2 * k - 1))) ∨
      (2 * k + 0 ≤ x ∧ x < 3 * k + 0 ∧ x + g x = (2 * k + 0 + (8 * k + 5))) ∨
      (3 * k + 0 ≤ x ∧ x < 3 * k + 1 ∧ x + g x = (3 * k + 0 + (7 * k + 4))) ∨
      (3 * k + 1 ≤ x ∧ x < 4 * k + 1 ∧ x + g x = (3 * k + 1 + (7 * k + 2))) ∨
      (4 * k + 1 ≤ x ∧ x < 4 * k + 2 ∧ x + g x = (4 * k + 1 + (8 * k + 6))) ∨
      (4 * k + 2 ≤ x ∧ x < 5 * k + 2 ∧ x + g x = (4 * k + 2 + (6 * k + 2))) ∨
      (5 * k + 2 ≤ x ∧ x < 5 * k + 3 ∧ x + g x = (5 * k + 2 + (7 * k + 3))) ∨
      (5 * k + 3 ≤ x ∧ x < 6 * k + 3 ∧ x + g x = (5 * k + 3 + (5 * k + 1))) ∨
      (6 * k + 3 ≤ x ∧ x < 7 * k + 3 ∧ x + g x = (6 * k + 3 + (4 * k + 0))) ∨
      (7 * k + 3 ≤ x ∧ x < 7 * k + 4 ∧ x + g x = (7 * k + 3 + (5 * k + 2))) ∨
      (7 * k + 4 ≤ x ∧ x < 7 * k + 5 ∧ x + g x = (7 * k + 4 + (3 * k + 0))) ∨
      (7 * k + 5 ≤ x ∧ x < 7 * k + 6 ∧ x + g x = (7 * k + 5 + (7 * k + 5))) ∨
      (7 * k + 6 ≤ x ∧ x < 8 * k + 6 ∧ x + g x = (7 * k + 6 + (3 * k - 1))) ∨
      (8 * k + 6 ≤ x ∧ x < 8 * k + 7 ∧ x + g x = (8 * k + 6 + (4 * k + 1))) := by
    generalize he : g x = z
    unfold g at he
    by_cases h0 : x < 2 * k + 0
    · rw [ite_eq_left h0] at he; left; omega
    rw [ite_eq_right h0] at he
    by_cases h1 : x < 3 * k + 0
    · rw [ite_eq_left h1] at he; right; left; omega
    rw [ite_eq_right h1] at he
    by_cases h2 : x < 3 * k + 1
    · rw [ite_eq_left h2] at he; right; right; left; omega
    rw [ite_eq_right h2] at he
    by_cases h3 : x < 4 * k + 1
    · rw [ite_eq_left h3] at he; right; right; right; left; omega
    rw [ite_eq_right h3] at he
    by_cases h4 : x < 4 * k + 2
    · rw [ite_eq_left h4] at he; right; right; right; right; left; omega
    rw [ite_eq_right h4] at he
    by_cases h5 : x < 5 * k + 2
    · rw [ite_eq_left h5] at he; right; right; right; right; right; left; omega
    rw [ite_eq_right h5] at he
    by_cases h6 : x < 5 * k + 3
    · rw [ite_eq_left h6] at he; right; right; right; right; right; right; left; omega
    rw [ite_eq_right h6] at he
    by_cases h7 : x < 6 * k + 3
    · rw [ite_eq_left h7] at he; right; right; right; right; right; right; right; left; omega
    rw [ite_eq_right h7] at he
    by_cases h8 : x < 7 * k + 3
    · rw [ite_eq_left h8] at he;
      right;
      right;
      right;
      right;
      right;
      right;
      right;
      right;
      left;
      omega
    rw [ite_eq_right h8] at he
    by_cases h9 : x < 7 * k + 4
    · rw [ite_eq_left h9] at he;
      right;
      right;
      right;
      right;
      right;
      right;
      right;
      right;
      right;
      left;
      omega
    rw [ite_eq_right h9] at he
    by_cases h10 : x < 7 * k + 5
    · rw [ite_eq_left h10] at he;
      right;
      right;
      right;
      right;
      right;
      right;
      right;
      right;
      right;
      right;
      left;
      omega
    rw [ite_eq_right h10] at he
    by_cases h11 : x < 7 * k + 6
    · rw [ite_eq_left h11] at he;
      right;
      right;
      right;
      right;
      right;
      right;
      right;
      right;
      right;
      right;
      right;
      left;
      omega
    rw [ite_eq_right h11] at he
    by_cases h12 : x < 8 * k + 6
    · rw [ite_eq_left h12] at he;
      right;
      right;
      right;
      right;
      right;
      right;
      right;
      right;
      right;
      right;
      right;
      right;
      left;
      omega
    rw [ite_eq_right h12] at he
    right;
      right;
      right;
      right;
      right;
      right;
      right;
      right;
      right;
      right;
      right;
      right;
      right;
      omega
  apply fromBlocks _ g (2 * k + 1) (3 * k + 0) (7 * k + 2) (5 * k + 1) (1 * k - 1)
  · intro x hx
    have := spec x hx
    omega
  · intro x y hx hy h
    unfold Cong at h
    have p := spec x hx
    have q := spec y hy
    omega
  · omega
  · unfold Cong
    have h0 := spec (3 * k + 0) (by omega)
    have h1 := spec (7 * k + 2) (by omega)
    have h2 := spec (5 * k + 1) (by omega)
    have h3 := spec (1 * k - 1) (by omega)
    omega

private lemma blocks9 (k : ℕ) (hk : 8 ≤ k) : Orth (8 * k + 9) := by
  let g : ℕ → ℕ := fun x =>
    if x < 2 * k + 0 then (0 + (2 * k - 1)) - x else
    if x < 4 * k + 0 then (2 * k + 0 + (8 * k + 5)) - x else
    if x < 6 * k + 3 then (4 * k + 0 + (6 * k + 2)) - x else
    if x < 6 * k + 6 then (6 * k + 3 + (8 * k + 8)) - x else
    if x < 8 * k + 6 then (6 * k + 6 + (4 * k - 1)) - x else
    (8 * k + 6 + (6 * k + 5)) - x
  have spec (x : ℕ) (hx : x < 8 * k + 9) :
      (0 ≤ x ∧ x < 2 * k + 0 ∧ x + g x = (0 + (2 * k - 1))) ∨
      (2 * k + 0 ≤ x ∧ x < 4 * k + 0 ∧ x + g x = (2 * k + 0 + (8 * k + 5))) ∨
      (4 * k + 0 ≤ x ∧ x < 6 * k + 3 ∧ x + g x = (4 * k + 0 + (6 * k + 2))) ∨
      (6 * k + 3 ≤ x ∧ x < 6 * k + 6 ∧ x + g x = (6 * k + 3 + (8 * k + 8))) ∨
      (6 * k + 6 ≤ x ∧ x < 8 * k + 6 ∧ x + g x = (6 * k + 6 + (4 * k - 1))) ∨
      (8 * k + 6 ≤ x ∧ x < 8 * k + 9 ∧ x + g x = (8 * k + 6 + (6 * k + 5))) := by
    generalize he : g x = z
    unfold g at he
    by_cases h0 : x < 2 * k + 0
    · rw [ite_eq_left h0] at he; left; omega
    rw [ite_eq_right h0] at he
    by_cases h1 : x < 4 * k + 0
    · rw [ite_eq_left h1] at he; right; left; omega
    rw [ite_eq_right h1] at he
    by_cases h2 : x < 6 * k + 3
    · rw [ite_eq_left h2] at he; right; right; left; omega
    rw [ite_eq_right h2] at he
    by_cases h3 : x < 6 * k + 6
    · rw [ite_eq_left h3] at he; right; right; right; left; omega
    rw [ite_eq_right h3] at he
    by_cases h4 : x < 8 * k + 6
    · rw [ite_eq_left h4] at he; right; right; right; right; left; omega
    rw [ite_eq_right h4] at he
    right; right; right; right; right; omega
  apply fromBlocks _ g (2 * k + 3) (2 * k + 0) (6 * k + 3) (4 * k + 0) (8 * k + 6)
  · intro x hx
    have := spec x hx
    omega
  · intro x y hx hy h
    unfold Cong at h
    have p := spec x hx
    have q := spec y hy
    omega
  · omega
  · unfold Cong
    have h0 := spec (2 * k + 0) (by omega)
    have h1 := spec (6 * k + 3) (by omega)
    have h2 := spec (4 * k + 0) (by omega)
    have h3 := spec (8 * k + 6) (by omega)
    omega

private lemma blocks13 (k : ℕ) (hk : 8 ≤ k) : Orth (8 * k + 13) := by
  let g : ℕ → ℕ := fun x =>
    if x < 2 * k + 0 then (0 + (2 * k - 1)) - x else
    if x < 3 * k + 0 then (2 * k + 0 + (8 * k + 8)) - x else
    if x < 3 * k + 1 then (3 * k + 0 + (3 * k + 0)) - x else
    if x < 3 * k + 2 then (3 * k + 1 + (5 * k + 4)) - x else
    if x < 4 * k + 2 then (3 * k + 2 + (7 * k + 8)) - x else
    if x < 4 * k + 3 then (4 * k + 2 + (8 * k + 10)) - x else
    if x < 5 * k + 4 then (4 * k + 3 + (6 * k + 5)) - x else
    if x < 5 * k + 5 then (5 * k + 4 + (3 * k + 1)) - x else
    if x < 6 * k + 6 then (5 * k + 5 + (5 * k + 3)) - x else
    if x < 6 * k + 8 then (6 * k + 6 + (8 * k + 12)) - x else
    if x < 6 * k + 9 then (6 * k + 8 + (8 * k + 9)) - x else
    if x < 7 * k + 9 then (6 * k + 9 + (4 * k + 1)) - x else
    if x < 8 * k + 9 then (7 * k + 9 + (3 * k - 1)) - x else
    if x < 8 * k + 10 then (8 * k + 9 + (6 * k + 8)) - x else
    if x < 8 * k + 11 then (8 * k + 10 + (4 * k + 2)) - x else
    (8 * k + 11 + (6 * k + 7)) - x
  have spec (x : ℕ) (hx : x < 8 * k + 13) :
      (0 ≤ x ∧ x < 2 * k + 0 ∧ x + g x = (0 + (2 * k - 1))) ∨
      (2 * k + 0 ≤ x ∧ x < 3 * k + 0 ∧ x + g x = (2 * k + 0 + (8 * k + 8))) ∨
      (3 * k + 0 ≤ x ∧ x < 3 * k + 1 ∧ x + g x = (3 * k + 0 + (3 * k + 0))) ∨
      (3 * k + 1 ≤ x ∧ x < 3 * k + 2 ∧ x + g x = (3 * k + 1 + (5 * k + 4))) ∨
      (3 * k + 2 ≤ x ∧ x < 4 * k + 2 ∧ x + g x = (3 * k + 2 + (7 * k + 8))) ∨
      (4 * k + 2 ≤ x ∧ x < 4 * k + 3 ∧ x + g x = (4 * k + 2 + (8 * k + 10))) ∨
      (4 * k + 3 ≤ x ∧ x < 5 * k + 4 ∧ x + g x = (4 * k + 3 + (6 * k + 5))) ∨
      (5 * k + 4 ≤ x ∧ x < 5 * k + 5 ∧ x + g x = (5 * k + 4 + (3 * k + 1))) ∨
      (5 * k + 5 ≤ x ∧ x < 6 * k + 6 ∧ x + g x = (5 * k + 5 + (5 * k + 3))) ∨
      (6 * k + 6 ≤ x ∧ x < 6 * k + 8 ∧ x + g x = (6 * k + 6 + (8 * k + 12))) ∨
      (6 * k + 8 ≤ x ∧ x < 6 * k + 9 ∧ x + g x = (6 * k + 8 + (8 * k + 9))) ∨
      (6 * k + 9 ≤ x ∧ x < 7 * k + 9 ∧ x + g x = (6 * k + 9 + (4 * k + 1))) ∨
      (7 * k + 9 ≤ x ∧ x < 8 * k + 9 ∧ x + g x = (7 * k + 9 + (3 * k - 1))) ∨
      (8 * k + 9 ≤ x ∧ x < 8 * k + 10 ∧ x + g x = (8 * k + 9 + (6 * k + 8))) ∨
      (8 * k + 10 ≤ x ∧ x < 8 * k + 11 ∧ x + g x = (8 * k + 10 + (4 * k + 2))) ∨
      (8 * k + 11 ≤ x ∧ x < 8 * k + 13 ∧ x + g x = (8 * k + 11 + (6 * k + 7))) := by
    generalize he : g x = z
    unfold g at he
    by_cases h0 : x < 2 * k + 0
    · rw [ite_eq_left h0] at he; left; omega
    rw [ite_eq_right h0] at he; by_cases h1 : x < 3 * k + 0
    · rw [ite_eq_left h1] at he; right; left; omega
    rw [ite_eq_right h1] at he; by_cases h2 : x < 3 * k + 1
    · rw [ite_eq_left h2] at he; right; right; left; omega
    rw [ite_eq_right h2] at he; by_cases h3 : x < 3 * k + 2
    · rw [ite_eq_left h3] at he; right; right; right; left; omega
    rw [ite_eq_right h3] at he; by_cases h4 : x < 4 * k + 2
    · rw [ite_eq_left h4] at he; right; right; right; right; left; omega
    rw [ite_eq_right h4] at he; by_cases h5 : x < 4 * k + 3
    · rw [ite_eq_left h5] at he; right; right; right; right; right; left; omega
    rw [ite_eq_right h5] at he; by_cases h6 : x < 5 * k + 4
    · rw [ite_eq_left h6] at he; right; right; right; right; right; right; left; omega
    rw [ite_eq_right h6] at he; by_cases h7 : x < 5 * k + 5
    · rw [ite_eq_left h7] at he; right; right; right; right; right; right; right; left; omega
    rw [ite_eq_right h7] at he; by_cases h8 : x < 6 * k + 6
    · rw [ite_eq_left h8] at he;
      right;
      right;
      right;
      right;
      right;
      right;
      right;
      right;
      left;
      omega
    rw [ite_eq_right h8] at he; by_cases h9 : x < 6 * k + 8
    · rw [ite_eq_left h9] at he;
      right;
      right;
      right;
      right;
      right;
      right;
      right;
      right;
      right;
      left;
      omega
    rw [ite_eq_right h9] at he; by_cases h10 : x < 6 * k + 9
    · rw [ite_eq_left h10] at he;
      right;
      right;
      right;
      right;
      right;
      right;
      right;
      right;
      right;
      right;
      left;
      omega
    rw [ite_eq_right h10] at he; by_cases h11 : x < 7 * k + 9
    · rw [ite_eq_left h11] at he;
      right;
      right;
      right;
      right;
      right;
      right;
      right;
      right;
      right;
      right;
      right;
      left;
      omega
    rw [ite_eq_right h11] at he; by_cases h12 : x < 8 * k + 9
    · rw [ite_eq_left h12] at he;
      right;
      right;
      right;
      right;
      right;
      right;
      right;
      right;
      right;
      right;
      right;
      right;
      left;
      omega
    rw [ite_eq_right h12] at he; by_cases h13 : x < 8 * k + 10
    · rw [ite_eq_left h13] at he;
      right;
      right;
      right;
      right;
      right;
      right;
      right;
      right;
      right;
      right;
      right;
      right;
      right;
      left;
      omega
    rw [ite_eq_right h13] at he; by_cases h14 : x < 8 * k + 11
    · rw [ite_eq_left h14] at he;
      right;
      right;
      right;
      right;
      right;
      right;
      right;
      right;
      right;
      right;
      right;
      right;
      right;
      right;
      left;
      omega
    rw [ite_eq_right h14] at he
    right;
      right;
      right;
      right;
      right;
      right;
      right;
      right;
      right;
      right;
      right;
      right;
      right;
      right;
      right;
      omega
  apply fromBlocks _ g (1 * k + 1) (1 * k - 3) (3 * k - 1) (2 * k - 2) (8 * k + 9)
  · intro x hx
    have := spec x hx
    omega
  · intro x y hx hy h
    unfold Cong at h
    have p := spec x hx
    have q := spec y hy
    omega
  · omega
  · unfold Cong
    have h0 := spec (1 * k - 3) (by omega)
    have h1 := spec (3 * k - 1) (by omega)
    have h2 := spec (2 * k - 2) (by omega)
    have h3 := spec (8 * k + 9) (by omega)
    omega

/-- Four families of reflections on intervals of natural representatives. -/
lemma orth_exists (s : ℕ) (hs : Odd s) (h75 : 75 ≤ s) :
    ∃ (f : ZMod s ≃ ZMod s) (a b c : ZMod s), (Function.Injective fun t => f t - t) ∧
      a ≠ 0 ∧ b ≠ c ∧ f b = a + f (c - a) ∧ f c = a + f (b - a) := by
  change Orth s
  obtain ⟨j,hj⟩ := hs
  have h : s % 8 = 1 ∨ s % 8 = 3 ∨ s % 8 = 5 ∨ s % 8 = 7 := by omega
  rcases h with h|h|h|h
  · have e : s = 8 * ((s - 9) / 8) + 9 := by omega
    rw [e]
    exact blocks9 _ (by omega)
  · have e : s = 8 * ((s - 3) / 8) + 3 := by omega
    rw [e]
    exact blocks3 _ (by omega)
  · have e : s = 8 * ((s - 13) / 8) + 13 := by omega
    rw [e]
    exact blocks13 _ (by omega)
  · have e : s = 8 * ((s - 7) / 8) + 7 := by omega
    rw [e]
    exact blocks7 _ (by omega)

/-- Full cyclic construction with columnwise binary labels and optimal outer size. -/
theorem main_theorem : ∀ s : ℕ, Odd s → 5 ≤ s →
    (∃ D : Scheme s, IsD3 D ∧ IndexOneOA (develop D) ∧
      ContainsBinary (develop D) ∧
      Nat.card ((ZMod s × ZMod s) × ZMod s) = s ^ 3) ∧ RunBound s := by
  intro s hs h5
  have hne : NeZero s := ⟨by omega⟩
  by_cases h : s ≤ 73
  · exact P044B.main_theorem s hs h5 h
  have h75 : 75 ≤ s := by obtain ⟨j,hj⟩ := hs; omega
  obtain ⟨f, a, b, c, hg, ha, hbc, h1, h2⟩ := orth_exists s hs h75
  exact ⟨@construct s hne f hg a b c ha hbc h1 h2, @bound s hne⟩

lemma admissible_order : ∃ s : ℕ, Odd s ∧ 5 ≤ s := ⟨5, ⟨2, rfl⟩, le_rfl⟩

/-- Rows of the order-nine square in compute/results.md, encoded as decimal digits. -/
def square9 (x y : ZMod 9) : ZMod 9 :=
  let rows : Fin 9 → ℕ := ![12345678, 103586724, 246857301, 324078516,
    475160283, 561703842, 638412057, 780624135, 857231460]
  ↑(rows x / 10 ^ (8 - y.val) % 10)

/-- The explicit order-nine difference scheme. -/
def scheme9 : Scheme 9 :=
  fun p => ![0, p.1, p.2, square9 p.1 p.2]

/-- Lemma 4's reduction: rows `(0,x,y,L(x,y))` form a difference scheme when rows,
columns and the shifted diagonals `x ↦ L(x,x+r) - x` of `L` are injective. -/
lemma isD3_latin [NeZero s] (L : ZMod s → ZMod s → ZMod s)
    (hrow : ∀ x, Function.Injective (L x)) (hcol : ∀ y, Function.Injective fun x => L x y)
    (hdia : ∀ r, Function.Injective fun x => L x (x + r) - x) :
    IsD3 (fun p : ZMod s × ZMod s => ![0, p.1, p.2, L p.1 p.2]) := by
  refine isD3_of _ (fun r => r 3 - r 0 = L (r 1 - r 0) (r 2 - r 0)) ?_ ?_ ?_ (fun p => rfl) ?_
  · intro p
    change L p.1 p.2 - 0 = L (p.1 - 0) (p.2 - 0)
    simp
  · intro r c h
    beta_reduce at h ⊢
    rw [show r 3 + c - (r 0 + c) = r 3 - r 0 by ring, show r 1 + c - (r 0 + c) = r 1 - r 0 by ring,
      show r 2 + c - (r 0 + c) = r 2 - r 0 by ring]
    exact h
  · intro r r' hr hr' l hl
    beta_reduce at hr hr'
    funext m
    by_cases hm : m = l
    swap
    · exact hl m hm
    subst hm
    fin_cases m
    · rw [← hl 1 (by decide), ← hl 2 (by decide), ← hl 3 (by decide)] at hr'
      have e1 : r 2 - r 0 = (r 1 - r 0) + (r 2 - r 1) := by ring
      have e2 : r 2 - r' 0 = (r 1 - r' 0) + (r 2 - r 1) := by ring
      rw [e1] at hr
      rw [e2] at hr'
      have := hdia (r 2 - r 1) (show L (r 1 - r 0) ((r 1 - r 0) + (r 2 - r 1)) - (r 1 - r 0) =
          L (r 1 - r' 0) ((r 1 - r' 0) + (r 2 - r 1)) - (r 1 - r' 0) by
        linear_combination hr' - hr)
      change r 0 = r' 0
      linear_combination -this
    · rw [← hl 0 (by decide), ← hl 2 (by decide), ← hl 3 (by decide)] at hr'
      have := hcol (r 2 - r 0) (show L (r 1 - r 0) (r 2 - r 0) = L (r' 1 - r 0) (r 2 - r 0) by
        rw [← hr, ← hr'])
      change r 1 = r' 1
      linear_combination this
    · rw [← hl 0 (by decide), ← hl 1 (by decide), ← hl 3 (by decide)] at hr'
      have := hrow (r 1 - r 0) (show L (r 1 - r 0) (r 2 - r 0) = L (r 1 - r 0) (r' 2 - r 0) by
        rw [← hr, ← hr'])
      change r 2 = r' 2
      linear_combination this
    · rw [← hl 0 (by decide), ← hl 1 (by decide), ← hl 2 (by decide)] at hr'
      change r 3 = r' 3
      linear_combination hr - hr'
  · intro p q h
    have h1 := congrFun h 1
    have h2 := congrFun h 2
    simp only [Matrix.cons_val] at h1 h2
    exact Prod.ext h1 h2

/-- The common binary levels `0, 1` used for order nine. -/
def lab01 : Fin 2 ↪ ZMod 9 := ⟨![0, 1], by decide⟩

/-- The eight rows of the development realising the even-weight words. -/
def pick9 (r : Fin 8) : (ZMod 9 × ZMod 9) × ZMod 9 :=
  ((lab01 (evenB r 1) - lab01 (evenB r 0), lab01 (evenB r 2) - lab01 (evenB r 0)),
    lab01 (evenB r 0))

lemma pick9_spec : ∀ r i, develop scheme9 (pick9 r) i = lab01 (evenB r i) := by
  unfold develop scheme9 pick9 lab01 evenB square9
  decide

lemma order_nine : IsD3 scheme9 ∧ IndexOneOA (develop scheme9) ∧
    ContainsBinary (develop scheme9) ∧
    Nat.card ((ZMod 9 × ZMod 9) × ZMod 9) = 729 := by
  have hD : IsD3 scheme9 := by
    apply isD3_latin square9
    · unfold square9; decide
    · unfold square9; decide
    · unfold square9; decide
  refine ⟨hD, developed hD, ?_, size⟩
  have pinj : Function.Injective pick9 := by
    intro r r' h
    apply evenB_inj
    funext i
    have := pick9_spec r i
    rw [h, pick9_spec r' i] at this
    exact lab01.injective this.symm
  exact ⟨evenB, ⟨pick9, pinj⟩, fun _ => lab01, evenB_oa, pick9_spec⟩

end P044
