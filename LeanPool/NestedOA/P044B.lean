/-
Copyright (c) 2026 Matthew Fong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Fong
-/
module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Tactic

/-!
# Binary subarrays in cyclic difference schemes

This module contains the machine-checked construction for the Niu--Lei--Tian
nested orthogonal array conjecture.
-/

@[expose] public section

namespace P044B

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

/-! ## Orthomorphisms with an intercalate from explicit tables (5 < s ≤ 73) -/

/-- Lookup in a table of natural numbers, read in `ZMod n`. -/
def tab {n : ℕ} (l : List ℕ) (x : ZMod n) : ZMod n := ((l.getD x.val 0 : ℕ) : ZMod n)

lemma of_tables {n : ℕ} (f g h : ZMod n → ZMod n) (a b c : ZMod n)
    (hfg : ∀ x, g (f x) = x) (hgf : ∀ x, f (g x) = x) (hh : ∀ x, h (f x - x) = x)
    (ha : a ≠ 0) (hbc : b ≠ c) (h1 : f b = a + f (c - a)) (h2 : f c = a + f (b - a)) :
    ∃ (e : ZMod n ≃ ZMod n) (a b c : ZMod n), (Function.Injective fun t => e t - t) ∧
      a ≠ 0 ∧ b ≠ c ∧ e b = a + e (c - a) ∧ e c = a + e (b - a) := by
  refine ⟨⟨f, g, hfg, hgf⟩, a, b, c, ?_, ha, hbc, h1, h2⟩
  intro x y hxy
  have := congrArg h hxy
  simp only [Equiv.coe_fn_mk] at this
  rwa [hh, hh] at this

/-- Explicit orthomorphism tables for odd orders in the indicated range. -/
lemma orth_exists_7_39 (s : ℕ) (hs : Odd s) (h7 : 7 ≤ s) (h39 : s ≤ 39) (h73 : s ≤ 73) :
    ∃ (f : ZMod s ≃ ZMod s) (a b c : ZMod s), (Function.Injective fun t => f t - t) ∧
      a ≠ 0 ∧ b ≠ c ∧ f b = a + f (c - a) ∧ f c = a + f (b - a) := by
  interval_cases s
  all_goals try (exfalso; revert hs; decide)
  · exact @of_tables 7 (tab [6,3,2,0,5,1,4]) (tab [3,5,2,1,6,4,0]) (tab [2,4,1,5,3,
      6,0]) 1 1 3
      (by unfold tab; decide +kernel) (by unfold tab; decide +kernel)
      (by unfold tab; decide +kernel)
      (by decide +kernel) (by decide +kernel) (by unfold tab; decide +kernel)
      (by unfold tab; decide +kernel)
  · exact @of_tables 9 (tab [5,8,2,4,1,7,0,6,3]) (tab [6,4,2,8,3,0,7,5,1]) (tab [2,
      3,5,6,8,0,4,1,7]) 2 0 1
      (by unfold tab; decide +kernel) (by unfold tab; decide +kernel)
      (by unfold tab; decide +kernel)
      (by decide +kernel) (by decide +kernel) (by unfold tab; decide +kernel)
      (by unfold tab; decide +kernel)
  · exact @of_tables 11 (tab [4,2,10,9,6,5,0,3,7,1,8]) (tab [6,9,1,7,0,5,4,8,10,3,
      2]) (tab [5,1,4,9,0,6,3,7,2,10,8]) 4 3 9
      (by unfold tab; decide +kernel) (by unfold tab; decide +kernel)
      (by unfold tab; decide +kernel)
      (by decide +kernel) (by decide +kernel) (by unfold tab; decide +kernel)
      (by unfold tab; decide +kernel)
  · exact @of_tables 13 (tab [5,7,9,4,0,2,8,6,3,12,1,11,10]) (tab [4,10,5,8,3,0,7,1,
      6,2,12,11,9]) (tab [11,3,6,9,10,0,1,2,8,4,5,12,7]) 2 8 12
      (by unfold tab; decide +kernel) (by unfold tab; decide +kernel)
      (by unfold tab; decide +kernel)
      (by decide +kernel) (by decide +kernel) (by unfold tab; decide +kernel)
      (by unfold tab; decide +kernel)
  · exact @of_tables 15 (tab [12,3,8,2,11,6,10,5,1,14,4,7,0,13,9]) (tab [12,8,3,1,
      10,7,5,11,2,14,6,4,0,13,9]) (tab [13,5,1,12,6,9,2,4,8,10,14,11,0,7,3]) 3 3 12
      (by unfold tab; decide +kernel) (by unfold tab; decide +kernel)
      (by unfold tab; decide +kernel)
      (by decide +kernel) (by decide +kernel) (by unfold tab; decide +kernel)
      (by unfold tab; decide +kernel)
  · exact @of_tables 17 (tab [11,8,12,5,13,6,1,4,7,0,14,9,15,2,10,3,16]) (tab [9,6,
      13,15,7,3,5,8,1,11,14,0,2,4,10,12,16]) (tab [16,5,3,12,10,15,13,1,9,4,2,0,6,14,7,11,8]) 3 0 4
      (by unfold tab; decide +kernel) (by unfold tab; decide +kernel)
      (by unfold tab; decide +kernel)
      (by decide +kernel) (by decide +kernel) (by unfold tab; decide +kernel)
      (by unfold tab; decide +kernel)
  · exact @of_tables 19 (tab [8,1,9,2,16,14,7,3,18,12,5,15,10,0,6,17,13,11,
      4]) (tab [13,1,3,7,18,10,14,6,0,2,12,17,9,16,5,11,4,15,8]) (tab [1,6,15,9,11,18,13,2,0,5,
      8,14,4,17,10,7,16,12,3]) 2 0 16
      (by unfold tab; decide +kernel) (by unfold tab; decide +kernel)
      (by unfold tab; decide +kernel)
      (by decide +kernel) (by decide +kernel) (by unfold tab; decide +kernel)
      (by unfold tab; decide +kernel)
  · exact @of_tables 21 (tab [12,19,10,6,4,11,17,16,0,7,5,13,1,9,18,8,15,3,2,20,
      14]) (tab [8,12,18,17,4,10,3,9,15,13,2,5,0,11,20,16,7,6,14,1,19]) (tab [4,19,11,3,14,18,5,
      17,2,7,12,6,0,8,15,20,10,13,1,9,16]) 2 5 15
      (by unfold tab; decide +kernel) (by unfold tab; decide +kernel)
      (by unfold tab; decide +kernel)
      (by decide +kernel) (by decide +kernel) (by unfold tab; decide +kernel)
      (by unfold tab; decide +kernel)
  · exact @of_tables 23 (tab [13,0,5,18,21,16,12,11,20,4,3,8,19,14,10,15,2,22,9,17,
      7,6,1]) (tab [1,22,16,10,9,2,21,20,11,18,14,7,6,0,13,15,5,19,3,12,8,4,17]) (tab [15,13,22,
      2,7,17,6,12,21,16,20,5,8,0,18,3,10,4,9,14,11,19,1]) 5 2 6
      (by unfold tab; decide +kernel) (by unfold tab; decide +kernel)
      (by unfold tab; decide +kernel)
      (by decide +kernel) (by decide +kernel) (by unfold tab; decide +kernel)
      (by unfold tab; decide +kernel)
  · exact @of_tables 25 (tab [4,19,1,0,5,7,22,10,23,14,6,21,18,20,12,3,24,17,2,13,
      15,8,11,9,16]) (tab [3,2,18,15,0,4,10,5,21,23,7,22,14,19,9,20,24,17,12,1,13,11,6,8,
      16]) (tab [17,4,5,7,0,9,12,13,16,18,11,23,21,15,22,8,6,24,1,19,20,10,3,14,2]) 1 15 19
      (by unfold tab; decide +kernel) (by unfold tab; decide +kernel)
      (by unfold tab; decide +kernel)
      (by decide +kernel) (by decide +kernel) (by unfold tab; decide +kernel)
      (by unfold tab; decide +kernel)
  · exact @of_tables 27 (tab [5,2,1,25,15,3,13,0,20,18,23,17,8,7,11,19,26,4,10,22,9,
      21,24,14,12,6,16]) (tab [7,2,1,5,17,0,25,13,12,20,18,14,24,6,23,4,26,11,9,15,8,21,19,10,
      22,3,16]) (tab [21,1,22,19,15,0,11,6,25,9,16,4,8,10,17,24,20,26,23,18,7,13,3,12,14,5,
      2]) 2 1 9
      (by unfold tab; decide +kernel) (by unfold tab; decide +kernel)
      (by unfold tab; decide +kernel)
      (by decide +kernel) (by decide +kernel) (by unfold tab; decide +kernel)
      (by unfold tab; decide +kernel)
  · exact @of_tables 29 (tab [24,9,13,22,18,12,8,27,26,1,16,11,17,28,7,14,20,4,6,3,
      21,15,2,19,5,23,0,10,25]) (tab [26,9,22,19,17,24,18,14,6,1,27,11,5,2,15,21,10,12,4,23,16,
      20,3,25,0,28,8,7,13]) (tab [11,20,6,26,16,12,10,5,1,22,24,2,27,19,4,13,17,18,8,3,7,9,14,
      21,0,23,28,25,15]) 1 10 22
      (by unfold tab; decide +kernel) (by unfold tab; decide +kernel)
      (by unfold tab; decide +kernel)
      (by decide +kernel) (by decide +kernel) (by unfold tab; decide +kernel)
      (by unfold tab; decide +kernel)
  · exact @of_tables 31 (tab [26,15,6,14,22,2,9,13,4,10,8,27,29,21,5,25,0,7,18,28,
      12,23,3,30,17,24,20,1,16,11,19]) (tab [16,27,5,22,8,14,2,17,10,6,9,29,20,7,3,1,28,24,18,
      30,26,13,4,21,25,15,0,11,19,12,23]) (tab [18,9,21,6,2,27,7,23,13,19,15,3,22,29,1,16,11,12,
      4,28,30,17,14,20,24,26,0,8,5,10,25]) 3 9 20
      (by unfold tab; decide +kernel) (by unfold tab; decide +kernel)
      (by unfold tab; decide +kernel)
      (by decide +kernel) (by decide +kernel) (by unfold tab; decide +kernel)
      (by unfold tab; decide +kernel)
  · exact @of_tables 33 (tab [7,5,1,18,29,19,15,27,32,14,6,30,20,3,25,9,22,2,28,17,
      13,23,11,24,8,4,21,10,16,26,0,31,12]) (tab [30,2,17,13,25,1,10,0,24,15,27,22,32,20,9,6,28,
      19,3,5,12,26,16,21,23,14,29,7,18,4,11,31,8]) (tab [31,23,21,30,1,9,16,0,12,6,18,14,25,32,
      5,3,27,24,17,11,7,28,22,13,8,4,20,15,26,10,29,19,2]) 1 16 27
      (by unfold tab; decide +kernel) (by unfold tab; decide +kernel)
      (by unfold tab; decide +kernel)
      (by decide +kernel) (by decide +kernel) (by unfold tab; decide +kernel)
      (by unfold tab; decide +kernel)
  · exact @of_tables 35 (tab [6,2,30,8,7,3,17,31,29,16,27,19,21,25,28,10,4,9,34,32,
      14,5,12,22,20,0,26,24,15,33,13,11,23,18,1]) (tab [25,34,1,5,16,21,0,4,3,17,15,31,22,30,20,
      28,9,6,33,11,24,12,23,32,27,13,26,10,14,8,2,7,19,29,18]) (tab [26,1,34,4,29,3,0,9,11,12,
      25,6,13,19,14,31,18,10,30,21,33,8,28,16,7,22,32,17,2,20,15,24,27,5,23]) 8 8 20
      (by unfold tab; decide +kernel) (by unfold tab; decide +kernel)
      (by unfold tab; decide +kernel)
      (by decide +kernel) (by decide +kernel) (by unfold tab; decide +kernel)
      (by unfold tab; decide +kernel)
  · exact @of_tables 37 (tab [29,28,16,24,34,8,18,2,17,5,32,15,1,14,19,30,3,23,36,
      27,20,9,4,25,0,35,12,10,22,26,21,11,31,7,13,33,6]) (tab [24,12,7,16,22,9,36,33,5,21,27,31,
      26,34,13,11,2,8,6,14,20,30,28,17,3,23,29,19,1,0,15,32,10,35,4,25,18]) (tab [20,13,23,5,11,
      14,17,36,19,8,25,33,6,24,2,15,34,31,18,22,27,3,10,26,16,21,12,1,30,0,4,28,7,9,29,35,
      32]) 1 28 31
      (by unfold tab; decide +kernel) (by unfold tab; decide +kernel)
      (by unfold tab; decide +kernel)
      (by decide +kernel) (by decide +kernel) (by unfold tab; decide +kernel)
      (by unfold tab; decide +kernel)
  · exact @of_tables 39 (tab [34,23,1,6,31,12,7,22,33,37,28,27,8,21,4,20,26,14,32,
      10,2,25,0,35,18,17,24,11,13,16,30,5,38,3,36,15,29,9,19]) (tab [22,2,20,33,14,31,3,6,12,37,
      19,27,5,28,17,35,29,25,24,38,15,13,7,1,26,21,16,11,10,36,30,4,18,8,0,23,34,9,
      32]) (tab [30,6,34,3,21,15,32,5,13,33,16,37,23,31,18,7,11,22,10,35,38,20,1,27,28,8,29,4,9,
      14,19,25,36,24,0,12,17,26,2]) 2 2 34
      (by unfold tab; decide +kernel) (by unfold tab; decide +kernel)
      (by unfold tab; decide +kernel)
      (by decide +kernel) (by decide +kernel) (by unfold tab; decide +kernel)
      (by unfold tab; decide +kernel)

/-- Explicit orthomorphism tables for odd orders in the indicated range. -/
lemma orth_exists_41_73 (s : ℕ) (hs : Odd s) (h40 : 40 ≤ s) (h73 : s ≤ 73) :
    ∃ (f : ZMod s ≃ ZMod s) (a b c : ZMod s), (Function.Injective fun t => f t - t) ∧
      a ≠ 0 ∧ b ≠ c ∧ f b = a + f (c - a) ∧ f c = a + f (b - a) := by
  interval_cases s
  all_goals try (exfalso; revert hs; decide)
  · exact @of_tables 41 (tab [36,31,14,5,21,23,33,4,2,37,39,12,17,3,27,15,22,10,26,
      29,19,30,0,6,38,16,1,25,32,8,11,13,35,40,18,9,28,7,34,24,20]) (tab [22,26,8,13,7,3,23,37,
      29,35,17,30,11,31,2,15,25,12,34,20,40,4,16,5,39,27,18,14,36,19,21,1,28,6,38,32,0,9,24,10,
      33]) (tab [15,11,3,32,28,12,16,33,18,21,19,37,2,14,24,35,26,4,5,22,29,40,30,31,23,34,39,6,
      9,10,1,13,25,36,17,8,0,38,7,27,20]) 3 0 9
      (by unfold tab; decide +kernel) (by unfold tab; decide +kernel)
      (by unfold tab; decide +kernel)
      (by decide +kernel) (by decide +kernel) (by unfold tab; decide +kernel)
      (by unfold tab; decide +kernel)
  · exact @of_tables 43 (tab [31,27,30,26,17,7,24,0,6,4,21,41,15,18,14,37,10,34,2,
      11,32,29,8,22,20,40,3,36,19,39,12,35,33,9,5,25,42,1,16,28,13,38,23]) (tab [7,37,18,26,9,
      34,8,5,22,33,16,19,30,40,14,12,38,4,13,28,24,10,23,42,6,35,3,1,39,21,2,0,20,32,17,31,27,
      15,41,29,25,11,36]) (tab [14,32,5,12,31,13,36,37,21,27,29,10,20,4,34,25,40,17,6,33,26,38,
      15,3,42,30,1,18,2,22,11,0,39,35,28,19,7,16,9,24,41,8,23]) 2 12 42
      (by unfold tab; decide +kernel) (by unfold tab; decide +kernel)
      (by unfold tab; decide +kernel)
      (by decide +kernel) (by decide +kernel) (by unfold tab; decide +kernel)
      (by unfold tab; decide +kernel)
  · exact @of_tables 45 (tab [21,0,5,40,43,2,17,8,38,9,30,27,35,19,41,33,31,4,16,26,
      42,23,6,12,29,37,36,13,11,1,25,39,20,14,24,15,32,28,7,3,44,34,10,22,18]) (tab [1,29,5,39,
      17,2,22,38,7,9,42,28,23,27,33,35,18,6,44,13,32,0,43,21,34,30,19,11,37,24,10,16,36,15,41,
      12,26,25,8,31,3,14,20,4,40]) (tab [9,7,21,2,40,24,13,19,31,39,26,6,25,42,38,16,11,29,15,
      44,10,0,20,12,43,35,33,14,28,22,8,27,17,32,23,34,37,3,41,4,30,36,5,18,1]) 4 12 20
      (by unfold tab; decide +kernel) (by unfold tab; decide +kernel)
      (by unfold tab; decide +kernel)
      (by decide +kernel) (by decide +kernel) (by unfold tab; decide +kernel)
      (by unfold tab; decide +kernel)
  · exact @of_tables 47 (tab [28,23,20,9,19,2,32,1,22,11,18,36,12,3,45,39,27,46,6,
      15,5,14,43,10,37,16,24,34,40,30,0,17,31,38,29,44,8,41,7,42,13,4,25,35,33,21,26]) (tab [30,
      7,5,13,41,20,18,38,36,3,23,9,12,40,21,19,25,31,10,4,2,45,8,1,26,42,46,16,0,34,29,32,6,44,
      27,43,11,24,33,15,28,37,39,22,35,14,17]) (tab [12,29,9,39,37,33,3,27,10,35,41,16,28,24,8,
      4,38,30,2,36,40,22,1,45,15,11,6,46,0,17,42,14,20,31,23,18,44,13,25,43,21,7,34,19,5,26,
      32]) 2 0 1
      (by unfold tab; decide +kernel) (by unfold tab; decide +kernel)
      (by unfold tab; decide +kernel)
      (by decide +kernel) (by decide +kernel) (by unfold tab; decide +kernel)
      (by unfold tab; decide +kernel)
  · exact @of_tables 49 (tab [35,19,14,12,40,39,28,36,27,11,48,4,18,34,44,10,32,31,
      21,20,16,26,42,17,41,3,25,1,5,8,13,22,30,46,9,23,2,47,38,15,24,45,0,33,6,37,43,29,
      7]) (tab [42,27,36,25,11,28,44,48,29,34,15,9,3,30,2,39,20,23,12,1,19,18,31,35,40,26,21,8,
      6,47,32,17,16,43,13,0,7,45,38,5,4,24,22,46,14,41,33,37,10]) (tab [38,19,9,18,41,21,12,42,
      48,3,37,44,2,33,17,36,16,24,1,8,22,13,6,27,34,39,28,25,29,7,14,47,30,40,5,0,4,35,10,43,31,
      45,11,23,15,20,46,32,26]) 3 7 46
      (by unfold tab; decide +kernel) (by unfold tab; decide +kernel)
      (by unfold tab; decide +kernel)
      (by decide +kernel) (by decide +kernel) (by unfold tab; decide +kernel)
      (by unfold tab; decide +kernel)
  · exact @of_tables 51 (tab [41,23,36,10,48,33,46,7,6,30,43,12,31,28,22,19,4,27,3,
      32,1,47,42,35,26,11,0,21,20,9,44,18,49,24,40,8,14,34,37,50,45,17,38,15,39,29,25,5,13,16,
      2]) (tab [26,20,50,18,16,47,8,7,35,29,3,25,11,48,36,43,49,41,31,15,28,27,14,1,33,46,24,17,
      13,45,9,12,19,5,37,23,2,38,42,44,34,0,22,10,30,40,6,21,4,32,39]) (tab [7,11,24,50,15,40,
      34,3,14,47,17,39,23,19,30,13,48,32,49,12,22,9,1,43,35,26,21,41,5,36,46,29,20,10,2,45,18,
      25,31,16,6,0,33,28,4,27,44,42,37,8,38]) 4 13 37
      (by unfold tab; decide +kernel) (by unfold tab; decide +kernel)
      (by unfold tab; decide +kernel)
      (by decide +kernel) (by decide +kernel) (by unfold tab; decide +kernel)
      (by unfold tab; decide +kernel)
  · exact @of_tables 53 (tab [42,15,35,40,27,51,23,28,49,7,41,36,24,16,44,47,43,9,4,
      2,31,25,32,17,39,10,22,26,34,30,20,13,50,6,1,48,38,12,29,8,21,46,37,19,0,11,33,18,45,3,5,
      14,52]) (tab [44,34,19,49,18,50,33,9,39,17,25,45,37,31,51,1,13,23,47,43,30,40,26,6,12,21,
      27,4,7,38,29,20,22,46,28,2,11,42,36,24,3,10,0,16,14,48,41,15,35,8,32,5,52]) (tab [52,29,
      36,13,21,41,28,49,50,44,22,20,12,35,1,24,51,6,32,45,34,7,39,4,47,11,33,16,37,43,14,10,15,
      2,40,31,19,3,25,18,46,8,0,30,38,17,5,23,42,26,48,9,27]) 5 21 35
      (by unfold tab; decide +kernel) (by unfold tab; decide +kernel)
      (by unfold tab; decide +kernel)
      (by decide +kernel) (by decide +kernel) (by unfold tab; decide +kernel)
      (by unfold tab; decide +kernel)
  · exact @of_tables 55 (tab [34,19,18,4,36,9,37,50,38,51,15,22,29,39,33,5,30,3,7,
      25,0,2,17,21,46,28,54,47,12,1,23,43,32,16,44,26,6,11,35,41,48,10,27,42,53,52,24,13,40,31,
      8,45,20,49,14]) (tab [20,29,21,17,3,15,36,18,50,5,41,37,28,47,54,10,33,22,2,1,52,23,11,30,
      46,19,35,42,25,12,16,49,32,14,0,38,4,6,8,13,48,39,43,31,34,51,24,27,40,53,7,9,45,44,
      26]) (tab [32,3,39,25,5,10,19,45,40,44,34,11,31,50,16,54,2,12,1,14,27,47,24,52,41,36,13,
      29,26,37,8,6,4,46,0,20,21,49,33,28,42,17,9,7,18,15,35,48,30,51,22,53,38,23,43]) 2 3 23
      (by unfold tab; decide +kernel) (by unfold tab; decide +kernel)
      (by unfold tab; decide +kernel)
      (by decide +kernel) (by decide +kernel) (by unfold tab; decide +kernel)
      (by unfold tab; decide +kernel)
  · exact @of_tables 57 (tab [40,21,30,20,49,48,25,4,37,31,26,17,14,0,28,41,5,1,16,
      55,12,6,2,32,15,7,27,35,39,19,3,52,44,56,47,50,11,18,34,9,43,46,36,10,51,38,45,42,24,23,
      54,29,13,53,22,8,33]) (tab [13,17,22,30,7,16,21,25,55,39,43,36,20,52,12,24,18,11,37,29,3,
      1,54,49,48,6,10,26,14,51,2,9,23,56,38,27,42,8,45,28,0,15,47,40,32,46,41,34,5,4,35,44,31,
      53,50,19,33]) (tab [53,26,12,40,50,41,11,44,27,23,55,28,32,34,14,35,10,3,52,6,1,31,9,33,
      43,54,15,39,2,8,30,49,36,48,56,51,19,22,37,25,0,17,21,5,13,4,16,29,24,20,45,42,47,38,7,18,
      46]) 1 5 35
      (by unfold tab; decide +kernel) (by unfold tab; decide +kernel)
      (by unfold tab; decide +kernel)
      (by decide +kernel) (by decide +kernel) (by unfold tab; decide +kernel)
      (by unfold tab; decide +kernel)
  · exact @of_tables 59 (tab [31,54,41,20,37,28,32,7,33,36,22,18,2,4,42,3,14,13,21,
      40,58,43,38,24,16,1,15,45,34,10,29,9,52,44,11,19,23,8,48,12,5,56,51,25,46,49,0,30,53,57,
      35,6,27,39,47,50,26,17,55]) (tab [46,25,12,15,13,40,51,7,37,31,29,34,39,17,16,26,24,57,11,
      35,3,18,10,36,23,43,56,52,5,30,47,0,6,8,28,50,9,4,22,53,19,2,14,21,33,27,44,54,38,45,55,
      42,32,48,1,58,41,49,20]) (tab [7,23,44,18,45,48,28,11,49,42,38,33,10,46,51,41,22,3,27,57,
      32,19,21,5,40,8,6,9,14,56,37,0,39,4,52,25,34,31,20,2,29,43,47,35,50,53,36,15,26,12,13,24,
      54,1,55,17,58,16,30]) 4 21 57
      (by unfold tab; decide +kernel) (by unfold tab; decide +kernel)
      (by unfold tab; decide +kernel)
      (by decide +kernel) (by decide +kernel) (by unfold tab; decide +kernel)
      (by unfold tab; decide +kernel)
  · exact @of_tables 61 (tab [16,28,57,4,15,27,39,6,33,53,58,42,29,26,51,25,34,13,2,
      19,22,0,60,52,12,59,8,48,56,3,54,24,46,36,32,10,45,17,50,31,18,38,7,47,49,35,41,55,37,30,
      9,20,23,44,40,1,14,11,43,21,5]) (tab [21,55,18,29,3,60,7,42,26,50,35,57,24,17,56,4,0,37,
      40,19,51,59,20,52,31,15,13,5,1,12,49,39,34,8,16,45,33,48,41,6,54,46,11,58,53,36,32,43,27,
      44,38,14,23,9,30,47,28,2,10,25,22]) (tab [19,3,20,33,43,44,60,55,47,36,15,4,38,13,32,57,0,
      12,16,56,50,27,5,59,30,8,42,1,28,23,51,11,52,6,25,29,35,14,22,40,21,37,49,26,9,18,58,54,
      10,24,48,45,53,39,31,2,46,17,41,34,7]) 1 18 56
      (by unfold tab; decide +kernel) (by unfold tab; decide +kernel)
      (by unfold tab; decide +kernel)
      (by decide +kernel) (by decide +kernel) (by unfold tab; decide +kernel)
      (by unfold tab; decide +kernel)
  · exact @of_tables 63 (tab [55,38,16,50,47,0,32,39,24,6,54,61,2,35,42,33,46,26,20,
      4,11,36,56,28,22,13,59,5,52,25,9,14,45,10,44,43,29,48,58,51,15,7,41,37,30,34,53,23,49,3,
      12,57,8,21,27,19,60,17,40,31,18,1,62]) (tab [5,61,12,49,19,27,9,41,52,30,33,20,50,25,31,
      40,2,57,60,55,18,53,24,47,8,29,17,54,23,36,44,59,6,15,45,13,21,43,1,7,58,42,14,35,34,32,
      16,4,37,48,3,39,28,46,10,0,22,51,38,26,56,11,62]) (tab [62,48,18,61,56,23,51,46,35,17,34,
      37,39,32,2,21,8,49,15,52,38,60,13,57,28,50,6,55,14,41,16,53,7,26,22,59,54,1,40,47,33,27,
      30,4,10,58,31,3,19,44,11,25,45,12,20,0,36,43,5,29,9,24,42]) 1 12 62
      (by unfold tab; decide +kernel) (by unfold tab; decide +kernel)
      (by unfold tab; decide +kernel)
      (by decide +kernel) (by decide +kernel) (by unfold tab; decide +kernel)
      (by unfold tab; decide +kernel)
  · exact @of_tables 65 (tab [47,27,54,43,60,35,61,41,53,18,26,6,15,9,55,40,2,39,64,
      37,14,13,19,25,8,52,62,33,32,1,58,10,42,56,23,50,36,11,57,38,45,0,49,31,21,46,29,59,12,63,
      17,44,4,51,22,28,34,3,24,7,30,16,5,48,20]) (tab [41,29,16,57,52,62,11,59,24,13,31,37,48,
      21,20,12,61,50,9,22,64,44,54,34,58,23,10,1,55,46,60,43,28,27,56,5,36,19,39,17,15,7,32,3,
      51,40,45,0,63,42,35,53,25,8,2,14,33,38,30,47,4,6,26,49,18]) (tab [36,45,23,12,28,40,27,42,
      62,9,32,57,47,59,49,35,10,52,19,38,61,64,17,33,41,15,1,25,30,48,5,58,50,54,7,60,26,29,55,
      37,3,14,44,56,31,8,18,0,46,24,63,16,2,43,34,6,4,21,51,20,11,13,22,53,39]) 2 7 19
      (by unfold tab; decide +kernel) (by unfold tab; decide +kernel)
      (by unfold tab; decide +kernel)
      (by decide +kernel) (by decide +kernel) (by unfold tab; decide +kernel)
      (by unfold tab; decide +kernel)
  · exact @of_tables 67 (tab [29,65,2,44,27,57,53,33,51,43,50,10,23,19,8,11,54,36,4,
      55,37,0,13,30,26,47,16,28,41,39,25,14,21,49,59,38,64,18,58,3,32,7,60,6,56,20,61,12,46,42,
      22,5,40,31,62,15,24,66,35,63,17,45,9,1,34,52,48]) (tab [21,63,2,39,18,51,43,41,14,62,11,
      15,47,22,31,55,26,60,37,13,45,32,50,12,56,30,24,4,27,0,23,53,40,7,64,58,17,20,35,29,52,28,
      49,9,3,61,48,25,66,33,10,8,65,6,16,19,44,5,38,34,42,46,54,59,36,1,57]) (tab [2,27,24,35,
      59,63,13,23,54,57,29,12,44,28,62,46,33,20,42,17,38,51,25,4,60,34,7,55,36,0,43,39,47,41,9,
      56,19,64,16,50,10,3,45,8,58,53,21,6,37,66,31,61,5,18,65,52,32,26,22,40,49,14,30,15,1,48,
      11]) 3 12 48
      (by unfold tab; decide +kernel) (by unfold tab; decide +kernel)
      (by unfold tab; decide +kernel)
      (by decide +kernel) (by decide +kernel) (by unfold tab; decide +kernel)
      (by unfold tab; decide +kernel)
  · exact @of_tables 69 (tab [5,41,46,45,25,29,39,27,19,56,4,52,15,11,20,22,34,51,1,
      67,21,57,53,8,0,63,61,26,30,59,44,68,40,14,43,60,36,47,66,23,28,33,58,38,18,35,65,17,37,
      42,3,9,32,16,31,12,10,48,55,2,64,7,6,50,24,13,62,49,54]) (tab [24,18,59,50,10,0,62,61,23,
      51,56,13,55,65,33,12,53,47,44,8,14,20,15,39,64,4,27,7,40,5,28,54,52,41,16,45,36,48,43,6,
      32,1,49,34,30,3,2,37,57,67,63,17,11,22,68,58,9,21,42,29,35,26,66,25,60,46,38,19,
      31]) (tab [36,20,28,12,60,0,14,15,32,34,37,8,59,62,30,61,42,65,16,46,7,4,50,56,5,35,55,51,
      38,64,29,22,53,6,17,26,21,31,25,47,1,11,3,44,2,24,54,9,19,52,33,67,18,39,23,68,63,40,48,
      45,57,41,49,10,43,66,58,13,27]) 1 30 35
      (by unfold tab; decide +kernel) (by unfold tab; decide +kernel)
      (by unfold tab; decide +kernel)
      (by decide +kernel) (by decide +kernel) (by unfold tab; decide +kernel)
      (by unfold tab; decide +kernel)
  · exact @of_tables 71 (tab [24,41,59,47,62,31,11,10,16,63,25,58,9,20,7,40,53,56,
      36,21,37,67,22,0,44,15,55,49,69,61,65,32,66,29,23,6,52,19,18,48,14,35,30,3,50,64,8,38,43,
      60,17,1,51,34,39,33,54,13,70,2,12,45,4,28,68,57,5,46,27,26,42]) (tab [23,51,59,43,62,66,
      35,14,46,12,7,6,60,57,40,25,8,50,38,37,13,19,22,34,0,10,69,68,63,33,42,5,31,55,53,41,18,
      20,47,54,15,1,70,48,24,61,67,3,39,27,44,52,36,16,56,26,17,65,11,2,49,29,4,9,45,30,32,21,
      64,28,58]) (tab [22,31,19,7,64,6,44,13,8,39,66,49,58,62,59,10,36,20,18,45,24,51,27,60,0,
      15,5,57,69,26,68,43,29,46,32,30,63,16,50,17,1,28,35,70,3,40,21,11,23,55,67,38,53,37,9,61,
      54,2,4,42,34,25,47,65,14,41,48,33,12,56,52]) 2 25 59
      (by unfold tab; decide +kernel) (by unfold tab; decide +kernel)
      (by unfold tab; decide +kernel)
      (by decide +kernel) (by decide +kernel) (by unfold tab; decide +kernel)
      (by unfold tab; decide +kernel)
  · exact @of_tables 73 (tab [56,12,71,34,63,44,6,9,2,13,33,68,0,45,39,30,28,15,8,
      29,41,69,14,53,19,51,23,70,50,20,10,66,48,52,47,24,37,46,65,7,11,5,21,4,17,62,64,3,72,54,
      57,59,26,67,35,42,32,60,36,22,25,43,61,18,31,58,38,27,1,16,55,40,49]) (tab [12,68,8,47,43,
      41,6,39,18,7,30,40,1,9,22,17,69,44,63,24,29,42,59,26,35,60,52,67,16,19,15,64,56,10,3,54,
      58,36,66,14,71,20,55,61,5,13,37,34,32,72,28,25,33,23,49,70,0,50,65,51,57,62,45,4,46,38,31,
      53,11,21,27,2,48]) (tab [6,36,7,57,9,49,68,50,51,37,19,1,16,34,53,15,32,45,46,33,69,20,28,
      10,48,14,25,38,63,47,23,3,13,67,43,31,59,41,60,5,64,39,71,27,40,66,44,52,21,56,72,58,42,
      30,54,61,0,11,70,4,55,12,35,18,29,22,65,8,24,2,26,17,62]) 1 25 29
      (by unfold tab; decide +kernel) (by unfold tab; decide +kernel)
      (by unfold tab; decide +kernel)
      (by decide +kernel) (by decide +kernel) (by unfold tab; decide +kernel)
      (by unfold tab; decide +kernel)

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

/-- For every odd `s` with `7 ≤ s ≤ 73` there is an orthomorphism of `ZMod s` whose square
`F(x,y) = x + f(y-x)` contains an intercalate in rows `0, a` and columns `b, c`. -/
lemma orth_exists_le73 (s : ℕ) (hs : Odd s) (h7 : 7 ≤ s) (h73 : s ≤ 73) :
    ∃ (f : ZMod s ≃ ZMod s) (a b c : ZMod s), (Function.Injective fun t => f t - t) ∧
      a ≠ 0 ∧ b ≠ c ∧ f b = a + f (c - a) ∧ f c = a + f (b - a) := by
  by_cases h39 : s ≤ 39
  · exact orth_exists_7_39 s hs h7 h39 h73
  · have h40 : 40 ≤ s := by omega
    exact orth_exists_41_73 s hs h40 h73

/-- The explicit order-five Latin square. -/
def square5 (x y : ZMod 5) : ZMod 5 :=
  let rows : Fin 5 → ℕ := ![1234, 10342, 24013, 32401, 43120]
  ↑(rows x / 10 ^ (4 - y.val) % 10)

/-- The explicit order-five difference scheme. -/
def scheme5 : Scheme 5 :=
  fun p => ![0, p.1, p.2, square5 p.1 p.2]

/-- The two binary labels used for the order-five construction. -/
def lab05 : Fin 2 ↪ ZMod 5 := ⟨![0, 1], by decide⟩

/-- Select the developed order-five row for a binary word. -/
def pick5 (r : Fin 8) : (ZMod 5 × ZMod 5) × ZMod 5 :=
  ((lab05 (evenB r 1) - lab05 (evenB r 0), lab05 (evenB r 2) - lab05 (evenB r 0)),
    lab05 (evenB r 0))

lemma pick5_spec : ∀ r i, develop scheme5 (pick5 r) i = lab05 (evenB r i) := by
  unfold develop scheme5 pick5 lab05 evenB square5
  decide

lemma order_five : IsD3 scheme5 ∧ IndexOneOA (develop scheme5) ∧
    ContainsBinary (develop scheme5) ∧
    Nat.card ((ZMod 5 × ZMod 5) × ZMod 5) = 5 ^ 3 := by
  have hD : IsD3 scheme5 := by
    apply isD3_latin square5
    · unfold square5; decide
    · unfold square5; decide
    · unfold square5; decide
  refine ⟨hD, developed hD, ?_, size⟩
  have pinj : Function.Injective pick5 := by
    intro r r' h
    apply evenB_inj
    funext i
    have := pick5_spec r i
    rw [h, pick5_spec r' i] at this
    exact lab05.injective this.symm
  exact ⟨evenB, ⟨pick5, pinj⟩, fun _ => lab05, evenB_oa, pick5_spec⟩

/-- Conjecture 2.16 of Niu, Lei and Tian for every odd `s` with `5 ≤ s ≤ 73`: a cyclic
`D₃(s², 4, s)` whose development contains an `OA(8, 4, 2, 3)`, with outer size `s³`. -/
theorem main_theorem : ∀ s : ℕ, Odd s → 5 ≤ s → s ≤ 73 →
    (∃ D : Scheme s, IsD3 D ∧ IndexOneOA (develop D) ∧
      ContainsBinary (develop D) ∧
      Nat.card ((ZMod s × ZMod s) × ZMod s) = s ^ 3) ∧ RunBound s := by
  intro s hs h5 h73
  have hne : NeZero s := ⟨by omega⟩
  rcases Nat.lt_or_ge s 7 with hlt | h7
  · obtain rfl : s = 5 := by
      rcases hs with ⟨k, rfl⟩; omega
    exact ⟨⟨scheme5, order_five⟩, @bound 5 hne⟩
  · obtain ⟨f, a, b, c, hg, ha, hbc, h1, h2⟩ := orth_exists_le73 s hs h7 h73
    exact ⟨@construct s hne f hg a b c ha hbc h1 h2, @bound s hne⟩

end P044B
