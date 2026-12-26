/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import Mathlib.Combinatorics.Young.SemistandardTableau
public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
public import Mathlib.Basic.Real.Basic

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Fintype.Pi
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Tactic.Linarith

/-!
# Schur polynomials from semistandard Young tableaux

Schur polynomials `s_μ(x₀, …, x_{d-1})` defined combinatorially as sums over semistandard Young
tableaux (Mathlib's `SemistandardYoungTableau`) with entries in `{0, …, d - 1}`, together with the
elementary estimates used in `paper/paper.tex` for the bounded-box analysis.

## Main definitions

* `Lieb.ssytBounded μ d`: semistandard tableaux of shape `μ` with all entries `< d` (a `Fintype`).
* `Lieb.schurPoly μ x`: the Schur polynomial, over any commutative semiring.
* `Lieb.rowDiagram m`: the one-row shape `(m)`.
* `Lieb.BenderKnuth.bk`: the Bender–Knuth involution exchanging free `a`'s and `(a + 1)`'s.

## Main results

* `schurPoly_nonneg`, `schurPoly_mono`, `schurPoly_pos`, `schurPoly_one_pos`.
* `schurPoly_empty`, `schurPoly_zero_of_lt_colLen`, `schurPoly_one`, `schurPoly_const_mul`.
* `schurPoly_one_row`: `s_(m) = h_m`.
* `schurPoly_symmetric`: `s_μ` is symmetric, via Bender–Knuth involutions
  (`schurPoly_swap_succ` for adjacent transpositions).
* `hsymm_le_prod_inv`: `h_m(x) ≤ t^{-m} ∏_j (1 - t x_j)⁻¹`.
* `schurPoly_le_truncate`: SSYT eigenvalue truncation.

The bialternant and hook-content formulas, Sra's normalized-Schur monotonicity theorem, and
the normalized Schur bound in `paper/paper.tex` are not formalized here.
-/

public section

namespace Lieb

open Finset

/-- Semistandard Young tableaux of shape `μ` whose entries all lie in `{0, …, d - 1}`. -/
@[expose] def ssytBounded (μ : YoungDiagram) (d : ℕ) : Type :=
  { T : SemistandardYoungTableau μ // ∀ c ∈ μ.cells, T c.1 c.2 < d }

namespace ssytBounded

variable {μ : YoungDiagram} {d : ℕ}

/-- The label of a cell of `μ` in a bounded tableau, as an element of `Fin d`. -/
def label (T : ssytBounded μ d) (c : μ.cells) : Fin d :=
  ⟨T.val c.val.1 c.val.2, T.property c.val c.property⟩

theorem label_injective : Function.Injective (label (μ := μ) (d := d)) := by
  intro T T' h
  apply Subtype.ext
  ext i j
  by_cases hc : (i, j) ∈ μ
  · have := congrArg Fin.val (congrFun h ⟨(i, j), (μ.mem_cells _).2 hc⟩)
    simpa [label] using this
  · rw [T.val.zeros hc, T'.val.zeros hc]

noncomputable instance : Fintype (ssytBounded μ d) :=
  Fintype.ofInjective _ label_injective

end ssytBounded

/-- The Schur polynomial `s_μ(x₀, …, x_{d-1})`, as a sum over bounded semistandard tableaux. -/
noncomputable def schurPoly {R : Type*} [CommSemiring R] {d : ℕ} (μ : YoungDiagram)
    (x : Fin d → R) : R :=
  ∑ T : ssytBounded μ d, ∏ c : μ.cells, x (T.label c)

/-- An entry of a semistandard tableau is at least its row index. -/
theorem ssyt_row_le_entry {μ : YoungDiagram}
    (T : SemistandardYoungTableau μ) {i j : ℕ} (h : (i, j) ∈ μ) : i ≤ T i j := by
  induction i with
  | zero => exact Nat.zero_le _
  | succ i ih =>
    have hi : (i, j) ∈ μ := μ.up_left_mem (Nat.le_succ i) le_rfl h
    exact Nat.succ_le_of_lt ((ih hi).trans_lt (T.col_strict (Nat.lt_add_one i) h))

/-- The highest-weight tableau, which uses only the labels `0, …, μ.colLen 0 - 1`. -/
def ssytBounded.highestWeight {μ : YoungDiagram} {d : ℕ} (hd : μ.colLen 0 ≤ d) :
    ssytBounded μ d :=
  ⟨SemistandardYoungTableau.highestWeight μ, fun c hc => by
    have hc' : c ∈ μ := (μ.mem_cells c).1 hc
    have h1 : c.1 < μ.colLen c.2 := μ.mem_iff_lt_colLen.1 hc'
    have h2 := μ.colLen_anti 0 c.2 (Nat.zero_le _)
    simp only [SemistandardYoungTableau.highestWeight_apply, hc', ite_true]
    omega⟩

/-- If `μ` has more than `d` rows, there are no tableaux of shape `μ` with labels below `d`. -/
theorem ssytBounded.isEmpty_of_lt_colLen {μ : YoungDiagram} {d : ℕ} (h : d < μ.colLen 0) :
    IsEmpty (ssytBounded μ d) := by
  refine ⟨fun T => ?_⟩
  have hc : (d, 0) ∈ μ := μ.mem_iff_lt_colLen.2 h
  have h1 := ssyt_row_le_entry T.val hc
  have h2 := T.property (d, 0) ((μ.mem_cells _).2 hc)
  exact absurd h2 (not_lt.2 h1)

section CommSemiring

variable {R : Type*} [CommSemiring R] {d : ℕ}

theorem schurPoly_zero_of_lt_colLen {μ : YoungDiagram} (h : d < μ.colLen 0) (x : Fin d → R) :
    schurPoly μ x = 0 := by
  have := ssytBounded.isEmpty_of_lt_colLen h
  simp [schurPoly]

theorem schurPoly_empty (x : Fin d → R) : schurPoly (⊥ : YoungDiagram) x = 1 := by
  have hc : ∀ c : (⊥ : YoungDiagram).cells, False := fun c =>
    YoungDiagram.notMem_bot c.val ((YoungDiagram.mem_cells _).1 c.property)
  have : IsEmpty (⊥ : YoungDiagram).cells := ⟨hc⟩
  have hb : (⊥ : YoungDiagram).colLen 0 ≤ d := by
    rw [YoungDiagram.colLen_eq_card]
    simp [YoungDiagram.col]
  let _ : Unique (ssytBounded ⊥ d) :=
    { default := ssytBounded.highestWeight hb
      uniq := fun T => ssytBounded.label_injective (funext fun c => (hc c).elim) }
  rw [schurPoly, Fintype.sum_unique, Fintype.prod_empty]

/-- Evaluating at the all-ones vector counts the bounded tableaux. -/
theorem schurPoly_one (μ : YoungDiagram) :
    schurPoly μ (1 : Fin d → R) = Fintype.card (ssytBounded μ d) := by
  simp [schurPoly]

/-- Schur polynomials are homogeneous of degree `|μ|`. -/
theorem schurPoly_const_mul (μ : YoungDiagram) (c : R) (x : Fin d → R) :
    schurPoly μ (fun i => c * x i) = c ^ μ.card * schurPoly μ x := by
  simp only [schurPoly, prod_mul_distrib, prod_const, card_univ, mul_sum, Fintype.card_coe]

end CommSemiring

/-! ### One-row shapes -/

section OneRow

variable {d : ℕ}

/-- The one-row Young diagram `(m)`. -/
def rowDiagram (m : ℕ) : YoungDiagram where
  cells := {0} ×ˢ range m
  isLowerSet := by
    intro a b hab ha
    simp only [coe_product, coe_singleton, coe_range, Set.mem_prod, Set.mem_singleton_iff,
      Set.mem_Iio] at ha ⊢
    exact ⟨Nat.le_zero.1 (ha.1 ▸ hab.1), lt_of_le_of_lt hab.2 ha.2⟩

theorem mem_rowDiagram {m : ℕ} {c : ℕ × ℕ} : c ∈ rowDiagram m ↔ c.1 = 0 ∧ c.2 < m := by
  rw [← YoungDiagram.mem_cells]
  simp only [rowDiagram, mem_product, mem_singleton, mem_range]

theorem rowLen_rowDiagram_zero (m : ℕ) : (rowDiagram m).rowLen 0 = m := by
  refine le_antisymm ?_ ?_
  · by_contra h
    exact (lt_irrefl m) (mem_rowDiagram.1 ((rowDiagram m).mem_iff_lt_rowLen.2
      (not_le.1 h))).2
  · by_contra h
    exact absurd ((rowDiagram m).mem_iff_lt_rowLen.1 (mem_rowDiagram.2 ⟨rfl, not_le.1 h⟩))
      (lt_irrefl _)

namespace ssytBounded

variable {m : ℕ}

/-- The one-row tableau with weakly increasing entries `f`. -/
def ofMonotone (f : Fin m → Fin d) (hf : Monotone f) : ssytBounded (rowDiagram m) d :=
  ⟨{ entry := fun i j => if h : i = 0 ∧ j < m then (f ⟨j, h.2⟩ : ℕ) else 0
     row_weak' := by
       intro i j1 j2 hj hc
       obtain ⟨hi, hj2⟩ := mem_rowDiagram.1 hc
       simp only at hi hj2
       rw [dite_eq_left ⟨hi, hj.trans hj2⟩, dite_eq_left ⟨hi, hj2⟩]
       exact hf (Fin.mk_le_mk.2 hj.le)
     col_strict' := by
       intro i1 i2 j hi hc
       exact absurd (mem_rowDiagram.1 hc).1 (Nat.pos_iff_ne_zero.1 (Nat.zero_lt_of_lt hi))
     zeros' := by
       intro i j hc
       rw [dite_eq_right]
       exact fun h => hc (mem_rowDiagram.2 h) },
    fun c hc => by
      have h := mem_rowDiagram.1 ((YoungDiagram.mem_cells _).1 hc)
      simp only [SemistandardYoungTableau.entry_eq_coe.symm]
      change (if h : c.1 = 0 ∧ c.2 < m then (f ⟨c.2, h.2⟩ : ℕ) else 0) < d
      rw [dite_eq_left h]
      exact (f _).isLt⟩

/-- The row of a one-row tableau, read left to right. -/
def rowEntries (T : ssytBounded (rowDiagram m) d) (k : Fin m) : Fin d :=
  T.label ⟨(0, k), (YoungDiagram.mem_cells _).2 (mem_rowDiagram.2 ⟨rfl, k.isLt⟩)⟩

theorem rowEntries_monotone (T : ssytBounded (rowDiagram m) d) : Monotone T.rowEntries := by
  intro a b hab
  exact T.val.row_weak_of_le (Fin.le_def.1 hab) (mem_rowDiagram.2 ⟨rfl, b.isLt⟩)

theorem rowEntries_ofMonotone (f : Fin m → Fin d) (hf : Monotone f) :
    (ofMonotone f hf).rowEntries = f := by
  funext k
  apply Fin.ext
  change (if h : 0 = 0 ∧ (k : ℕ) < m then (f ⟨k, h.2⟩ : ℕ) else 0) = f k
  rw [dite_eq_left ⟨rfl, k.isLt⟩]

theorem rowEntries_injective : Function.Injective (rowEntries (m := m) (d := d)) := by
  intro T T' h
  apply Subtype.ext
  ext i j
  by_cases hc : (i, j) ∈ rowDiagram m
  · obtain ⟨hi, hj⟩ := mem_rowDiagram.1 hc
    simp only at hi hj
    subst hi
    exact congrArg Fin.val (congrFun h ⟨j, hj⟩)
  · rw [T.val.zeros hc, T'.val.zeros hc]

theorem prod_label_eq_prod_rowEntries {R : Type*} [CommMonoid R] (x : Fin d → R)
    (T : ssytBounded (rowDiagram m) d) :
    ∏ c : (rowDiagram m).cells, x (T.label c) = ∏ k : Fin m, x (T.rowEntries k) := by
  refine Fintype.prod_equiv
    { toFun := fun c => ⟨c.val.2, (mem_rowDiagram.1 ((YoungDiagram.mem_cells _).1 c.property)).2⟩
      invFun := fun k => ⟨(0, k), (YoungDiagram.mem_cells _).2 (mem_rowDiagram.2 ⟨rfl, k.isLt⟩)⟩
      left_inv := fun c => by
        have h := (mem_rowDiagram.1 ((YoungDiagram.mem_cells _).1 c.property)).1
        apply Subtype.ext
        exact Prod.ext h.symm rfl
      right_inv := fun k => rfl } _ _ fun c => ?_
  have h := (mem_rowDiagram.1 ((YoungDiagram.mem_cells _).1 c.property)).1
  obtain ⟨⟨i, j⟩, hc⟩ := c
  simp only at h
  subst h
  rfl

end ssytBounded

/-- Weakly increasing lists record multisets faithfully. -/
private theorem ofFn_eq_of_monotone {m : ℕ} {f g : Fin m → Fin d} (hf : Monotone f)
    (hg : Monotone g) (h : (List.ofFn f : Multiset (Fin d)) = (List.ofFn g : Multiset (Fin d))) :
    f = g :=
  List.ofFn_injective
    (List.Perm.eq_of_sortedLE (List.sortedLE_ofFn_iff.2 hf) (List.sortedLE_ofFn_iff.2 hg)
      (Multiset.coe_eq_coe.1 h))

/-- **One-row Schur polynomials are complete homogeneous polynomials:** `s_(m) = h_m`. -/
theorem schurPoly_one_row {R : Type*} [CommSemiring R] (m : ℕ) (x : Fin d → R) :
    schurPoly (rowDiagram m) x = MvPolynomial.aeval x (MvPolynomial.hsymm (Fin d) R m) := by
  have haeval : MvPolynomial.aeval x (MvPolynomial.hsymm (Fin d) R m) =
      ∑ s : Sym (Fin d) m, ((s : Multiset (Fin d)).map x).prod := by
    simp [MvPolynomial.hsymm, map_sum, map_multiset_prod, Multiset.map_map]
  rw [haeval, schurPoly]
  let F : ssytBounded (rowDiagram m) d → Sym (Fin d) m := fun T =>
    ⟨(List.ofFn T.rowEntries : Multiset (Fin d)), by simp⟩
  have hF : Function.Bijective F := by
    refine ⟨fun T T' h => ssytBounded.rowEntries_injective (ofFn_eq_of_monotone
      T.rowEntries_monotone T'.rowEntries_monotone (congrArg Subtype.val h)), fun s => ?_⟩
    set l := (s : Multiset (Fin d)).sort (· ≤ ·) with hl
    have hlen : l.length = m := by simp [l]
    have hmono : Monotone fun k : Fin m => l.get (k.cast hlen.symm) := by
      intro a b hab
      exact (List.sortedLE_iff_pairwise.2 (Multiset.pairwise_sort _ _)).monotone_get
        (Fin.le_def.2 (Fin.le_def.1 hab))
    refine ⟨ssytBounded.ofMonotone _ hmono, ?_⟩
    apply Sym.coe_injective
    change (List.ofFn (ssytBounded.ofMonotone _ hmono).rowEntries : Multiset (Fin d)) = s
    rw [ssytBounded.rowEntries_ofMonotone]
    have : List.ofFn (fun k : Fin m => l.get (k.cast hlen.symm)) = l :=
      List.ext_get (by simp [hlen]) fun n h1 h2 => by simp
    rw [this, hl, Multiset.sort_eq]
  refine Fintype.sum_bijective F hF _ _ fun T => ?_
  rw [ssytBounded.prod_label_eq_prod_rowEntries]
  change _ = ((List.ofFn T.rowEntries : Multiset (Fin d)).map x).prod
  rw [Multiset.map_coe, Multiset.prod_coe, List.map_ofFn, List.prod_ofFn]
  rfl

end OneRow

/-! ### Bender–Knuth involutions and symmetry -/

namespace BenderKnuth

variable {μ : YoungDiagram}

/-- A finite set of naturals closed downward is an initial segment. -/
theorem eq_range_card_of_downward {S : Finset ℕ} (h : ∀ x ∈ S, ∀ y < x, y ∈ S) :
    S = range #S := by
  refine eq_of_subset_of_card_le (fun x hx => mem_range.2 ?_) (card_range _).le
  have hsub : range (x + 1) ⊆ S := fun y hy => by
    rcases (Nat.lt_succ_iff.1 (mem_range.1 hy)).lt_or_eq with h' | rfl
    · exact h x hx y h'
    · exact hx
  have := card_le_card hsub
  rw [card_range] at this
  omega

/-- Number of cells in row `i` whose entry is below `v`. -/
def cntLt (T : SemistandardYoungTableau μ) (i v : ℕ) : ℕ :=
  #{j ∈ range (μ.rowLen i) | T i j < v}

theorem filter_lt_eq_range (T : SemistandardYoungTableau μ) (i v : ℕ) :
    {j ∈ range (μ.rowLen i) | T i j < v} = range (cntLt T i v) :=
  eq_range_card_of_downward fun x hx y hy => by
    simp only [mem_filter, mem_range] at hx ⊢
    exact ⟨hy.trans hx.1, (T.row_weak hy (μ.mem_iff_lt_rowLen.2 hx.1)).trans_lt hx.2⟩

theorem lt_iff_lt_cntLt (T : SemistandardYoungTableau μ) {i j : ℕ} (hj : j < μ.rowLen i)
    (v : ℕ) : T i j < v ↔ j < cntLt T i v := by
  have := congrArg (j ∈ ·) (filter_lt_eq_range T i v)
  simpa [hj] using this

theorem cntLt_le_rowLen (T : SemistandardYoungTableau μ) (i v : ℕ) :
    cntLt T i v ≤ μ.rowLen i :=
  (card_filter_le _ _).trans (card_range _).le

theorem cntLt_mono (T : SemistandardYoungTableau μ) (i : ℕ) {v w : ℕ} (h : v ≤ w) :
    cntLt T i v ≤ cntLt T i w :=
  card_le_card fun j hj => by
    simp only [mem_filter] at hj ⊢
    exact ⟨hj.1, by omega⟩

theorem card_row_eq (T : SemistandardYoungTableau μ) (i v : ℕ) :
    #{j ∈ range (μ.rowLen i) | T i j = v} = cntLt T i (v + 1) - cntLt T i v := by
  have : {j ∈ range (μ.rowLen i) | T i j = v} = Ico (cntLt T i v) (cntLt T i (v + 1)) := by
    ext j
    simp only [mem_filter, mem_range, mem_Ico]
    constructor
    · rintro ⟨hj, hv⟩
      have h1 := lt_iff_lt_cntLt T hj v
      have h2 := lt_iff_lt_cntLt T hj (v + 1)
      omega
    · rintro ⟨h1, h2⟩
      have hj : j < μ.rowLen i := h2.trans_le (cntLt_le_rowLen T i _)
      have h3 := lt_iff_lt_cntLt T hj v
      have h4 := lt_iff_lt_cntLt T hj (v + 1)
      exact ⟨hj, by omega⟩
  rw [this, Nat.card_Ico]

/-- Columns `j` in which row `i` holds `a` directly above an `a + 1` in row `i + 1`. -/
def pairedCols (T : SemistandardYoungTableau μ) (a i : ℕ) : Finset ℕ :=
  {j ∈ range (μ.rowLen (i + 1)) | T i j = a ∧ T (i + 1) j = a + 1}

/-- Number of paired `a`'s in row `i`. -/
def paired (T : SemistandardYoungTableau μ) (a i : ℕ) : ℕ := #(pairedCols T a i)

/-- Number of paired `(a + 1)`'s in row `i`. -/
def pairedAbove (T : SemistandardYoungTableau μ) (a : ℕ) : ℕ → ℕ
  | 0 => 0
  | i + 1 => paired T a i

/-- The column at which the Bender–Knuth move switches from `a` to `a + 1` in row `i`. -/
def threshold (T : SemistandardYoungTableau μ) (a i : ℕ) : ℕ :=
  cntLt T i a + paired T a i + cntLt T i (a + 2) - cntLt T i (a + 1) - pairedAbove T a i

theorem rowLen_succ_le (i : ℕ) : μ.rowLen (i + 1) ≤ μ.rowLen i :=
  μ.rowLen_anti _ _ (Nat.le_succ i)

theorem paired_le_a (T : SemistandardYoungTableau μ) (a i : ℕ) :
    paired T a i ≤ cntLt T i (a + 1) - cntLt T i a := by
  rw [← Nat.card_Ico]
  refine card_le_card fun j hj => ?_
  simp only [pairedCols, mem_filter, mem_range] at hj
  have hj' : j < μ.rowLen i := hj.1.trans_le (rowLen_succ_le i)
  have h1 := lt_iff_lt_cntLt T hj' a
  have h2 := lt_iff_lt_cntLt T hj' (a + 1)
  rw [mem_Ico]
  omega

theorem paired_le_b (T : SemistandardYoungTableau μ) (a i : ℕ) :
    paired T a i ≤ cntLt T (i + 1) (a + 2) - cntLt T (i + 1) (a + 1) := by
  rw [← Nat.card_Ico]
  refine card_le_card fun j hj => ?_
  simp only [pairedCols, mem_filter, mem_range] at hj
  have h1 := lt_iff_lt_cntLt T hj.1 (a + 1)
  have h2 := lt_iff_lt_cntLt T hj.1 (a + 2)
  rw [mem_Ico]
  omega

theorem pairedAbove_le (T : SemistandardYoungTableau μ) (a i : ℕ) :
    pairedAbove T a i ≤ cntLt T i (a + 2) - cntLt T i (a + 1) := by
  cases i with
  | zero => exact Nat.zero_le _
  | succ i => exact paired_le_b T a i

theorem le_threshold (T : SemistandardYoungTableau μ) (a i : ℕ) :
    cntLt T i a + paired T a i ≤ threshold T a i := by
  have := pairedAbove_le T a i
  have := cntLt_mono T i (show a + 1 ≤ a + 2 by omega)
  unfold threshold
  omega

theorem threshold_add_le (T : SemistandardYoungTableau μ) (a i : ℕ) :
    threshold T a i + pairedAbove T a i ≤ cntLt T i (a + 2) := by
  have := pairedAbove_le T a i
  have := paired_le_a T a i
  have := cntLt_mono T i (show a ≤ a + 1 by omega)
  have := cntLt_mono T i (show a + 1 ≤ a + 2 by omega)
  unfold threshold
  omega

/-- Paired `a`'s sit at the left end of the block of `a`'s. -/
theorem lt_of_paired_left (T : SemistandardYoungTableau μ) {a i j : ℕ}
    (hj : j < μ.rowLen (i + 1)) (ha : T i j = a) (hb : T (i + 1) j = a + 1) :
    j < cntLt T i a + paired T a i := by
  have hcj : (i + 1, j) ∈ μ := μ.mem_iff_lt_rowLen.2 hj
  have hcj' : (i, j) ∈ μ := μ.up_left_mem (Nat.le_succ i) le_rfl hcj
  have hL : cntLt T i a ≤ j := by
    have := lt_iff_lt_cntLt T (μ.mem_iff_lt_rowLen.1 hcj') a
    omega
  have hsub : Ico (cntLt T i a) (j + 1) ⊆ pairedCols T a i := by
    intro j' hj'
    rw [mem_Ico] at hj'
    have hj'1 : j' < μ.rowLen (i + 1) := by omega
    have hc1 : (i + 1, j') ∈ μ := μ.mem_iff_lt_rowLen.2 hj'1
    have hj'0 : j' < μ.rowLen i := hj'1.trans_le (rowLen_succ_le i)
    have h1 := lt_iff_lt_cntLt T hj'0 a
    have h2 := T.row_weak_of_le (Nat.lt_succ_iff.1 hj'.2) hcj'
    have h3 := T.row_weak_of_le (Nat.lt_succ_iff.1 hj'.2) hcj
    have h4 := T.col_strict (Nat.lt_add_one i) hc1
    simp only [pairedCols, mem_filter, mem_range]
    omega
  have := card_le_card hsub
  rw [Nat.card_Ico] at this
  unfold paired
  omega

/-- Paired `(a + 1)`'s sit at the right end of the block of `(a + 1)`'s. -/
theorem le_of_paired_right (T : SemistandardYoungTableau μ) {a i j : ℕ}
    (hj : j < μ.rowLen (i + 1)) (ha : T i j = a) (hb : T (i + 1) j = a + 1) :
    cntLt T (i + 1) (a + 2) ≤ j + paired T a i := by
  have hcj : (i + 1, j) ∈ μ := μ.mem_iff_lt_rowLen.2 hj
  have hsub : Ico j (cntLt T (i + 1) (a + 2)) ⊆ pairedCols T a i := by
    intro j' hj'
    rw [mem_Ico] at hj'
    have hj'1 : j' < μ.rowLen (i + 1) := hj'.2.trans_le (cntLt_le_rowLen T _ _)
    have hc1 : (i + 1, j') ∈ μ := μ.mem_iff_lt_rowLen.2 hj'1
    have hc0 : (i, j') ∈ μ := μ.up_left_mem (Nat.le_succ i) le_rfl hc1
    have h1 := lt_iff_lt_cntLt T hj'1 (a + 2)
    have h2 := T.row_weak_of_le hj'.1 hc1
    have h3 := T.row_weak_of_le hj'.1 hc0
    have h4 := T.col_strict (Nat.lt_add_one i) hc1
    simp only [pairedCols, mem_filter, mem_range]
    omega
  have := card_le_card hsub
  rw [Nat.card_Ico] at this
  unfold paired
  omega

/-- The two crux facts: a vertical pair `a` over `a + 1` is fixed by the Bender–Knuth move. -/
theorem pair_threshold (T : SemistandardYoungTableau μ) {a i j : ℕ}
    (hj : j < μ.rowLen (i + 1)) (ha : T i j = a) (hb : T (i + 1) j = a + 1) :
    j < threshold T a i ∧ threshold T a (i + 1) ≤ j := by
  have h1 := lt_of_paired_left T hj ha hb
  have h2 := le_of_paired_right T hj ha hb
  have h3 := le_threshold T a i
  have h4 := threshold_add_le T a (i + 1)
  simp only [pairedAbove] at h4
  omega

/-- The Bender–Knuth entry function. -/
def bkEntry (T : SemistandardYoungTableau μ) (a i j : ℕ) : ℕ :=
  if j < μ.rowLen i ∧ (T i j = a ∨ T i j = a + 1) then
    (if j < threshold T a i then a else a + 1)
  else T i j

theorem bkEntry_lt_succ (T : SemistandardYoungTableau μ) (a : ℕ) {i j : ℕ}
    (hc : (i + 1, j) ∈ μ) : bkEntry T a i j < bkEntry T a (i + 1) j := by
  have hj1 : j < μ.rowLen (i + 1) := μ.mem_iff_lt_rowLen.1 hc
  have hj0 : j < μ.rowLen i := hj1.trans_le (rowLen_succ_le i)
  have h := T.col_strict (Nat.lt_add_one i) hc
  unfold bkEntry
  by_cases hp : T i j = a ∧ T (i + 1) j = a + 1
  · have := pair_threshold T hj1 hp.1 hp.2
    split_ifs <;> omega
  · split_ifs <;> omega

/-- The Bender–Knuth involution exchanging the free `a`'s and `(a + 1)`'s in each row. -/
@[expose] def bk (T : SemistandardYoungTableau μ) (a : ℕ) : SemistandardYoungTableau μ where
  entry := bkEntry T a
  row_weak' := by
    intro i j1 j2 hj hc
    have hj2 : j2 < μ.rowLen i := μ.mem_iff_lt_rowLen.1 hc
    have h := T.row_weak hj hc
    unfold bkEntry
    split_ifs <;> omega
  col_strict' := by
    intro i1 i2 j hi hc
    induction i2, hi using Nat.le_induction with
    | base => exact bkEntry_lt_succ T a hc
    | succ i2 hle ih =>
      exact (ih (μ.up_left_mem (Nat.le_succ i2) le_rfl hc)).trans (bkEntry_lt_succ T a hc)
  zeros' := by
    intro i j hc
    have hj : ¬ j < μ.rowLen i := fun h => hc (μ.mem_iff_lt_rowLen.2 h)
    unfold bkEntry
    rw [ite_eq_right (fun h => hj h.1)]
    exact T.zeros hc

theorem bk_apply (T : SemistandardYoungTableau μ) (a i j : ℕ) :
    bk T a i j = bkEntry T a i j := rfl

theorem cntLt_bk_a (T : SemistandardYoungTableau μ) (a i : ℕ) :
    cntLt (bk T a) i a = cntLt T i a := by
  unfold cntLt
  congr 1
  refine filter_congr fun j hj => ?_
  rw [bk_apply]
  unfold bkEntry
  split_ifs <;> omega

theorem cntLt_bk_a2 (T : SemistandardYoungTableau μ) (a i : ℕ) :
    cntLt (bk T a) i (a + 2) = cntLt T i (a + 2) := by
  unfold cntLt
  congr 1
  refine filter_congr fun j hj => ?_
  rw [bk_apply]
  unfold bkEntry
  split_ifs <;> omega

theorem cntLt_bk_a1 (T : SemistandardYoungTableau μ) (a i : ℕ) :
    cntLt (bk T a) i (a + 1) = threshold T a i := by
  have ht := threshold_add_le T a i
  have hN := cntLt_le_rowLen T i (a + 2)
  have hL := le_threshold T a i
  have hrange : {j ∈ range (μ.rowLen i) | bk T a i j < a + 1} = range (threshold T a i) := by
    ext j
    simp only [mem_filter, mem_range]
    rw [bk_apply]
    by_cases hj : j < μ.rowLen i
    · have h1 := lt_iff_lt_cntLt T hj a
      have h2 := lt_iff_lt_cntLt T hj (a + 2)
      unfold bkEntry
      split_ifs <;> omega
    · omega
  unfold cntLt
  rw [hrange, card_range]

theorem pairedCols_bk (T : SemistandardYoungTableau μ) (a i : ℕ) :
    pairedCols (bk T a) a i = pairedCols T a i := by
  unfold pairedCols
  refine filter_congr fun j hj => ?_
  rw [mem_range] at hj
  have hc : (i + 1, j) ∈ μ := μ.mem_iff_lt_rowLen.2 hj
  have hj0 : j < μ.rowLen i := hj.trans_le (rowLen_succ_le i)
  have h := T.col_strict (Nat.lt_add_one i) hc
  rw [bk_apply, bk_apply]
  unfold bkEntry
  by_cases hp : T i j = a ∧ T (i + 1) j = a + 1
  · have := pair_threshold T hj hp.1 hp.2
    split_ifs <;> omega
  · split_ifs <;> omega

theorem paired_bk (T : SemistandardYoungTableau μ) (a i : ℕ) :
    paired (bk T a) a i = paired T a i := by
  unfold paired
  rw [pairedCols_bk]

theorem pairedAbove_bk (T : SemistandardYoungTableau μ) (a i : ℕ) :
    pairedAbove (bk T a) a i = pairedAbove T a i := by
  cases i with
  | zero => rfl
  | succ i => exact paired_bk T a i

theorem threshold_bk (T : SemistandardYoungTableau μ) (a i : ℕ) :
    threshold (bk T a) a i = cntLt T i (a + 1) := by
  have h1 := pairedAbove_le T a i
  have h2 := paired_le_a T a i
  have h3 := cntLt_mono T i (show a ≤ a + 1 by omega)
  have h4 := cntLt_mono T i (show a + 1 ≤ a + 2 by omega)
  have h5 := threshold_add_le T a i
  have h6 := le_threshold T a i
  rw [threshold, cntLt_bk_a, cntLt_bk_a1, cntLt_bk_a2, paired_bk, pairedAbove_bk]
  unfold threshold at h5 h6 ⊢
  omega

theorem bk_bk (T : SemistandardYoungTableau μ) (a : ℕ) : bk (bk T a) a = T := by
  ext i j
  rw [bk_apply]
  unfold bkEntry
  rw [threshold_bk, bk_apply]
  by_cases hj : j < μ.rowLen i
  · have h1 := lt_iff_lt_cntLt T hj a
    have h2 := lt_iff_lt_cntLt T hj (a + 1)
    unfold bkEntry
    split_ifs <;> omega
  · unfold bkEntry
    simp [hj]

/-- Number of cells of `T` with entry `v`. -/
def content (T : SemistandardYoungTableau μ) (v : ℕ) : ℕ :=
  #{c ∈ μ.cells | T c.1 c.2 = v}

theorem content_eq_sum_rows (T : SemistandardYoungTableau μ) (v : ℕ) :
    content T v = ∑ i ∈ range (μ.colLen 0), #{j ∈ range (μ.rowLen i) | T i j = v} := by
  unfold content
  rw [card_eq_sum_card_fiberwise (f := Prod.fst) (t := range (μ.colLen 0))]
  · refine sum_congr rfl fun i _ => ?_
    refine card_nbij' (fun c => c.2) (fun j => (i, j)) ?_ ?_ ?_ ?_
    · intro c hc
      rw [mem_coe, mem_filter, mem_filter, YoungDiagram.mem_cells] at hc
      obtain ⟨⟨hc, hv⟩, rfl⟩ := hc
      rw [mem_coe, mem_filter, mem_range]
      exact ⟨μ.mem_iff_lt_rowLen.1 hc, hv⟩
    · intro j hj
      rw [mem_coe, mem_filter, mem_range] at hj
      rw [mem_coe, mem_filter, mem_filter, YoungDiagram.mem_cells]
      exact ⟨⟨μ.mem_iff_lt_rowLen.2 hj.1, hj.2⟩, rfl⟩
    · intro c hc
      rw [mem_coe, mem_filter] at hc
      obtain ⟨-, rfl⟩ := hc
      rfl
    · intro j _
      rfl
  · intro c hc
    rw [mem_coe, mem_filter, YoungDiagram.mem_cells] at hc
    have h1 := μ.mem_iff_lt_colLen.1 hc.1
    have h2 := μ.colLen_anti 0 c.2 (Nat.zero_le _)
    rw [mem_coe, mem_range]
    omega

theorem rowLen_colLen_zero : μ.rowLen (μ.colLen 0) = 0 := by
  by_contra h
  have := μ.mem_iff_lt_colLen.1 (μ.mem_iff_lt_rowLen.2 (Nat.pos_of_ne_zero h))
  exact lt_irrefl _ this

theorem sum_pairedAbove (T : SemistandardYoungTableau μ) (a : ℕ) :
    ∑ i ∈ range (μ.colLen 0), pairedAbove T a i = ∑ i ∈ range (μ.colLen 0), paired T a i := by
  rcases h : μ.colLen 0 with _ | R
  · simp
  · rw [sum_range_succ', sum_range_succ]
    have hR : paired T a R = 0 := by
      unfold paired pairedCols
      have : μ.rowLen (R + 1) = 0 := h ▸ rowLen_colLen_zero
      simp [this]
    simp [pairedAbove, hR]

theorem content_bk_a (T : SemistandardYoungTableau μ) (a : ℕ) :
    content (bk T a) a = content T (a + 1) := by
  rw [content_eq_sum_rows, content_eq_sum_rows]
  simp_rw [card_row_eq, cntLt_bk_a1, cntLt_bk_a]
  rw [show a + 1 + 1 = a + 2 from rfl]
  have key : ∀ i, (threshold T a i - cntLt T i a) + pairedAbove T a i =
      (cntLt T i (a + 2) - cntLt T i (a + 1)) + paired T a i := by
    intro i
    have h1 := pairedAbove_le T a i
    have h2 := paired_le_a T a i
    have h3 := cntLt_mono T i (show a ≤ a + 1 by omega)
    have h4 := cntLt_mono T i (show a + 1 ≤ a + 2 by omega)
    unfold threshold
    omega
  have hsum := congrArg (fun f => ∑ i ∈ range (μ.colLen 0), f i) (funext key)
  simp only [sum_add_distrib, sum_pairedAbove] at hsum
  omega

theorem content_bk_a1 (T : SemistandardYoungTableau μ) (a : ℕ) :
    content (bk T a) (a + 1) = content T a := by
  have := content_bk_a (bk T a) a
  rw [bk_bk] at this
  exact this.symm

theorem content_bk_of_ne (T : SemistandardYoungTableau μ) {a v : ℕ} (h1 : v ≠ a)
    (h2 : v ≠ a + 1) : content (bk T a) v = content T v := by
  unfold content
  congr 1
  refine filter_congr fun c hc => ?_
  rw [bk_apply]
  unfold bkEntry
  split_ifs <;> omega

end BenderKnuth

section Symmetric

variable {R : Type*} [CommSemiring R] {d : ℕ} {μ : YoungDiagram}

namespace ssytBounded

/-- Number of cells of a bounded tableau carrying label `v`. -/
def labelCount (T : ssytBounded μ d) (v : Fin d) : ℕ := #{c | T.label c = v}

theorem labelCount_eq_content (T : ssytBounded μ d) (v : Fin d) :
    T.labelCount v = BenderKnuth.content T.val v := by
  unfold labelCount BenderKnuth.content
  refine card_bij (fun c _ => c.val) (fun c hc => ?_) (fun c _ c' _ h => Subtype.ext h)
    fun c hc => ?_
  · rw [mem_filter] at hc ⊢
    exact ⟨c.property, congrArg Fin.val hc.2⟩
  · rw [mem_filter] at hc
    refine ⟨⟨c, hc.1⟩, ?_, rfl⟩
    rw [mem_filter]
    exact ⟨mem_univ _, Fin.ext hc.2⟩

theorem prod_label_eq_prod_pow (x : Fin d → R) (T : ssytBounded μ d) :
    ∏ c : μ.cells, x (T.label c) = ∏ v, x v ^ T.labelCount v := by
  rw [← prod_fiberwise' univ T.label x]
  exact prod_congr rfl fun v _ => prod_const _

/-- The Bender–Knuth involution on tableaux bounded by `d`, for labels `a` and `a + 1`. -/
def bk (a : ℕ) (ha : a + 1 < d) (T : ssytBounded μ d) : ssytBounded μ d :=
  ⟨BenderKnuth.bk T.val a, fun c hc => by
    rw [BenderKnuth.bk_apply]
    unfold BenderKnuth.bkEntry
    have := T.property c hc
    split_ifs <;> omega⟩

theorem bk_involutive (a : ℕ) (ha : a + 1 < d) :
    Function.Involutive (bk (μ := μ) a ha) :=
  fun T => Subtype.ext (BenderKnuth.bk_bk T.val a)

end ssytBounded

/-- Swapping two adjacent variables leaves the Schur polynomial unchanged. -/
theorem schurPoly_swap_succ (μ : YoungDiagram) (x : Fin d → R) (k : Fin d)
    (hk : k.val + 1 < d) :
    schurPoly μ (x ∘ Equiv.swap k ⟨k.val + 1, hk⟩) = schurPoly μ x := by
  set σ := Equiv.swap k ⟨k.val + 1, hk⟩ with hσ
  let e := (ssytBounded.bk_involutive (μ := μ) k.val hk).toPerm
  unfold schurPoly
  rw [← Equiv.sum_comp e]
  refine sum_congr rfl fun T _ => ?_
  rw [ssytBounded.prod_label_eq_prod_pow, ssytBounded.prod_label_eq_prod_pow,
    ← Equiv.prod_comp σ]
  refine prod_congr rfl fun v _ => ?_
  simp only [Function.comp_apply]
  congr 1
  · rw [hσ, Equiv.swap_apply_self]
  rw [ssytBounded.labelCount_eq_content, ssytBounded.labelCount_eq_content]
  change BenderKnuth.content (BenderKnuth.bk T.val k.val) (σ v).val = _
  by_cases h1 : v = k
  · subst h1
    rw [hσ, Equiv.swap_apply_left]
    exact BenderKnuth.content_bk_a1 T.val _
  · by_cases h2 : v = ⟨k.val + 1, hk⟩
    · subst h2
      rw [hσ, Equiv.swap_apply_right]
      exact BenderKnuth.content_bk_a T.val _
    · rw [hσ, Equiv.swap_apply_of_ne_of_ne h1 h2]
      exact BenderKnuth.content_bk_of_ne T.val (fun h => h1 (Fin.ext h))
        fun h => h2 (Fin.ext h)

/-- **Symmetry of Schur polynomials**, via Bender–Knuth involutions. -/
theorem schurPoly_symmetric (μ : YoungDiagram) (x : Fin d → R) (σ : Equiv.Perm (Fin d)) :
    schurPoly μ (x ∘ σ) = schurPoly μ x := by
  cases d with
  | zero => rw [Subsingleton.elim σ 1]; rfl
  | succ n =>
    have hσ : σ ∈ Submonoid.closure
        (Set.range fun i : Fin n => Equiv.swap i.castSucc i.succ) := by
      rw [Equiv.Perm.mclosure_swap_castSucc_succ]
      exact Submonoid.mem_top σ
    refine Submonoid.closure_induction
      (motive := fun (σ : Equiv.Perm (Fin (n + 1))) _ =>
        ∀ x : Fin (n + 1) → R, schurPoly μ (x ∘ σ) = schurPoly μ x)
      ?_ (fun _ => rfl) ?_ hσ x
    · rintro σ ⟨i, rfl⟩ x
      have hi : (i.castSucc : Fin (n + 1)).val + 1 < n + 1 := by simp
      have : i.succ = ⟨(i.castSucc : Fin (n + 1)).val + 1, hi⟩ := Fin.ext (by simp)
      simp only [this]
      exact schurPoly_swap_succ μ x _ hi
    · intro σ τ _ _ hσ hτ x
      rw [Equiv.Perm.coe_mul, ← Function.comp_assoc, hτ (x ∘ σ), hσ]

end Symmetric

section Real

variable {d : ℕ}

theorem schurPoly_nonneg (μ : YoungDiagram) {x : Fin d → ℝ} (hx : ∀ i, 0 ≤ x i) :
    0 ≤ schurPoly μ x :=
  sum_nonneg fun _ _ => prod_nonneg fun _ _ => hx _

theorem schurPoly_mono (μ : YoungDiagram) {x y : Fin d → ℝ} (hx : ∀ i, 0 ≤ x i)
    (hxy : ∀ i, x i ≤ y i) : schurPoly μ x ≤ schurPoly μ y :=
  sum_le_sum fun _ _ => prod_le_prod₀ (fun _ _ => hx _) (fun _ _ => hxy _)

theorem schurPoly_pos (μ : YoungDiagram) (hd : μ.colLen 0 ≤ d) {x : Fin d → ℝ}
    (hx : ∀ i, 0 < x i) : 0 < schurPoly μ x :=
  sum_pos' (fun _ _ => prod_nonneg fun _ _ => (hx _).le)
    ⟨ssytBounded.highestWeight hd, mem_univ _, prod_pos fun _ _ => hx _⟩

theorem schurPoly_one_pos (μ : YoungDiagram) (hd : μ.colLen 0 ≤ d) :
    0 < schurPoly μ (1 : Fin d → ℝ) :=
  schurPoly_pos μ hd fun _ => one_pos

/-- In a semistandard tableau of shape `μ`, each label occurs at most `μ.rowLen 0` times,
since a column contains each label at most once. -/
theorem ssytBounded.card_label_eq_le {μ : YoungDiagram} (T : ssytBounded μ d) (j : Fin d) :
    #{c | T.label c = j} ≤ μ.rowLen 0 := by
  classical
  rw [← card_range (μ.rowLen 0)]
  refine card_le_card_of_injOn (fun c : μ.cells => c.val.2) (fun c _ => ?_) ?_
  · have hc : c.val ∈ μ := (μ.mem_cells _).1 c.property
    have h1 : c.val.2 < μ.rowLen c.val.1 := μ.mem_iff_lt_rowLen.1 hc
    exact mem_coe.2 (mem_range.2 (h1.trans_le (μ.rowLen_anti 0 c.val.1 (Nat.zero_le _))))
  · intro c hc c' hc' hcol
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hc hc'
    have hlab : T.val c.val.1 c.val.2 = T.val c'.val.1 c'.val.2 := by
      have := congrArg Fin.val (hc.trans hc'.symm)
      simpa [ssytBounded.label] using this
    simp only at hcol
    have hmem : c.val ∈ μ := (μ.mem_cells _).1 c.property
    have hmem' : c'.val ∈ μ := (μ.mem_cells _).1 c'.property
    have hrow : c.val.1 = c'.val.1 := by
      rcases lt_trichotomy c.val.1 c'.val.1 with h | h | h
      · have := T.val.col_strict h (j := c.val.2) (by rw [hcol]; exact hmem')
        rw [hcol] at this hlab
        omega
      · exact h
      · have := T.val.col_strict h (j := c'.val.2) (by rw [← hcol]; exact hmem)
        rw [hcol] at hlab
        omega
    exact Subtype.ext (Prod.ext hrow hcol)

/-- **SSYT truncation.** Truncating the variables at level `M₁` loses at most
a factor `(x_j / M₁)^{μ_1}` for each variable exceeding `M₁`. -/
theorem schurPoly_le_truncate (μ : YoungDiagram) {x : Fin d → ℝ} (hx : ∀ j, 0 ≤ x j)
    {M₁ : ℝ} (hM : 0 < M₁) :
    schurPoly μ x ≤ schurPoly μ (fun j => min (x j) M₁) *
      ∏ j : Fin d, if M₁ < x j then (x j / M₁) ^ (μ.rowLen 0) else 1 := by
  classical
  set r : Fin d → ℝ := fun j => if M₁ < x j then x j / M₁ else 1 with hr
  have hr1 : ∀ j, 1 ≤ r j := by
    intro j
    simp only [hr]
    split_ifs with h
    · rw [le_div_iff₀ hM, one_mul]; exact h.le
    · exact le_rfl
  have hxr : ∀ j, x j = min (x j) M₁ * r j := by
    intro j
    simp only [hr]
    split_ifs with h
    · rw [min_eq_right h.le, mul_div_cancel₀ _ hM.ne']
    · rw [min_eq_left (not_lt.1 h), mul_one]
  have hR : (∏ j : Fin d, if M₁ < x j then (x j / M₁) ^ (μ.rowLen 0) else 1) =
      ∏ j, r j ^ μ.rowLen 0 := by
    refine prod_congr rfl fun j _ => ?_
    simp only [hr]
    split_ifs <;> simp
  rw [hR, schurPoly, schurPoly, sum_mul]
  refine sum_le_sum fun T _ => ?_
  calc ∏ c : μ.cells, x (T.label c)
      = (∏ c : μ.cells, min (x (T.label c)) M₁) * ∏ c : μ.cells, r (T.label c) := by
        rw [← prod_mul_distrib]
        exact prod_congr rfl fun c _ => hxr _
    _ ≤ (∏ c : μ.cells, min (x (T.label c)) M₁) * ∏ j, r j ^ μ.rowLen 0 := by
        refine mul_le_mul_of_nonneg_left ?_
          (prod_nonneg fun c _ => le_min (hx _) hM.le)
        rw [← prod_fiberwise' univ T.label r]
        refine prod_le_prod₀ (fun j _ => prod_nonneg fun _ _ => zero_le_one.trans (hr1 j))
          fun j _ => ?_
        rw [prod_const]
        exact pow_le_pow_right₀ (hr1 j) (T.card_label_eq_le j)

/-! ### Complete homogeneous symmetric polynomials -/

theorem aeval_hsymm_eq_sum (x : Fin d → ℝ) (m : ℕ) :
    MvPolynomial.aeval x (MvPolynomial.hsymm (Fin d) ℝ m) =
      ∑ s : Sym (Fin d) m, ((s : Multiset (Fin d)).map x).prod := by
  simp [MvPolynomial.hsymm, map_sum, map_multiset_prod, Multiset.map_map]

/-- A multiset product of real numbers is the product of powers of multiplicities. -/
theorem multiset_prod_map_eq_prod_pow_count (s : Multiset (Fin d)) (y : Fin d → ℝ) :
    (s.map y).prod = ∏ j, y j ^ s.count j := by
  rw [prod_multiset_map_count]
  refine prod_subset (subset_univ _) fun j _ hj => ?_
  rw [Multiset.count_eq_zero_of_notMem (by simpa using hj), pow_zero]

theorem sum_sym_prod_le_prod_inv {y : Fin d → ℝ} (hy0 : ∀ j, 0 ≤ y j) (hy1 : ∀ j, y j < 1)
    (m : ℕ) : ∑ s : Sym (Fin d) m, ((s : Multiset (Fin d)).map y).prod ≤
      ∏ j, (1 - y j)⁻¹ := by
  classical
  -- Encode a multiset by its multiplicity vector.
  let φ : Sym (Fin d) m → (Fin d → ℕ) := fun s j => (s : Multiset (Fin d)).count j
  have hφ : Function.Injective φ := by
    intro s s' h
    apply Sym.coe_injective
    ext j
    exact congrFun h j
  have hmem : ∀ s : Sym (Fin d) m, φ s ∈ Fintype.piFinset fun _ => range (m + 1) := by
    intro s
    simp only [Fintype.mem_piFinset, mem_range, φ]
    intro j
    have := Multiset.count_le_card j (s : Multiset (Fin d))
    rw [Sym.card_coe] at this
    omega
  calc ∑ s : Sym (Fin d) m, ((s : Multiset (Fin d)).map y).prod
      = ∑ v ∈ univ.image φ, ∏ j, y j ^ v j := by
        rw [sum_image fun a _ b _ h => hφ h]
        exact sum_congr rfl fun s _ => multiset_prod_map_eq_prod_pow_count _ _
    _ ≤ ∑ v ∈ Fintype.piFinset (fun _ : Fin d => range (m + 1)), ∏ j, y j ^ v j := by
        refine sum_le_sum_of_subset_of_nonneg ?_ fun v _ _ => prod_nonneg fun j _ =>
          pow_nonneg (hy0 j) _
        intro v hv
        obtain ⟨s, -, rfl⟩ := mem_image.1 hv
        exact hmem s
    _ = ∏ j, ∑ k ∈ range (m + 1), y j ^ k := (prod_univ_sum _ _).symm
    _ ≤ ∏ j, (1 - y j)⁻¹ := by
        refine prod_le_prod₀ (fun j _ => sum_nonneg fun k _ => pow_nonneg (hy0 j) _)
          fun j _ => ?_
        have h1 : 0 < 1 - y j := sub_pos.2 (hy1 j)
        rw [← one_div, le_div_iff₀ h1, geom_sum_mul_neg]
        linarith [pow_nonneg (hy0 j) (m + 1)]

/-- **Generating-function bound for `h_m`.** If `0 ≤ x_j` and `t x_j < 1`, then
`h_m(x) ≤ t^{-m} ∏_j (1 - t x_j)⁻¹`. -/
theorem hsymm_le_prod_inv {x : Fin d → ℝ} (hx : ∀ j, 0 ≤ x j) {t : ℝ} (ht : 0 < t)
    (htx : ∀ j, t * x j < 1) (m : ℕ) :
    MvPolynomial.aeval x (MvPolynomial.hsymm (Fin d) ℝ m) ≤
      t⁻¹ ^ m * ∏ j : Fin d, (1 - t * x j)⁻¹ := by
  rw [aeval_hsymm_eq_sum]
  have key := sum_sym_prod_le_prod_inv (y := fun j => t * x j)
    (fun j => mul_nonneg ht.le (hx j)) htx m
  have hscale : ∀ s : Sym (Fin d) m, ((s : Multiset (Fin d)).map fun j => t * x j).prod =
      t ^ m * ((s : Multiset (Fin d)).map x).prod := by
    intro s
    rw [Multiset.prod_map_mul, Multiset.map_const', Multiset.prod_replicate, Sym.card_coe]
  simp_rw [hscale, ← mul_sum] at key
  rw [inv_pow, ← div_eq_inv_mul, le_div_iff₀ (pow_pos ht m), mul_comm]
  exact key

end Real

end Lieb
