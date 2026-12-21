/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Ring

/-! # Finite kernels for the four-step path lemma

Every vertex has mass `w`. Integrating a kernel with respect to
that mass allows multiple edges with no integrality constraint on their weights.
-/

@[expose] public section
noncomputable section
open Finset
namespace Chowla.Paths

variable {α : Type*} {w : ℝ} {s t : Finset α} {f g : α → ℝ}

/-- Sum over the finite set with constant weight `w`. -/
def avg (w : ℝ) (s : Finset α) (f : α → ℝ) : ℝ := w * ∑ x ∈ s, f x

/-- Weighted cardinality for constant point mass `w`. -/
def mass (w : ℝ) (s : Finset α) : ℝ := w * (s.card : ℝ)

theorem avg_congr (h : ∀ x ∈ s, f x = g x) : avg w s f = avg w s g := by
  rw [avg, avg, sum_congr rfl h]

theorem avg_le (hw : 0 ≤ w) (h : ∀ x ∈ s, f x ≤ g x) :
    avg w s f ≤ avg w s g := mul_le_mul_of_nonneg_left (sum_le_sum h) hw

theorem avg_nonneg (hw : 0 ≤ w) (h : ∀ x ∈ s, 0 ≤ f x) :
    0 ≤ avg w s f := mul_nonneg hw (sum_nonneg h)

theorem avg_mono (hw : 0 ≤ w) (hst : s ⊆ t) (hf : ∀ x ∈ t, 0 ≤ f x) :
    avg w s f ≤ avg w t f :=
  mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg hst fun i hi _ => hf i hi) hw

@[simp] theorem avg_const (w : ℝ) (s : Finset α) (a : ℝ) :
    avg w s (fun _ => a) = mass w s * a := by
  simp [avg, mass, mul_assoc]

@[simp] theorem avg_empty (w : ℝ) (f : α → ℝ) : avg w ∅ f = 0 := by simp [avg]

theorem avg_add (w : ℝ) (s : Finset α) (f g : α → ℝ) :
    avg w s (fun x => f x + g x) = avg w s f + avg w s g := by
  simp only [avg, sum_add_distrib, mul_add]

theorem avg_sub (w : ℝ) (s : Finset α) (f g : α → ℝ) :
    avg w s (fun x => f x - g x) = avg w s f - avg w s g := by
  simp only [avg, sum_sub_distrib, mul_sub]

theorem avg_mul (w : ℝ) (s : Finset α) (f : α → ℝ) (a : ℝ) :
    avg w s (fun x => f x * a) = avg w s f * a := by
  rw [avg, avg, ← sum_mul, mul_assoc]

theorem mul_avg (w : ℝ) (s : Finset α) (a : ℝ) (f : α → ℝ) :
    avg w s (fun x => a * f x) = a * avg w s f := by
  rw [avg, avg, ← Finset.mul_sum, mul_left_comm]

theorem avg_comm {β : Type*} (w : ℝ) (s : Finset α) (t : Finset β) (f : α → β → ℝ) :
    avg w s (fun x => avg w t (f x)) = avg w t (fun y => avg w s (fun x => f x y)) := by
  simp only [avg, ← Finset.mul_sum]
  rw [sum_comm]

theorem avg_sum {β : Type*} (w : ℝ) (s : Finset α) (t : Finset β) (f : α → β → ℝ) :
    avg w s (fun x => ∑ i ∈ t, f x i) = ∑ i ∈ t, avg w s (fun x => f x i) := by
  rw [avg, sum_comm, Finset.mul_sum]; rfl

theorem avg_cauchy {r : α → ℝ} (hf : ∀ x ∈ s, 0 ≤ f x) (hg : ∀ x ∈ s, 0 ≤ g x)
    (h : ∀ x ∈ s, r x ^ 2 ≤ f x * g x) :
    avg w s r ^ 2 ≤ avg w s f * avg w s g := by
  unfold avg
  rw [mul_pow, mul_mul_mul_comm w _ w, ← sq]
  exact mul_le_mul_of_nonneg_left (sum_sq_le_sum_mul_sum_of_sq_le_mul s hf hg h) (sq_nonneg _)

theorem avg_sq_le (w : ℝ) (s : Finset α) (f : α → ℝ) :
    avg w s f ^ 2 ≤ mass w s * avg w s (fun x => f x ^ 2) := by
  simpa using (avg_cauchy (w := w) (s := s) (f := fun _ => 1) (g := fun x => f x ^ 2)
    (r := f) (fun _ _ => zero_le_one) (fun _ _ => sq_nonneg _) (fun _ _ => by simp))

theorem avg_exists_pos (hw : 0 ≤ w) (h : 0 < avg w s f) : ∃ x ∈ s, 0 < f x := by
  by_contra! hn
  have := avg_le (g := fun _ => 0) hw hn
  simp only [avg_const, mul_zero] at this
  exact h.not_ge this

theorem avg_le_mass (hw : 0 ≤ w) (h : ∀ x ∈ s, f x ≤ 1) :
    avg w s f ≤ mass w s := by
  simpa using (avg_le (g := fun _ => 1) hw h)

theorem mass_nonneg (hw : 0 ≤ w) (s : Finset α) : 0 ≤ mass w s :=
  mul_nonneg hw (Nat.cast_nonneg _)

theorem mass_mono (hw : 0 ≤ w) (hst : s ⊆ t) : mass w s ≤ mass w t :=
  mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card hst)) hw

section DecEq

variable [DecidableEq α]

theorem avg_insert {x : α} (hx : x ∉ s) (w : ℝ) (f : α → ℝ) :
    avg w (insert x s) f = w * f x + avg w s f := by
  rw [avg, avg, sum_insert hx, mul_add]

theorem mass_insert {x : α} (hx : x ∉ s) (w : ℝ) :
    mass w (insert x s) = w + mass w s := by
  simp only [mass, card_insert_of_notMem hx, Nat.cast_add, Nat.cast_one]
  ring

theorem avg_sdiff (hst : s ⊆ t) (w : ℝ) (f : α → ℝ) :
    avg w (t \ s) f + avg w s f = avg w t f := by
  unfold avg; rw [← mul_add, sum_sdiff hst]

theorem mass_sdiff (hst : s ⊆ t) (w : ℝ) :
    mass w (t \ s) + mass w s = mass w t := by
  simpa using avg_sdiff hst w (fun _ => 1)

omit [DecidableEq α] in
theorem avg_filter {p : α → Prop} [DecidablePred p] (w : ℝ) (s : Finset α) (f : α → ℝ) :
    avg w (s.filter p) f = avg w s (fun i => if p i then f i else 0) := by
  rw [avg, avg, sum_filter]

end DecEq

variable {T T' : α → α → ℝ}

/-- Weighted row degree. -/
def deg (w : ℝ) (T : α → α → ℝ) (x : α) (s : Finset α) : ℝ := avg w s (T x)

/-- Normalized directed edge count. -/
def edges (w : ℝ) (T : α → α → ℝ) (s t : Finset α) : ℝ :=
  avg w s (fun x => deg w T x t)

theorem edges_swap (sym : ∀ x y, T x y = T y x) (w : ℝ) (s t : Finset α) :
    edges w T s t = edges w T t s := by
  unfold edges deg
  rw [avg_comm w s t T]
  exact avg_congr fun y _ => avg_congr fun x _ => sym x y

theorem edges_le (hw : 0 ≤ w) (hle : ∀ x ∈ s, ∀ y ∈ t, T x y ≤ T' x y) :
    edges w T s t ≤ edges w T' s t :=
  avg_le hw (fun x hx => avg_le hw (hle x hx))

variable [Fintype α]

/-- Kernel of a finite, symmetric, substochastic walk. -/
structure Bounds (w : ℝ) (T : α → α → ℝ) : Prop where
  hw : 0 ≤ w
  nonneg : ∀ x y, 0 ≤ T x y
  symm : ∀ x y, T x y = T y x
  row : ∀ x, deg w T x univ ≤ 1

theorem Bounds.deg_nn (h : Bounds w T) (x : α) (s : Finset α) : 0 ≤ deg w T x s :=
  avg_nonneg h.hw fun _ _ => h.nonneg _ _

theorem Bounds.deg_mono (h : Bounds w T) (x : α) (hst : s ⊆ t) :
    deg w T x s ≤ deg w T x t := avg_mono h.hw hst fun _ _ => h.nonneg _ _

theorem Bounds.deg_le (h : Bounds w T) (x : α) (s : Finset α) : deg w T x s ≤ 1 :=
  (h.deg_mono x (subset_univ s)).trans (h.row x)

theorem Bounds.edges_nn (h : Bounds w T) (s t : Finset α) : 0 ≤ edges w T s t :=
  avg_nonneg h.hw fun x _ => h.deg_nn x t

theorem Bounds.edges_mass (h : Bounds w T) (s t : Finset α) : edges w T s t ≤ mass w s :=
  avg_le_mass h.hw fun x _ => h.deg_le x t

theorem Bounds.edges_mono (h : Bounds w T) {s' t' : Finset α} (hs : s ⊆ s') (ht : t ⊆ t') :
    edges w T s t ≤ edges w T s' t' :=
  (avg_le h.hw (fun x _ => h.deg_mono x ht)).trans
    (avg_mono h.hw hs fun x _ => h.deg_nn x t')

/-- Application of a finite kernel. -/
def step (w : ℝ) (T : α → α → ℝ) (f : α → ℝ) (x : α) : ℝ :=
  avg w univ (fun y => T x y * f y)

/-- Kernel of the two-step walk. -/
def two (w : ℝ) (T : α → α → ℝ) (x y : α) : ℝ :=
  avg w univ (fun z => T x z * T y z)

/-- Four-step mass, split at its middle vertex. -/
def quad (w : ℝ) (T : α → α → ℝ) (s t : Finset α) : ℝ :=
  avg w univ (fun x => deg w (two w T) x s * deg w (two w T) x t)

theorem two_symm (w : ℝ) (T : α → α → ℝ) (x y : α) :
    two w T x y = two w T y x := avg_congr fun _ _ => mul_comm _ _

theorem deg_two (h : Bounds w T) (x : α) (s : Finset α) :
    deg w (two w T) x s = step w T (fun z => deg w T z s) x := by
  unfold deg two step
  rw [avg_comm w s univ (fun y z => T x z * T y z)]
  exact avg_congr fun z _ => (avg_congr fun y _ =>
    congrArg (T x z * ·) (h.symm y z)).trans (mul_avg _ _ _ _)

theorem Bounds.two (h : Bounds w T) : Bounds w (two w T) where
  hw := h.hw
  symm := two_symm _ _
  nonneg x y := avg_nonneg h.hw fun z _ => mul_nonneg (h.nonneg x z) (h.nonneg y z)
  row x := by
    rw [deg_two h]
    refine le_trans ?_ (h.row x)
    exact avg_le h.hw fun z _ => mul_le_of_le_one_right (h.nonneg x z) (h.row z)

theorem step_sum (h : Bounds w T) (f : α → ℝ) :
    avg w univ (step w T f) = avg w univ (fun x => deg w T x univ * f x) := by
  unfold step deg
  rw [avg_comm w univ univ (fun x y => T x y * f y)]
  exact avg_congr fun y _ => (avg_congr fun x _ =>
    congrArg (· * f y) (h.symm x y)).trans (avg_mul _ _ _ _)

end Chowla.Paths
