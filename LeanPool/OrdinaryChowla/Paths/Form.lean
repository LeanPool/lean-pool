/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Paths.Kernel

/-! # Finite bilinear forms and weighted eigenframes -/

@[expose] public section
noncomputable section
open Finset
namespace Chowla.Paths

variable {α : Type*} {w : ℝ} {s t : Finset α} {f g : α → ℝ}

/-- Weighted inner product of real functions on the finite set `s`. -/
def dot (w : ℝ) (s : Finset α) (f g : α → ℝ) : ℝ :=
  avg w s (fun x => f x * g x)

/-- Bilinear form of the kernel restricted to the two finite sets. -/
def form (w : ℝ) (T : α → α → ℝ) (s t : Finset α) (f g : α → ℝ) : ℝ :=
  avg w s (fun x => avg w t (fun y => T x y * (f x * g y)))

/-- Total weighted kernel mass on the product of the two sets. -/
def total (w : ℝ) (T : α → α → ℝ) (s t : Finset α) : ℝ :=
  avg w s (fun x => avg w t (T x))

theorem dot_comm (w : ℝ) (s : Finset α) (f g : α → ℝ) :
    dot w s f g = dot w s g f := avg_congr fun _ _ => mul_comm _ _

theorem dot_sq (w : ℝ) (s : Finset α) (f : α → ℝ) :
    dot w s f f = avg w s (fun x => f x ^ 2) := by simp only [dot, sq]

theorem dot_nonneg (hw : 0 ≤ w) (s : Finset α) (f : α → ℝ) : 0 ≤ dot w s f f :=
  avg_nonneg hw fun _ _ => mul_self_nonneg _

theorem dot_cauchy (w : ℝ) (s : Finset α) (f g : α → ℝ) :
    dot w s f g ^ 2 ≤ dot w s f f * dot w s g g := by
  rw [dot_sq, dot_sq]
  exact avg_cauchy (fun _ _ => sq_nonneg _) (fun _ _ => sq_nonneg _) fun _ _ => (mul_pow ..).le

theorem total_eq_edges (w : ℝ) (T : α → α → ℝ) (s t : Finset α) :
    total w T s t = edges w T s t := rfl

theorem total_const (w : ℝ) (s t : Finset α) (b : ℝ) :
    total w (fun _ _ => b) s t = mass w s * (mass w t * b) := by
  simp only [total, avg_const]

theorem total_nonneg {T : α → α → ℝ} (hw : 0 ≤ w)
    (h : ∀ x ∈ s, ∀ y ∈ t, 0 ≤ T x y) : 0 ≤ total w T s t :=
  avg_nonneg hw fun x hx => avg_nonneg hw (h x hx)

theorem total_add (w : ℝ) (s t : Finset α) (T R : α → α → ℝ) :
    total w (fun x y => T x y + R x y) s t = total w T s t + total w R s t := by
  simp only [total, avg_add]

theorem total_sub (w : ℝ) (s t : Finset α) (T R : α → α → ℝ) :
    total w (fun x y => T x y - R x y) s t = total w T s t - total w R s t := by
  simp only [total, avg_sub]

theorem total_mul (w : ℝ) (s t : Finset α) (T : α → α → ℝ) (a : ℝ) :
    total w (fun x y => T x y * a) s t = total w T s t * a := by
  simp only [total, avg_mul]

theorem mul_total (w : ℝ) (s t : Finset α) (a : ℝ) (T : α → α → ℝ) :
    total w (fun x y => a * T x y) s t = a * total w T s t := by
  simp only [total, mul_avg]

theorem total_sum {β : Type*} (w : ℝ) (s t : Finset α) (u : Finset β)
    (F : α → α → β → ℝ) :
    total w (fun x y => ∑ i ∈ u, F x y i) s t =
      ∑ i ∈ u, total w (fun x y => F x y i) s t := by
  simp only [total, avg_sum]

theorem total_cauchy {T F G : α → α → ℝ} (hw : 0 ≤ w)
    (hf : ∀ x ∈ s, ∀ y ∈ t, 0 ≤ F x y) (hg : ∀ x ∈ s, ∀ y ∈ t, 0 ≤ G x y)
    (ht : ∀ x ∈ s, ∀ y ∈ t, T x y ^ 2 ≤ F x y * G x y) :
    total w T s t ^ 2 ≤ total w F s t * total w G s t :=
  avg_cauchy (fun x hx => avg_nonneg hw (hf x hx)) (fun x hx => avg_nonneg hw (hg x hx))
    (fun x hx => avg_cauchy (hf x hx) (hg x hx) (ht x hx))

theorem total_prod (w : ℝ) (s t : Finset α) (f g : α → ℝ) :
    total w (fun x y => f x * g y) s t = avg w s f * avg w t g := by
  simp only [total, mul_avg, avg_mul]

theorem total_congr {T R : α → α → ℝ} (he : ∀ x ∈ s, ∀ y ∈ t, T x y = R x y) :
    total w T s t = total w R s t := avg_congr fun x hx => avg_congr (he x hx)

theorem form_const (w : ℝ) (s t : Finset α) (f g : α → ℝ) (a : ℝ) :
    form w (fun _ _ => a) s t f g = a * (avg w s f * avg w t g) := by
  change total w (fun x y => a * (f x * g y)) s t = _
  rw [mul_total, total_prod]

theorem form_sub (w : ℝ) (s t : Finset α) (f g : α → ℝ) (T R : α → α → ℝ) :
    form w (fun x y => T x y - R x y) s t f g = form w T s t f g - form w R s t f g := by
  simp only [form, sub_mul, avg_sub]

theorem form_ones (w : ℝ) (s t : Finset α) (T : α → α → ℝ) :
    form w T s t (fun _ => 1) (fun _ => 1) = edges w T s t := by
  simp only [form, mul_one, edges, deg]

variable [Fintype α] {T : α → α → ℝ}

theorem form_step (w : ℝ) (T : α → α → ℝ) (f g : α → ℝ) :
    form w T univ univ f g = dot w univ f (step w T g) := by
  unfold form dot step
  apply avg_congr
  intro x _
  rw [← mul_avg]
  exact avg_congr fun _ _ => mul_left_comm _ _ _

/-- Kernel obtained by summing rank-one terms with coefficients `c`. -/
def diag (e : α → α → ℝ) (c : α → ℝ) (x y : α) : ℝ :=
  ∑ i, c i * (e i x * e i y)

theorem diag_symm (e : α → α → ℝ) (c : α → ℝ) (x y : α) :
    diag e c x y = diag e c y x := by
  exact sum_congr rfl fun i _ => congrArg (c i * ·) (mul_comm _ _)

theorem form_diag (w : ℝ) (s t : Finset α) (f g : α → ℝ)
    (e : α → α → ℝ) (c : α → ℝ) :
    form w (diag e c) s t f g =
      ∑ i, c i * (dot w s (e i) f * dot w t (e i) g) := by
  simp only [form, diag, sum_mul, avg_sum]
  apply sum_congr rfl
  intro i _
  calc
    _ = total w (fun x y => c i * ((e i x * f x) * (e i y * g y))) s t :=
        total_congr fun _ _ _ _ => by ring
    _ = _ := by rw [mul_total, total_prod]; rfl

theorem total_diag_prod (w : ℝ) (s t : Finset α) (T e : α → α → ℝ) (c : α → ℝ) :
    total w (fun x y => T x y * diag e c x y) s t =
      ∑ i, c i * form w T s t (e i) (e i) := by
  simp only [diag, mul_sum, total_sum]
  apply sum_congr rfl
  intro i _
  calc
    _ = total w (fun x y => c i * (T x y * (e i x * e i y))) s t :=
      total_congr fun _ _ _ _ => mul_left_comm _ _ _
    _ = _ := by rw [mul_total]; rfl

variable [DecidableEq α]

/-- Weighted orthonormal basis of eigenfunctions. The frame is constructed
from a symmetric real matrix in the spectral theorem module. -/
structure Frame (w : ℝ) (T : α → α → ℝ) where
  /-- Orthonormal eigenfunctions of the kernel operator. -/
  e : α → α → ℝ
  /-- Eigenvalue corresponding to each member of the frame. -/
  val : α → ℝ
  orth : ∀ i j, dot w univ (e i) (e j) = if i = j then 1 else 0
  comp : ∀ x y, w * ∑ i, e i x * e i y = if x = y then 1 else 0
  eigen : ∀ i x, step w T (e i) x = val i * e i x

namespace Frame

variable (F : Frame w T)

theorem unit (i : α) : dot w univ (F.e i) (F.e i) = 1 := by
  simp [F.orth]

theorem coord (i : α) (f : α → ℝ) :
    form w T univ univ f (F.e i) = F.val i * dot w univ f (F.e i) := by
  rw [form_step]
  simp only [dot, F.eigen, mul_left_comm (f _) (F.val i), mul_avg]

theorem eig_form (i : α) : form w T univ univ (F.e i) (F.e i) = F.val i := by
  rw [F.coord, F.unit, mul_one]

theorem eig_diag (i : α) (c : α → ℝ) :
    form w (diag F.e c) univ univ (F.e i) (F.e i) = c i := by
  rw [form_diag]
  simp [F.orth]

theorem diag_sq (c : α → ℝ) :
    total w (fun x y => diag F.e c x y ^ 2) univ univ = ∑ i, c i ^ 2 := by
  simp only [sq, total_diag_prod, F.eig_diag]

theorem diag_trace (c : α → ℝ) :
    avg w univ (fun x => diag F.e c x x) = ∑ i, c i := by
  simp only [diag, avg_sum, mul_avg]
  exact sum_congr rfl fun i _ => by
    rw [show avg w univ (fun x => F.e i x * F.e i x) = 1 from F.unit i,
    mul_one]

theorem expand (f : α → ℝ) (x : α) :
    (∑ i, dot w univ (F.e i) f * F.e i x) = f x := by
  simp only [dot, avg, mul_assoc, sum_mul, ← Finset.mul_sum]
  rw [sum_comm, Finset.mul_sum]
  refine Eq.trans (b := ∑ y : α, (if y = x then 1 else 0 : ℝ) * f y) ?_ (by simp)
  apply sum_congr rfl
  intro y _
  rw [← F.comp, mul_assoc, sum_mul]
  congr 1
  exact sum_congr rfl fun i _ => by ring

theorem parseval (f g : α → ℝ) :
    (∑ i, dot w univ (F.e i) f * dot w univ (F.e i) g) = dot w univ f g := by
  calc
    _ = ∑ i, avg w univ (fun x => (dot w univ (F.e i) f * F.e i x) * g x) := by
      apply sum_congr rfl
      intro i _
      simp only [mul_assoc, mul_avg]; rfl
    _ = _ := by
      rw [← avg_sum]
      simp only [← sum_mul, F.expand]; rfl

theorem two_eq :
    two w T = diag F.e (fun i => F.val i ^ 2) := by
  funext x y
  change dot w univ (T x) (T y) = _
  rw [← F.parseval]
  apply sum_congr rfl
  intro i _
  have h (z : α) : dot w univ (F.e i) (T z) = F.val i * F.e i z :=
    (dot_comm _ _ _ _).trans (F.eigen i z)
  rw [h, h]
  ring

end Frame

end Chowla.Paths
