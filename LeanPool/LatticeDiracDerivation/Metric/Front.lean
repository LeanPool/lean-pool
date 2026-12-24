/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/-
Adapted from gpartin/LeanMetricDerivation at commit
8b01b216ff3f9ea58f01e04bce61d60f05f3f103.
The upstream source is licensed under the MIT License and is used here under
the permission granted by that license.
-/

module

public import LeanPool.LatticeDiracDerivation.NativeVariation
public import LeanPool.LatticeDiracDerivation.Metric.Tangent

/-! # Support of a disturbance after one update -/

@[expose] public section
namespace LeanMetric
open LeanGauge LeanDirac
noncomputable section
variable {S : Type}

/-- A site with no incident perturbation stays at rest for this step. -/
theorem silent (G : C19Lattice S) (h : ℝ) (r p U V u v : S → ℂ) (i : S)
    (hU : U i = 0) (hV : V i = 0) (hu : u i = 0) (hv : v i = 0)
    (hn : ∀ n, u (G.neighbor i n) = 0 ∧ v (G.neighbor i n) = 0) :
    (step h G r p U V u v).chi i 0 = 0 ∧ (step h G r p U V u v).psi i 0 = 0 := by
  simp [step,tangent,fields,lap,area,hu,hv,hU,hV,fun n => (hn n).1,fun n => (hn n).2]

theorem one_lap (G : C19Lattice S) (f : S → ℂ) (i : S) (m : C19Neighbor)
    (hf : f i = 0) (hn : ∀ n, n ≠ m → f (G.neighbor i n) = 0) :
    lap G f i = 2 * (c19Weight m : ℂ) * f (G.neighbor i m) := by
  unfold lap
  rw [Finset.sum_eq_single m]
  · rw [hf,sub_zero,mul_assoc]
  · intro n _ h
    simp [hn n h,hf]
  · simp

/-- The last incoming edge cannot annihilate both output channels.
The source and receiving radii must be nonzero, but the two Ψ values
are arbitrary and need not have matching phases. -/
theorem one_front (G : C19Lattice S) (h : ℝ) (r p U V u v : S → ℂ) (i : S)
    (m : C19Neighbor) (hh : h ≠ 0) (ri : r i ≠ 0) (rs : r (G.neighbor i m) ≠ 0)
    (hU : U i = 0) (hV : V i = 0) (hu : u i = 0) (hv : v i = 0)
    (hn : ∀ n, n ≠ m → u (G.neighbor i n) = 0 ∧ v (G.neighbor i n) = 0) :
    ((step h G r p U V u v).chi i 0 = 0 ∧ (step h G r p U V u v).psi i 0 = 0) ↔
      (u (G.neighbor i m) = 0 ∧ v (G.neighbor i m) = 0) := by
  have w : c19Weight m ≠ 0 := by fin_cases m <;> norm_num [c19Weight]
  have wu : (c19Weight m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr w
  have H : (h:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh
  have a := one_lap G u i m hu (fun n h => (hn n h).1)
  have b := one_lap G (area r p u v) i m (by simp [area,hu,hv])
    (fun n h => by simp [area,(hn n h).1,(hn n h).2])
  simp only [step,tangent,fields,Matrix.cons_val_zero,hu,hv,hU,hV,a,b,
    mul_zero, sub_zero, zero_add]
  constructor
  · rintro ⟨x,y⟩
    have z : area r p u v (G.neighbor i m) = 0 := by
      simpa [H,wu,ri] using y
    rw [z] at x
    have u0 : u (G.neighbor i m) = 0 := by simpa [H,wu] using x
    exact ⟨u0, by simpa [area,u0,rs] using z⟩
  · rintro ⟨x,y⟩
    simp [area,x,y]

/-- Input layer zero is quiet. Layer one contains the initial disturbance. -/
structure Pulse (G : C19Lattice S) (h : ℝ) (r p : ℕ → S → ℂ)
    (u v : ℕ → S → ℂ) (dist : S → ℕ) : Prop where
  edge : ∀ i m, dist i ≤ dist (G.neighbor i m) + 1
  quiet : ∀ i, u 0 i = 0 ∧ v 0 i = 0
  seed : ∀ i, 1 ≤ dist i → u 1 i = 0 ∧ v 1 i = 0
  evolves : ∀ n i,
    let s := step h G (r (n + 1)) (p (n + 1)) (u n) (v n) (u (n + 1)) (v (n + 1))
    u (n + 2) i = s.chi i 0 ∧ v (n + 2) i = s.psi i 0

variable {G : C19Lattice S} {h : ℝ} {r p u v : ℕ → S → ℂ} {dist : S → ℕ}

theorem before_front (q : Pulse G h r p u v dist) (n : ℕ) :
    ∀ i, n ≤ dist i → u n i = 0 ∧ v n i = 0 := by
  induction n using Nat.twoStepInduction with
  | zero => exact fun i _ => q.quiet i
  | one => exact q.seed
  | more n prev now =>
    intro i hi
    obtain ⟨a,b⟩ := q.evolves n i
    rw [a,b]
    obtain ⟨c,d⟩ := prev i (by omega)
    obtain ⟨e,f⟩ := now i (by omega)
    exact silent G h _ _ _ _ _ _ i c d e f
      (fun m => now _ (by have := q.edge i m; omega))

/-- A distance-increasing path with one possible incoming direction at each
step reaches its endpoint exactly on schedule, in at least one component. -/
theorem exact_front (q : Pulse G h r p u v dist) (hh : h ≠ 0)
    (hr : ∀ n i, r n i ≠ 0) (x : ℕ → S) (m : ℕ → C19Neighbor)
    (launch : ¬(u 1 (x 0) = 0 ∧ v 1 (x 0) = 0)) (N : ℕ)
    (path : ∀ n, n < N → dist (x (n + 1)) = n + 1 ∧
      G.neighbor (x (n + 1)) (m n) = x n ∧
      ∀ k, k ≠ m n → n + 1 ≤ dist (G.neighbor (x (n + 1)) k)) :
    ¬(u (N + 1) (x N) = 0 ∧ v (N + 1) (x N) = 0) := by
  induction N with
  | zero => exact launch
  | succ n ih =>
    obtain ⟨d,e,f⟩ := path n (by omega)
    obtain ⟨a,b⟩ := q.evolves n (x (n+1))
    obtain ⟨j,k⟩ := before_front q n (x (n+1)) (by omega)
    obtain ⟨l,o⟩ := before_front q (n+1) (x (n+1)) d.ge
    rw [a,b, one_front G h _ _ _ _ _ _ _ (m n) hh (hr _ _) (hr _ _) j k l o
      (fun y hy => before_front q (n+1) _ (f y hy)),e]
    exact ih (fun i hi => path i (by omega))

end
end LeanMetric
