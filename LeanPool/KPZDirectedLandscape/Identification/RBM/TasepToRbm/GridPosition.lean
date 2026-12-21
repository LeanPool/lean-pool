/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import Mathlib.Topology.Order.Lattice
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.ContinuousMap.Basic

/-!
# The min-plus recursion on a time grid (packet PK4d, step T2)

The positions of reflected particles driven by rows `f 0, f 1, …` satisfy
`ξ_{n+1}(s) = min (ξ_{n+1}(0) + f_{n+1}(0, s), min_{r ≤ s} ξ_n(r) + f_{n+1}(r, s))`.
`rbmGridPosition` is this recursion with `r` restricted to a finite grid; it is a continuous
function of finitely many row values. `abs_sub_rbmGridPosition_le` compares any family that obeys
the recursion up to an error `e` with the grid recursion, with a loss that is linear in `e` and in
the oscillation `w` of the rows between grid points. It is applied both to TASEP (time `ℕ`) and to
Brownian last passage (time `ℝ≥0`).
-/

@[expose] public section

namespace KPZIdentification.RBM.TasepToRbm

/-- The min-plus recursion over rows `0, …, n` on the grid `0, …, m`, with initial data `x` and
row values `g`. -/
noncomputable def rbmGridPosition (x : ℕ → ℝ) (g : ℕ → ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0, m => x 0 + (g 0 m - g 0 0)
  | n + 1, m => min (x (n + 1) + (g (n + 1) m - g (n + 1) 0))
      ((Finset.range (m + 1)).inf' Finset.nonempty_range_add_one
        fun j => rbmGridPosition x g n j + (g (n + 1) m - g (n + 1) j))

theorem rbmGridPosition_le_init (x : ℕ → ℝ) (g : ℕ → ℕ → ℝ) (n m : ℕ) :
    rbmGridPosition x g n m ≤ x n + (g n m - g n 0) := by
  cases n with
  | zero => exact le_rfl
  | succ n => exact min_le_left _ _

theorem rbmGridPosition_succ_le (x : ℕ → ℝ) (g : ℕ → ℕ → ℝ) (n : ℕ) {m j : ℕ} (hj : j ≤ m) :
    rbmGridPosition x g (n + 1) m ≤
      rbmGridPosition x g n j + (g (n + 1) m - g (n + 1) j) :=
  (min_le_right _ _).trans
    (Finset.inf'_le (fun j => rbmGridPosition x g n j + (g (n + 1) m - g (n + 1) j))
      (Finset.mem_range.mpr (by omega)))

/-- The grid recursion is continuous in the row values. -/
theorem continuous_rbmGridPosition {α : Type*} [TopologicalSpace α] (x : ℕ → ℝ)
    (g : α → ℕ → ℕ → ℝ) (hg : ∀ n m, Continuous fun a => g a n m) (n m : ℕ) :
    Continuous fun a => rbmGridPosition x (g a) n m := by
  induction n generalizing m with
  | zero => exact continuous_const.add ((hg 0 m).sub (hg 0 0))
  | succ n ih =>
    simp only [rbmGridPosition]
    refine (continuous_const.add ((hg _ m).sub (hg _ 0))).min ?_
    exact Continuous.finset_inf'_apply _ fun j _ => (ih j).add ((hg _ m).sub (hg _ j))

/-- **Stability of the min-plus recursion.** Let `ξ n s` be positions driven by rows `f n s` with
(a) displacement at most the row increment, (b) ordering, (c) the reverse min-plus inequality up
to `e`, and initial data within `e` of `x`. If every time before `τ m` can be moved up to a grid
point at a cost `w` in each row, then `ξ` agrees with the grid recursion up to
`(n + 2) (e + 2 w)`. -/
theorem abs_sub_rbmGridPosition_le {T : Type*} [LinearOrder T] {N M : ℕ} {ξ f : ℕ → T → ℝ}
    {τ : ℕ → T} (hτ : Monotone τ) {x : ℕ → ℝ} {e w : ℝ} (hw : 0 ≤ w)
    (ha : ∀ n < N, ∀ s s', τ 0 ≤ s → s ≤ s' → ξ n s' ≤ ξ n s + (f n s' - f n s))
    (hb : ∀ n, n + 1 < N → ∀ s, τ 0 ≤ s → ξ (n + 1) s ≤ ξ n s)
    (hc : ∀ n < N, ∀ m ≤ M, ξ n (τ 0) + (f n (τ m) - f n (τ 0)) - e ≤ ξ n (τ m) ∨
      ∃ n', n = n' + 1 ∧ ∃ r, τ 0 ≤ r ∧ r ≤ τ m ∧
        ξ n' r + (f n (τ m) - f n r) - e ≤ ξ n (τ m))
    (hx : ∀ n < N, |ξ n (τ 0) - x n| ≤ e)
    (hsnap : ∀ m ≤ M, ∀ r, τ 0 ≤ r → r ≤ τ m →
      ∃ j ≤ m, r ≤ τ j ∧ ∀ n < N, |f n (τ j) - f n r| ≤ w) :
    ∀ n < N, ∀ m ≤ M,
      |ξ n (τ m) - rbmGridPosition x (fun n m => f n (τ m)) n m| ≤ (n + 2) * (e + 2 * w) := by
  have h0 (m : ℕ) : τ 0 ≤ τ m := hτ (Nat.zero_le m)
  have hupper : ∀ n < N, ∀ m ≤ M,
      ξ n (τ m) ≤ rbmGridPosition x (fun n m => f n (τ m)) n m + e := by
    intro n
    induction n with
    | zero =>
      intro hn m _
      have h1 := ha 0 hn (τ 0) (τ m) le_rfl (h0 m)
      have h2 := (abs_le.mp (hx 0 hn)).2
      simp only [rbmGridPosition]
      linarith
    | succ n ih =>
      intro hn m hm
      rw [← sub_le_iff_le_add, rbmGridPosition, le_min_iff, Finset.le_inf'_iff]
      refine ⟨?_, fun j hj => ?_⟩
      · have h1 := ha (n + 1) hn (τ 0) (τ m) le_rfl (h0 m)
        have h2 := (abs_le.mp (hx (n + 1) hn)).2
        linarith
      · have hjm : j ≤ m := by have := Finset.mem_range.mp hj; omega
        have h1 := ha (n + 1) hn (τ j) (τ m) (h0 j) (hτ hjm)
        have h2 := hb n hn (τ j) (h0 j)
        have h3 := ih (by omega) j (hjm.trans hm)
        linarith
  have hlower : ∀ n < N, ∀ m ≤ M,
      rbmGridPosition x (fun n m => f n (τ m)) n m ≤ ξ n (τ m) + (n + 2) * (e + 2 * w) := by
    intro n
    induction n with
    | zero =>
      intro hn m hm
      have he : 0 ≤ e := (abs_nonneg _).trans (hx 0 hn)
      have h2 := (abs_le.mp (hx 0 hn)).1
      rcases hc 0 hn m hm with h | ⟨n', h, _⟩
      · have h3 := rbmGridPosition_le_init x (fun n m => f n (τ m)) 0 m
        push_cast
        linarith
      · omega
    | succ n ih =>
      intro hn m hm
      have he : 0 ≤ e := (abs_nonneg _).trans (hx _ hn)
      have hn0 : (0 : ℝ) ≤ n := n.cast_nonneg
      have hprod : 0 ≤ (n : ℝ) * (e + 2 * w) := by positivity
      rcases hc (n + 1) hn m hm with h | ⟨n', hn', r, hr0, hrm, h⟩
      · have h2 := (abs_le.mp (hx _ hn)).1
        have h3 := rbmGridPosition_le_init x (fun n m => f n (τ m)) (n + 1) m
        push_cast
        linarith
      · obtain rfl : n = n' := by omega
        obtain ⟨j, hjm, hrj, hj⟩ := hsnap m hm r hr0 hrm
        have h3 := rbmGridPosition_succ_le x (fun n m => f n (τ m)) n hjm
        have h4 := ih (by omega) j (hjm.trans hm)
        have h5 := ha n (by omega) r (τ j) hr0 hrj
        have h6 := (abs_le.mp (hj n (by omega))).2
        have h7 := (abs_le.mp (hj (n + 1) hn)).1
        push_cast
        linarith
  intro n hn m hm
  have he : 0 ≤ e := (abs_nonneg _).trans (hx _ hn)
  have hn0 : (0 : ℝ) ≤ n := n.cast_nonneg
  have hprod : 0 ≤ (n : ℝ) * (e + 2 * w) := by positivity
  have h1 := hupper n hn m hm
  have h2 := hlower n hn m hm
  rw [abs_le]
  constructor <;> linarith

end KPZIdentification.RBM.TasepToRbm

end
