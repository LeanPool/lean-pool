/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.Identification.RBM.TasepToRbm.GridPosition
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Independence.InfinitePi

/-!
# Grid increments (packet PK4d, step T3)

The min-plus recursion on a grid depends only on the finite array of row increments over the
cells of the grid, and continuously so. The file also collects two regrouping lemmas for
independent families indexed by pairs.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace KPZIdentification.RBM.TasepToRbm

/-- The increments of the first `N` rows over the first `M` grid cells. -/
def rowIncrement (N M : ℕ) (g : ℕ → ℕ → ℝ) : Fin N × Fin M → ℝ :=
  fun p => g p.1 (p.2 + 1) - g p.1 p.2

/-- The row values rebuilt from an array of increments. -/
noncomputable def rowValue {N M : ℕ} (D : Fin N × Fin M → ℝ) (n m : ℕ) : ℝ :=
  ∑ j : Fin M, if h : n < N ∧ j.val < m then D (⟨n, h.1⟩, j) else 0

/-- The min-plus recursion as a function of the array of increments. -/
noncomputable def incrementPosition {N M : ℕ} (x : ℕ → ℝ) (D : Fin N × Fin M → ℝ) (n : ℕ) : ℝ :=
  rbmGridPosition x (rowValue D) n M

theorem continuous_incrementPosition {N M : ℕ} (x : ℕ → ℝ) (n : ℕ) :
    Continuous fun D : Fin N × Fin M → ℝ => incrementPosition x D n := by
  refine continuous_rbmGridPosition x (fun D : Fin N × Fin M → ℝ => rowValue D)
    (fun n m => continuous_finsetSum _ fun j _ => ?_) n M
  split_ifs
  · exact continuous_apply _
  · exact continuous_const

private theorem rowValue_rowIncrement {N M : ℕ} (g : ℕ → ℕ → ℝ) {n m : ℕ} (hn : n < N)
    (hm : m ≤ M) : rowValue (rowIncrement N M g) n m = g n m - g n 0 := by
  have h1 : ∑ j ∈ Finset.range M, (if j < m then g n (j + 1) - g n j else 0) = g n m - g n 0 := by
    rw [← Finset.sum_filter, ← Finset.sum_range_sub]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext j
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [← h1, Finset.sum_range, rowValue]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [rowIncrement, hn]

private theorem rbmGridPosition_congr {N M : ℕ} (x : ℕ → ℝ) {g g' : ℕ → ℕ → ℝ}
    (h : ∀ n < N, ∀ m ≤ M, g n m - g n 0 = g' n m - g' n 0) :
    ∀ n < N, ∀ m ≤ M, rbmGridPosition x g n m = rbmGridPosition x g' n m := by
  intro n
  induction n with
  | zero =>
    intro hn m hm
    simp only [rbmGridPosition, h 0 hn m hm]
  | succ n ih =>
    intro hn m hm
    simp only [rbmGridPosition, h _ hn m hm]
    congr 1
    refine Finset.inf'_congr _ rfl fun j hj => ?_
    have hj' : j ≤ M := by have := Finset.mem_range.mp hj; omega
    rw [ih (by omega) j hj']
    linarith [h _ hn m hm, h _ hn j hj']

/-- The grid recursion only sees the increments. -/
theorem incrementPosition_rowIncrement {N M : ℕ} (x : ℕ → ℝ) (g : ℕ → ℕ → ℝ) {n : ℕ}
    (hn : n < N) : incrementPosition x (rowIncrement N M g) n = rbmGridPosition x g n M := by
  refine rbmGridPosition_congr (N := N) (M := M) x (fun n hn m hm => ?_) n hn M le_rfl
  rw [rowValue_rowIncrement g hn hm, rowValue_rowIncrement g hn (Nat.zero_le M), sub_self, sub_zero]

variable {Ω ι κ E : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {mE : MeasurableSpace E}

/-- An independent family indexed by pairs, grouped by the first index, is independent. -/
theorem iIndepFun_group {X : ι × κ → Ω → E} (hm : ∀ p, Measurable (X p)) (h : iIndepFun X P) :
    iIndepFun (fun (i : ι) (ω : Ω) (j : κ) => X (i, j) ω) P := by
  have := h.isProbabilityMeasure
  have hmc (i : ι) : Measurable fun (ω : Ω) (j : κ) => X (i, j) ω :=
    measurable_pi_iff.mpr fun j => hm _
  rw [iIndepFun_iff_map_fun_eq_infinitePi_map hmc]
  have h1 := h.map_fun_eq_infinitePi_map hm
  have h2 : (fun (ω : Ω) (i : ι) (j : κ) => X (i, j) ω) =
      (MeasurableEquiv.curry ι κ E) ∘ fun ω p => X p ω := rfl
  rw [h2, ← Measure.map_map (MeasurableEquiv.curry ι κ E).measurable (measurable_pi_iff.mpr hm), h1]
  refine (Measure.infinitePi_map_curry fun i j => P.map (X (i, j))).trans ?_
  congr 1
  funext i
  exact ((h.precomp (Prod.mk_right_injective i)).map_fun_eq_infinitePi_map fun j => hm _).symm

/-- Independent rows with independent entries form an independent array (a.e. measurable
version). -/
theorem iIndepFun_array [Countable κ] {X : ι → κ → Ω → E} (hm : ∀ i j, AEMeasurable (X i j) P)
    (h1 : iIndepFun (fun (i : ι) (ω : Ω) (j : κ) => X i j ω) P) (h2 : ∀ i, iIndepFun (X i) P) :
    iIndepFun (fun (p : ι × κ) ω => X p.1 p.2 ω) P := by
  have h3 : iIndepFun (fun (p : ι × κ) ω => (hm p.1 p.2).mk (X p.1 p.2) ω) P := by
    refine iIndepFun_uncurry' (X := fun i j => (hm i j).mk (X i j))
      (fun i j => (hm i j).measurable_mk) (h1.congr fun i => ?_) fun i =>
        (h2 i).congr fun j => (hm i j).ae_eq_mk
    filter_upwards [ae_all_iff.mpr fun j => (hm i j).ae_eq_mk] with ω hω
    funext j
    exact hω j
  exact h3.congr fun p => (hm p.1 p.2).ae_eq_mk.symm

end KPZIdentification.RBM.TasepToRbm

end
