/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/
module

public import LeanPool.WeightedClockIdentifiability.Headline.C109CycleReduction
public import LeanPool.WeightedClockIdentifiability.Headline.C109IsolatedRates

/-! The literal reduced incidence and controlled rate matrices for the
all-length isolated positive family. Vertices are indexed in path order. -/

@[expose] public section

open Matrix
open scoped BigOperators

namespace C109IsolatedIncidence

open C109CycleReduction
open C109IsolatedRates

/-- Indices of the `n + 2` complementary path edges in order from the first port. -/
abbrev Path (n : ℕ) := Fin (n + 2)
/-- Indices of the `n + 3` hidden vertices in path order, including both ports. -/
abbrev Vertex (n : ℕ) := Fin (n + 3)
/-- Controlled edges: the two sensor spokes, the chord, and the complementary path. -/
abbrev Control (n : ℕ) := Edge (Path n)

/-- A unit coordinate entry. -/
def δ {V : Type*} [DecidableEq V] (j i : V) : ℝ := if j = i then 1 else 0

/-- The actual head-minus-tail matrix, with the sensor row removed. -/
def incidence (n : ℕ) : Matrix (Vertex n) (Control n) ℝ :=
  fun v e ↦ match e with
  | .inl i => ![δ 0 v, δ (Fin.last (n + 2)) v, δ (Fin.last (n + 2)) v - δ 0 v] i
  | .inr i => δ i.succ v - δ i.castSucc v

/-- Controlled rate rows for arbitrary forward and reverse rates on the path.
Uncontrolled transitions can change the Green matrix, but these rows remain
supported on the stated controlled ports and endpoints. -/
def controlledRows {n : ℕ} (sA sB fC rC : ℝ) (f r : Path n → ℝ) :
    Matrix (Control n) (Vertex n) ℝ :=
  fun e v ↦ match e with
  | .inl i => ![
      sA * δ 0 v,
      sB * δ (Fin.last (n + 2)) v,
      -fC * δ 0 v + rC * δ (Fin.last (n + 2)) v] i
  | .inr i => -f i * δ i.castSucc v + r i * δ i.succ v

/-- The actual controlled rate rows for the isolated positive seed. -/
noncomputable def rateRows (n : ℕ) : Matrix (Control n) (Vertex n) ℝ :=
  controlledRows (returnA n) (returnB n) (chordForward n) 1
    (fun i ↦ forward n i.val) (fun _ ↦ 1)

/-- Incidence balance at the first port. -/
theorem left_flow (n : ℕ) (z : Control n → ℝ) :
    (incidence n *ᵥ z) 0 = z a - z c - z (path 0) := by
  simp [incidence, δ, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_three,
    ite_mul, Fin.castSucc_eq_zero_iff, path]
  ring

/-- Incidence balance at the second port. -/
theorem right_flow (n : ℕ) (z : Control n → ℝ) :
    (incidence n *ᵥ z) (Fin.last (n + 2)) = z b + z c + z (path (Fin.last (n + 1))) := by
  have hlast (i : Path n) : i.succ = Fin.last (n + 2) ↔ i = Fin.last (n + 1) :=
    Fin.succ_eq_last_succ
  simp [incidence, δ, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_three,
    ite_mul, hlast, path]

/-- Incidence balance at each internal path vertex. -/
theorem interior_flow (n : ℕ) (z : Control n → ℝ) (i : Fin (n + 1)) :
    (incidence n *ᵥ z) i.castSucc.succ = z (path i.castSucc) - z (path i.succ) := by
  have hin : i.castSucc.succ = i.succ.castSucc := Fin.ext rfl
  have hi : i.castSucc.succ ≠ Fin.last (n + 2) := hin ▸ Fin.castSucc_ne_last _
  have hmin : Fin.last (n + 2) ≠ i.castSucc.succ := Ne.symm hi
  simp only [incidence, δ, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_three,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, sub_mul,
    Finset.sum_sub_distrib, ite_mul, zero_mul, one_mul, hmin, ite_false,
    Ne.symm (Fin.succ_ne_zero _), sub_self, Fin.succ_inj, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true, add_zero, zero_add]
  simp only [hin, Fin.castSucc_inj, Finset.sum_ite_eq', Finset.mem_univ, ite_true, path]
  change 0 * z c + (z (path i.castSucc) - z (path i.succ)) = _
  rw [zero_mul, zero_add]

/-- The path vertices consist of its ports and interior. -/
theorem interior_or_endpoints {n : ℕ} (i : Vertex n) :
    i = 0 ∨ i = Fin.last (n + 2) ∨ ∃ j : Fin (n + 1), i = j.castSucc.succ := by
  by_cases h₀ : i.val = 0
  · exact Or.inl (Fin.ext h₀)
  by_cases hl : i.val = n + 2
  · exact Or.inr (Or.inl (Fin.ext hl))
  exact Or.inr (Or.inr ⟨⟨i.val - 1, by omega⟩, Fin.ext (by simp; omega)⟩)

/-- Both displayed cycle columns lie in the kernel of the actual incidence. -/
theorem incidence_cycle_zero (n : ℕ) (s : Fin 2) :
    incidence n *ᵥ cycle s = 0 := by
  funext i
  rcases interior_or_endpoints i with rfl | rfl | ⟨j, rfl⟩
  · rw [left_flow]
    fin_cases s <;> norm_num [cycle, a, c, path]
  · rw [right_flow]
    fin_cases s <;> norm_num [cycle, b, c, path]
  · rw [interior_flow]
    fin_cases s <;> norm_num [cycle, path]

/-- The two incidence cycles span the full kernel at every length. -/
theorem incidence_kernel (n : ℕ) (z : Control n → ℝ) (hz : incidence n *ᵥ z = 0) :
    ∃ x : Fin 2 → ℝ, (Matrix.of fun e s ↦ cycle s e) *ᵥ x = z := by
  have hleft := congrFun hz (0 : Vertex n)
  have hright := congrFun hz (Fin.last (n + 2))
  rw [left_flow] at hleft
  rw [right_flow] at hright
  have hpath (i : Path n) : z (path i) = z (path 0) := by
    induction i using Fin.induction with
    | zero => rfl
    | succ i ih =>
      have h := congrFun hz i.castSucc.succ
      rw [interior_flow] at h
      change z (path i.castSucc) - z (path i.succ) = 0 at h
      linarith only [h, ih]
  rw [hpath] at hright
  change z a - z c - z (path 0) = 0 at hleft
  change z b + z c + z (path 0) = 0 at hright
  refine ⟨![-z a, z (path 0)], ?_⟩
  funext e
  rcases e with i | i
  · fin_cases i
    · change ((Matrix.of fun e s ↦ cycle s e) *ᵥ ![-z a, z (path 0)]) a = z a
      norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_two, cycle, a]
    · change ((Matrix.of fun e s ↦ cycle s e) *ᵥ ![-z a, z (path 0)]) b = z b
      norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_two, cycle, b]
      change -z a = z b
      linear_combination -hleft - hright
    · change ((Matrix.of fun e s ↦ cycle s e) *ᵥ ![-z a, z (path 0)]) c = z c
      norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_two, cycle, c]
      linear_combination hleft
  · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two, cycle] using (hpath i).symm

theorem rate_mul_a (n : ℕ) (x : Vertex n → ℝ) :
    (rateRows n *ᵥ x) a = returnA n * x 0 := by
  simp [rateRows, controlledRows, δ, Matrix.mulVec, dotProduct, ite_mul]

theorem rate_mul_b (n : ℕ) (x : Vertex n → ℝ) :
    (rateRows n *ᵥ x) b = returnB n * x (Fin.last (n + 2)) := by
  simp [rateRows, controlledRows, δ, Matrix.mulVec, dotProduct, ite_mul]

theorem rate_mul_c (n : ℕ) (x : Vertex n → ℝ) :
    (rateRows n *ᵥ x) c = -chordForward n * x 0 + x (Fin.last (n + 2)) := by
  simp [rateRows, controlledRows, δ, Matrix.mulVec, dotProduct, Finset.sum_add_distrib, add_mul,
    ite_mul]

theorem rate_mul_path (n : ℕ) (x : Vertex n → ℝ) (i : Path n) :
    (rateRows n *ᵥ x) (path i) = -forward n i.val * x i.castSucc + x i.succ := by
  simp [rateRows, controlledRows, δ, Matrix.mulVec, dotProduct, Finset.sum_add_distrib, add_mul,
    ite_mul]

/-- The first positive return and the consecutive path rows make the isolated
rate map injective. -/
theorem rate_mul_injective (n : ℕ) : Function.Injective (rateRows n).mulVec := by
  intro x y hxy
  have hzero (i : Vertex n) : x i = y i := by
    induction i using Fin.induction with
    | zero =>
      have h := congrFun hxy (a : Control n)
      rw [rate_mul_a, rate_mul_a] at h
      exact mul_left_cancel₀ (ne_of_gt (returnA_pos n)) h
    | succ i ih =>
      have h := congrFun hxy (path i)
      rw [rate_mul_path, rate_mul_path, ih] at h
      exact add_left_cancel h
  exact funext hzero

end C109IsolatedIncidence

end
