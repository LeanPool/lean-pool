/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Planar.Approx.Lattice
public import LeanPool.FPPFluctuations.Planar.Lattice.Winding

/-! The crossing count of an open lattice walk with both endpoints on column zero. -/

@[expose] public section

namespace FPPFluctuations.Planar

open SimpleGraph

private theorem parity_walk_of_steps {S : Set (ℤ × ℤ)} {n : ℕ} (f : ℕ → ℤ × ℤ)
    (hS : ∀ i ≤ n, f i ∈ S) (hstep : ∀ i < n, LatAdj (f i) (f (i + 1))) :
    ∃ w : squareLattice.Walk (f 0) (f n), ∀ z ∈ w.support, z ∈ S := by
  induction n generalizing f with
  | zero =>
    exact ⟨Walk.nil, fun z hz => by simpa using (List.mem_singleton.mp hz) ▸ hS 0 le_rfl⟩
  | succ n ih =>
    obtain ⟨w, hw⟩ := ih (fun i => f (i + 1)) (fun i hi => hS _ (Nat.succ_le_succ hi))
      (fun i hi => hstep _ (Nat.succ_lt_succ hi))
    refine ⟨Walk.cons (squareLattice_adj.mpr (hstep 0 (Nat.zero_lt_succ n))) w, ?_⟩
    intro z hz
    simp only [Walk.support_cons, List.mem_cons] at hz
    rcases hz with rfl | hz
    · exact hS 0 (Nat.zero_le _)
    · exact hw _ hz

theorem parity_walk_of_approx {S : Set (ℤ × ℤ)} {x y : ℤ × ℤ} (h : ApproxWalk S x y) :
    ∃ w : squareLattice.Walk x y, ∀ z ∈ w.support, z ∈ S := by
  obtain ⟨n, f, rfl, rfl, hS, hstep⟩ := h
  exact parity_walk_of_steps f hS hstep

/-- At each row between the endpoint heights, the crossing count jumps by one on
moving east from column `-1` to column `0`. Away from the walk these are its only
jumps. -/
theorem parity_crossSum_sub_of_approx {S : Set (ℤ × ℤ)} {b t : ℤ}
    (w : squareLattice.Walk (0, b) (0, t)) (hbt : b ≤ t)
    (havoid : ∀ z ∈ S, z ∉ w.support) (k : ℤ) (hk01 : k = 0 ∨ k = 1)
    (hrow : ∀ j, (0, j) ∈ S → ((b ≤ j ∧ j < t) ↔ k = 1))
    {x y : ℤ × ℤ} (p : ApproxWalk S x y) :
    crossSum w x - crossSum w y = k * (colRight (-1, 0) x - colRight (-1, 0) y) := by
  let F (z : ℤ × ℤ) := crossSum w z - k * colRight (-1, 0) z
  have east (i j : ℤ) (h : (i + 1, j) ∈ S) : F (i, j) = F (i + 1, j) := by
    have hc := crossSum_sub_right w (i, j)
    rw [show (i, j) + (1, 0) = (i + 1, j) by simp,
      walkNet_eq_zero_of_notMem (havoid _ h)] at hc
    simp only [add_zero] at hc
    by_cases hi : i + 1 = 0
    · have hrow' := hrow j (by simpa only [hi] using h)
      have hd : i < 0 := by omega
      simp only [colAbove, hi, true_and] at hc
      simp only [F, colRight, hi, neg_add_cancel, hd.not_ge, le_refl,
        ↓reduceIte, mul_zero, mul_one, sub_zero]
      by_cases hj : b ≤ j ∧ j < t
      · have hk := hrow'.mp hj
        simp only [ite_eq_right hj.1.not_gt, ite_eq_left hj.2] at hc
        omega
      · by_cases hb : j < b
        · simp only [ite_eq_left hb, ite_eq_left (hb.trans_le hbt), sub_self] at hc
          have hk := hk01.resolve_right (fun hk => hj (hrow'.mpr hk))
          omega
        · have ht : ¬ j < t := fun ht => hj ⟨le_of_not_gt hb, ht⟩
          simp only [ite_eq_right hb, ite_eq_right ht, sub_self] at hc
          have hk := hk01.resolve_right (fun hk => hj (hrow'.mpr hk))
          omega
    · have hsame : (0 ≤ i) = (0 ≤ i + 1) := propext (by omega)
      have hin : 0 ≠ i + 1 := Ne.symm hi
      simp only [colAbove, hin, false_and, ↓reduceIte, sub_self] at hc
      simp only [F, colRight, neg_add_cancel, hsame]
      omega
  have north (i j : ℤ) (h : (i, j + 1) ∈ S) : F (i, j) = F (i, j + 1) := by
    have hc := crossSum_sub_up w (i, j)
    rw [show (i, j) + (0, 1) = (i, j + 1) by simp, walkNet_swap,
      walkNet_eq_zero_of_notMem (havoid _ h), neg_zero] at hc
    simp only [F, colRight]
    omega
  have step {u v : ℤ × ℤ} (hu : u ∈ S) (hv : v ∈ S) (h : LatAdj u v) : F u = F v := by
    obtain ⟨i, j⟩ := u
    obtain ⟨l, m⟩ := v
    have hjump := squareLattice_adj_iff.mp (squareLattice_adj.mpr h)
    change (l = i + 1 ∧ m = j) ∨ (l = i ∧ m = j + 1) ∨
      (l = i - 1 ∧ m = j) ∨ (l = i ∧ m = j - 1) at hjump
    rcases hjump with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨hl, rfl⟩ | ⟨rfl, hm⟩
    · exact east _ _ hv
    · exact north _ _ hv
    · have he : l + 1 = i := by omega
      simpa only [he] using (east l m (by simpa only [he] using hu)).symm
    · have he : m + 1 = j := by omega
      simpa only [he] using (north l m (by simpa only [he] using hu)).symm
  obtain ⟨n, f, hf₀, hfn, hf, hfs⟩ := p
  have hfF (i : ℕ) (hi : i ≤ n) : F (f 0) = F (f i) := by
    induction i with
    | zero => rfl
    | succ i ih =>
      have hin : i < n := Nat.lt_of_succ_le hi
      exact (ih hin.le).trans (step (hf _ hin.le) (hf _ hi) (hfs _ hin))
  have hend := hfF n le_rfl
  rw [hf₀, hfn] at hend
  dsimp only [F] at hend
  rw [mul_sub]
  omega

/-- The crossing count vanishes outside a box containing the walk when its endpoints
have the same column. -/
theorem parity_crossSum_eq_zero_of_notMem_box {b t N : ℤ}
    (w : squareLattice.Walk (0, b) (0, t)) {z : ℤ × ℤ}
    (hw : ∀ v ∈ w.support, v ∈ LatBox N) (hz : z ∉ LatBox N) :
    crossSum w z = 0 := by
  change ¬ (|z.1| ≤ N ∧ |z.2| ≤ N) at hz
  by_cases hx : |z.1| ≤ N
  · have hy : ¬ |z.2| ≤ N := fun h => hz ⟨hx, h⟩
    by_cases h : z.2 < -N
    · rw [crossSum_eq_colRight_sub w (fun x hx => by exact h.trans_le (abs_le.mp (hw x hx).2).1)]
      exact sub_self _
    · exact crossSum_eq_zero_of_support w (Or.inr (Or.inr fun x hx => by
        exact (abs_le.mp (hw x hx).2).2.trans (by
          rw [abs_le, not_and_or, not_le, not_le] at hy
          exact (hy.resolve_left h).le)))
  · exact crossSum_eq_zero_of_support w (Or.inl fun x h hx' => hx (hx' ▸ (hw x h).1))

end FPPFluctuations.Planar
