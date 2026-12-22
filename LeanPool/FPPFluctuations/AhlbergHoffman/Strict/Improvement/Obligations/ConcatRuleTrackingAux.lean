/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.World
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.ConcatRuleClockAux

/-!
# Deterministic helpers for `concatRule_tracking`

Source: Part V, Section 3.3. Pathwise tracking of a concatenated road inside one patch: the
occurrence coordinates
`u` of the patch `k` form the interval `[S k, S k + L)`, the walk point is a convex combination of
two consecutive
vertices `k z + w_j`, `k z + w_{j+1}`, and the nominal level is `(k + θ) / m` with `θ = (u - S k) /
L ∈ [0, 1)`.
-/

@[expose] public section

open Set

namespace AhlbergHoffman.Strict.Improvement.ConcatRuleTrackingAux

/-- The lattice embedding commutes with addition. -/
theorem toPlane_add' (x y : ℤ × ℤ) : toPlane (x + y) = toPlane x + toPlane y := by
  ext i
  fin_cases i <;> simp [toPlane]

/-- The lattice embedding commutes with integer multiples. -/
theorem toPlane_zsmul' (k : ℤ) (z : ℤ × ℤ) : toPlane (k • z) = (k : ℝ) • toPlane z := by
  ext i
  fin_cases i <;> simp [toPlane]

/-- A convex combination of two vectors of norm at most `r` has norm at most `r`. -/
theorem norm_convex_le {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] {x y : E} {r f : ℝ}
    (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) (hf0 : 0 ≤ f) (hf1 : f ≤ 1) :
    ‖(1 - f) • x + f • y‖ ≤ r := by
  have hx' : x ∈ Metric.closedBall (0 : E) r := by simpa using hx
  have hy' : y ∈ Metric.closedBall (0 : E) r := by simpa using hy
  have h := (convex_closedBall (0 : E) r) hx' hy' (a := 1 - f) (b := f) (by linarith) hf0
    (by ring)
  simpa using h

/-- The nominal direction scaled by `s / m` is the scaled lattice period `s / n`. -/
theorem nominal_smul_eq {n m : ℕ} (hn : 0 < n) (hm : 0 < m) {z : ℤ × ℤ} {d : Plane}
    (hzd : (m : ℝ) • toPlane z = (n : ℝ) • d) (s : ℝ) :
    (s / m) • d = (s / n) • toPlane z := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have hd : d = ((1 : ℝ) / n * m) • toPlane z := by
    have h2 : d = (1 / (n : ℝ)) • ((n : ℝ) • d) := by
      rw [smul_smul, one_div, inv_mul_cancel₀ hn', one_smul]
    rw [h2, ← hzd, smul_smul]
  rw [hd, smul_smul]
  congr 1
  field_simp

/-- Tracking inside one patch. The patch `w` (from `0` to `z`) is read at the labels `S + j`, `0 ≤ j
≤ L`, of the
parametrized walk `p` translated by `k z`, and at an occurrence coordinate `u ∈ [S,
  S + L)` the nominal level is
`(k + (u - S) / L) / m`. -/
theorem tracking_in_patch (n : ℕ+) (frame : Plane ≃L[ℝ] (Fin 2 → ℝ)) (d : Plane) (r : ℝ)
    (m : ℕ) (hm : 1 ≤ m) (z : ℤ × ℤ) (hzd : (m : ℝ) • toPlane z = (n : ℝ) • d)
    (k : ℤ) (w : grid.Walk 0 z)
    (hw : ∀ v ∈ w.support, ∀ θ ∈ Set.Icc (0 : ℝ) 1,
      ‖frame ((1 / (n : ℝ)) • (toPlane v - θ • toPlane z))‖ ≤ r)
    (p : ParametrizedWalk) (S : ℤ) (hL : 1 ≤ w.length)
    (hv : ∀ j : ℕ, j ≤ w.length → p.val.1 (S + j) = k • z + w.getVert j)
    (hc : ∀ u : ℝ, (S : ℝ) ≤ u → u ≤ (S : ℝ) + (w.length : ℝ) →
      p.val.2 u = ((k : ℝ) + (u - S) / (w.length : ℝ)) / m)
    (u : ℝ) (h1 : (S : ℝ) ≤ u) (h2 : u < (S : ℝ) + (w.length : ℝ)) :
    ‖frame ((1 / (n : ℝ)) • walkPoint p u - p.val.2 u • d)‖ ≤ r := by
  have hLpos : (0 : ℝ) < (w.length : ℝ) := by exact_mod_cast hL
  -- the position of `u` inside the patch
  obtain ⟨i, hi⟩ : ∃ i : ℤ, i = ⌊u⌋ := ⟨_, rfl⟩
  have hfl : (i : ℝ) ≤ u := by rw [hi]; exact Int.floor_le u
  have hfu : u < (i : ℝ) + 1 := by rw [hi]; exact Int.lt_floor_add_one u
  have hSi : S ≤ i := by
    have h3 : (S : ℝ) < (i : ℝ) + 1 := by linarith
    have h4 : S < i + 1 := by exact_mod_cast h3
    omega
  have hiL : i < S + (w.length : ℤ) := by
    have h3 : (i : ℝ) < (S : ℝ) + (w.length : ℝ) := by linarith
    exact_mod_cast h3
  obtain ⟨j, hij⟩ : ∃ j : ℕ, i = S + (j : ℤ) := ⟨(i - S).toNat, by omega⟩
  have hjL : j + 1 ≤ w.length := by omega
  obtain ⟨f, hf⟩ : ∃ f : ℝ, f = u - (i : ℝ) := ⟨_, rfl⟩
  have hf0 : 0 ≤ f := by rw [hf]; linarith
  have hf1 : f ≤ 1 := by rw [hf]; linarith
  -- the nominal level
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, θ = (u - S) / (w.length : ℝ) := ⟨_, rfl⟩
  have hθ0 : 0 ≤ θ := by rw [hθ]; exact div_nonneg (by linarith) hLpos.le
  have hθ1 : θ ≤ 1 := by
    rw [hθ, div_le_one hLpos]; linarith
  have hclock : p.val.2 u = ((k : ℝ) + θ) / m := by rw [hθ]; exact hc u h1 h2.le
  have hnom : p.val.2 u • d = (((k : ℝ) + θ) / ((n : ℕ+) : ℕ)) • toPlane z := by
    rw [hclock]
    exact nominal_smul_eq (n := (n : ℕ+)) (m := m) (n : ℕ+).pos (by omega) hzd _
  -- the two vertices
  have hvi : p.val.1 i = k • z + w.getVert j := by rw [hij]; exact hv j (by omega)
  have hvi1 : p.val.1 (i + 1) = k • z + w.getVert (j + 1) := by
    have h5 : i + 1 = S + ((j + 1 : ℕ) : ℤ) := by push_cast; omega
    rw [h5]; exact hv (j + 1) hjL
  have hwp : walkPoint p u =
      (1 - f) • (toPlane (k • z) + toPlane (w.getVert j)) +
        f • (toPlane (k • z) + toPlane (w.getVert (j + 1))) := by
    have h6 : walkPoint p u =
        (1 - (u - (i : ℝ))) • toPlane (p.val.1 i) + (u - (i : ℝ)) • toPlane (p.val.1 (i + 1)) := by
      rw [hi]; rfl
    rw [h6, hvi, hvi1, toPlane_add', toPlane_add', hf]
  have hkz : toPlane (k • z) = (k : ℝ) • toPlane z := toPlane_zsmul' k z
  have key : (1 / (n : ℝ)) • walkPoint p u - p.val.2 u • d =
      (1 - f) • ((1 / (n : ℝ)) • (toPlane (w.getVert j) - θ • toPlane z)) +
        f • ((1 / (n : ℝ)) • (toPlane (w.getVert (j + 1)) - θ • toPlane z)) := by
    rw [hnom, hwp, hkz]
    have hN : ((n : ℕ+) : ℝ) = (((n : ℕ+) : ℕ) : ℝ) := rfl
    rw [← hN]
    module
  have e1 := hw _ (SimpleGraph.Walk.getVert_mem_support w j) θ ⟨hθ0, hθ1⟩
  have e2 := hw _ (SimpleGraph.Walk.getVert_mem_support w (j + 1)) θ ⟨hθ0, hθ1⟩
  rw [key]
  have e3 := norm_convex_le (E := Fin 2 → ℝ) e1 e2 hf0 hf1
  simpa only [map_add, map_smul] using e3

end AhlbergHoffman.Strict.Improvement.ConcatRuleTrackingAux
