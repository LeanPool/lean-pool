/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.BlockWalk
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.MeanPassageLipschitzAuxBasic

/-!
# Helpers for `blockRoadA`: connectors, default blocks, selected nodes

Source: Part V, Section 9.5. Deterministic facts used to assemble the admissible road of the block
walks.

* a family `connWalk` of lattice walks, empty from a vertex to itself, and a default block of
positive length (the data of
  the shared description of the output rule, which only serve the null event);
* if the selected block walk `blockWalk π L φ m x` exists, the canonical primary nodes at the
selected ends `t_m, t_{m+1}`
  exist (the walk is a concatenation of columns, or the alternative path of the selected cut pair);
* arithmetic of the covariance: a lattice vector `D n i A` is a lattice vector `n (k b) A` for `D =
b c`, `k = i c`.
-/

@[expose] public section

open MeasureTheory
open scoped NNReal ENNReal

namespace AhlbergHoffman.Strict.Improvement.BlockRoadAAux

variable {P : Measure Config} [IsProbabilityMeasure P] {μ : PlaneNorm} {f : FlatFace μ}
  {g : RoadGeometry f} {n : ℕ+}

/-! ### Connectors and default blocks -/

/-- A lattice walk between any two vertices, empty from a vertex to itself. -/
noncomputable def connWalk (a b : ℤ × ℤ) : grid.Walk a b :=
  if h : a = b then h ▸ SimpleGraph.Walk.nil
  else (AhlbergHoffman.Strict.Improvement.MeanPassageLipschitz.grid_reachable a b).some

theorem connWalk_self_length (a : ℤ × ℤ) : (connWalk a a).length = 0 := by
  simp [connWalk]

/-- A default block walk: one edge. -/
def defaultBlock : AnyWalk :=
  ⟨(0, 0), (1, 0), SimpleGraph.Walk.cons (by simp [grid]) SimpleGraph.Walk.nil⟩

theorem defaultBlock_length : 1 ≤ defaultBlock.length := by
  simp [defaultBlock, AnyWalk.length]

/-! ### The primary nodes at the selected ends of an existing block walk -/

/-- A nonempty concatenation of columns has its first and last columns. -/
theorem chainWalk_ends {fw : ℤ → Option AnyWalk} {t : ℤ} {k : ℕ} {w : AnyWalk}
    (h : chainWalk fw t k = some w) :
    0 < k ∧ (∃ u, fw t = some u) ∧ ∃ v, fw (t + (k : ℤ) - 1) = some v := by
  induction k generalizing w with
  | zero => simp [chainWalk] at h
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · refine ⟨by omega, ⟨w, by simpa [chainWalk] using h⟩, ⟨w, ?_⟩⟩
      simpa [chainWalk] using h
    · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      change (chainWalk fw t (k' + 1)).bind
        (fun u => (fw (t + ((k' + 1 : ℕ) : ℤ))).bind fun v => u.append? v) = some w at h
      obtain ⟨u, hu, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨v, hv, -⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨-, hf, -⟩ := ih hu
      refine ⟨by omega, hf, v, ?_⟩
      rw [show t + ((k' + 1 + 1 : ℕ) : ℤ) - 1 = t + ((k' + 1 : ℕ) : ℤ) by push_cast; ring]
      exact hv

section Nodes

variable {π : RoadPair P g n} {L : ℕ} {φ : ℝ} {x : World π.U BlockLabel}

theorem longPortionWalk_nodes {j : ℤ} {w : AnyWalk} (h : longPortionWalk π L φ j x = some w) :
    (∃ a, primaryNode π L φ j x = some a) ∧ ∃ b, primaryNode π L φ (j + 1) x = some b := by
  unfold longPortionWalk at h
  rcases ha : primaryNode π L φ j x with _ | a <;> rcases hb : primaryNode π L φ (j + 1) x with _ |
    b <;>
    simp [ha, hb] at h ⊢

theorem rowWalk_nodes {j : ℤ} {upper : Bool} {w : AnyWalk} (h : rowWalk π L φ j upper x = some w) :
    (∃ a, primaryNode π L φ j x = some a) ∧ ∃ b, primaryNode π L φ (j + 1) x = some b := by
  unfold rowWalk at h
  rcases ha : primaryNode π L φ j x with _ | a <;> rcases hb : primaryNode π L φ (j + 1) x with _ |
    b <;>
    simp [ha, hb] at h ⊢

theorem columnWalk_nodes {j : ℤ} {w : AnyWalk} (h : columnWalk π L φ j x = some w) :
    (∃ a, primaryNode π L φ j x = some a) ∧ ∃ b, primaryNode π L φ (j + 1) x = some b := by
  unfold columnWalk at h
  split_ifs at h
  · exact longPortionWalk_nodes h
  · exact rowWalk_nodes h
  · exact rowWalk_nodes h

theorem offerBlockWalk_nodes {m : ℤ} {c : Fin 4} {w : AnyWalk} (h : offerBlockWalk π L φ m c x =
  some w) :
    (∃ a, primaryNode π L φ (pairEnds L m c).1 x = some a) ∧
      ∃ b, primaryNode π L φ (pairEnds L m c).2 x = some b := by
  unfold offerBlockWalk at h
  rcases ha : primaryNode π L φ (pairEnds L m c).1 x with _ | a <;>
    rcases hb : primaryNode π L φ (pairEnds L m c).2 x with _ | b <;>
    rcases hc : offerNode π L φ m c ((pairEnds L m c).1 + 1) x with _ | c₁ <;>
    rcases hd : offerNode π L φ m c ((pairEnds L m c).2 - 1) x with _ | d₁ <;>
    simp [ha, hb, hc, hd] at h ⊢

theorem primaryBlockWalk_nodes {m : ℤ} {w : AnyWalk} (h : primaryBlockWalk π L φ m x = some w) :
    (∃ a, primaryNode π L φ (selectedEnd π L φ m x) x = some a) ∧
      ∃ b, primaryNode π L φ (selectedEnd π L φ (m + 1) x) x = some b := by
  unfold primaryBlockWalk at h
  obtain ⟨hk, ⟨u, hu⟩, ⟨v, hv⟩⟩ := chainWalk_ends h
  refine ⟨(columnWalk_nodes hu).1, ?_⟩
  have hpos : 0 < (selectedEnd π L φ (m + 1) x - selectedEnd π L φ m x).toNat := hk
  have he : selectedEnd π L φ m x + (((selectedEnd π L φ (m + 1) x - selectedEnd π L φ m x).toNat :
    ℕ) : ℤ) - 1 + 1 =
      selectedEnd π L φ (m + 1) x := by omega
  have := (columnWalk_nodes hv).2
  rwa [he] at this

/-- If the selected block walk exists, the canonical primary nodes at both selected ends exist. -/
theorem blockWalk_nodes {m : ℤ} {w : AnyWalk} (h : blockWalk π L φ m x = some w) :
    (∃ a, primaryNode π L φ (selectedEnd π L φ m x) x = some a) ∧
      ∃ b, primaryNode π L φ (selectedEnd π L φ (m + 1) x) x = some b := by
  rcases blockWalk_eq_primary_or_offer π L φ m x with h' | h'
  · rw [h'] at h
    exact primaryBlockWalk_nodes h
  · rw [h'] at h
    have h1 := offerBlockWalk_nodes h
    have h2 := pairEnds_selectedPair π L φ m x
    rw [Prod.ext_iff] at h2
    rw [h2.1, h2.2] at h1
    exact h1

end Nodes

/-! ### Arithmetic of the covariance -/

theorem toPlane_nsmul (m : ℕ) (z : ℤ × ℤ) : toPlane (m • z) = (m : ℝ) • toPlane z := by
  ext i
  fin_cases i <;> simp [toPlane]

/-- A lattice vector `D n i A` is a lattice vector `n (k b) A` with `k b = i D`, for `b ∣ D` (`k = i
D / b`).
-/
theorem cov_shift {A : Plane} {D n : ℕ+} {bL : ℤ} (hb : 0 < bL) (hDb : bL.toNat ∣ (D : ℕ)) (i : ℤ)
    (z : ℤ × ℤ) (hz : toPlane z = ((D * n : ℕ+) : ℝ) • ((i : ℝ) • A)) :
    ∃ k : ℤ, k * bL = i * (D : ℤ) ∧ i * (D : ℤ) / bL = k ∧
      toPlane z = ((k * bL : ℤ) : ℝ) • ((n : ℝ) • A) := by
  obtain ⟨c, hc⟩ := hDb
  have hbL : ((bL.toNat : ℕ) : ℤ) = bL := Int.toNat_of_nonneg hb.le
  have hD : (D : ℤ) = bL * c := by
    rw [← hbL]
    exact_mod_cast hc
  have hk : (i * c) * bL = i * (D : ℤ) := by rw [hD]; ring
  refine ⟨i * c, hk, ?_, ?_⟩
  · rw [hD, show i * (bL * (c : ℤ)) = bL * (i * c) by ring]
    exact Int.mul_ediv_cancel_left _ hb.ne'
  · have hkR : (((i * c) * bL : ℤ) : ℝ) = (i : ℝ) * (D : ℝ) := by exact_mod_cast hk
    rw [hz, smul_smul, smul_smul, hkR]
    congr 1
    push_cast
    ring

/-- An edge whose scaled midpoint lies in a set meets the set at the point `t = 1/2` of the segment
of its endpoints.
-/
theorem mem_edgeSet_of_midpoint (s : ℝ) (tube : Set Plane) (e : Edge) (h : s • edgeMidpoint e ∈
  tube) :
    ∃ x y : ℤ × ℤ, e.val = s(x, y) ∧ ∃ t : unitInterval,
      s • ((1 - (t : ℝ)) • toPlane x + (t : ℝ) • toPlane y) ∈ tube := by
  obtain ⟨x, y, hxy⟩ : ∃ x y : ℤ × ℤ, e.val = s(x, y) := by
    induction h : e.val using Sym2.ind with
    | _ x y => exact ⟨x, y, rfl⟩
  refine ⟨x, y, hxy, ⟨1 / 2, by norm_num, by norm_num⟩, ?_⟩
  have hm : edgeMidpoint e = midpoint ℝ (toPlane x) (toPlane y) := by
    unfold edgeMidpoint
    rw [hxy, Sym2.lift_mk]
  rw [hm, midpoint_eq_smul_add] at h
  convert h using 2
  simp only [invOf_eq_inv]
  module

end AhlbergHoffman.Strict.Improvement.BlockRoadAAux
