/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.PowPinCore
import LeanPool.FPPFluctuations.Lattice.Strip.Geometry
import LeanPool.FPPFluctuations.Lattice.Strip.PassageTime
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Walks

/-! Competitor comparisons and local triangle defects for strip walks with an allowance. -/

public section

open scoped NNReal ENNReal

namespace FPPLattice

open CurvatureVariance CurvatureVariance.Infra.FPP SimpleGraph

/-- A near-optimal strip walk can be compared with a walk to any terminal height. -/
theorem pow_direct_cost_le_terminal_competitor {n : ℕ} {ω : Config 1}
    {f : ℤ → ℝ} {k y : ℤ} {γ : (latticeGraph 1).Walk (vtx 0 k) (vtx n y)}
    {h : ℝ} (hnear : PowNearTerminal n ω f k y γ h) {z : ℤ}
    (p : (latticeGraph 1).Walk (vtx 0 k) (vtx n z)) (hp : IsStripWalk 0 n p) :
    (walkCost ω γ : ℝ) + f y ≤ (walkCost ω p : ℝ) + f z + h := by
  have ht : termCost n ω f (vtx 0 k) ≤
      (stripTime 0 n ω (vtx 0 k) (vtx n z) : EReal) + (f z : EReal) :=
    iInf_le _ z
  have hp' : (stripTime 0 n ω (vtx 0 k) (vtx n z) : EReal) ≤
      ((walkCost ω p : ℝ) : EReal) := by
    rw [← ENNReal.coe_toReal, EReal.coe_ennreal_toReal ENNReal.coe_ne_top]
    exact EReal.coe_ennreal_le_coe_ennreal_iff.mpr (stripTime_le_walkCost 0 n ω p hp)
  have hc := ht.trans (add_le_add hp' (le_refl (f z : EReal)))
  have hb := hnear.2.trans (add_le_add hc (le_refl (h : EReal)))
  rw [← EReal.coe_add, ← EReal.coe_add] at hb
  exact EReal.coe_le_coe_iff.mp hb

private theorem pow_direct_isStripWalk_left {n : ℕ} {u v w : Vertex 1}
    (p : (latticeGraph 1).Walk u v) (q : (latticeGraph 1).Walk v w)
    (h : IsStripWalk 0 n (p.append q)) : IsStripWalk 0 n p := by
  intro d hd
  apply h d
  rw [Walk.darts_append]
  exact List.mem_append_left _ hd

private theorem pow_direct_isStripWalk_right {n : ℕ} {u v w : Vertex 1}
    (p : (latticeGraph 1).Walk u v) (q : (latticeGraph 1).Walk v w)
    (h : IsStripWalk 0 n (p.append q)) : IsStripWalk 0 n q := by
  intro d hd
  apply h d
  rw [Walk.darts_append]
  exact List.mem_append_right _ hd

/-- Every portion between two cuts of a near-minimizing strip walk has the same allowance.
The terminal price cancels because the replacement keeps the terminal vertex. -/
theorem pow_direct_middle_cost_le_stripTime {n : ℕ} {ω : Config 1} {f : ℤ → ℝ}
    {k y : ℤ} {a b : Vertex 1} {h : ℝ}
    (pre : (latticeGraph 1).Walk (vtx 0 k) a) (mid : (latticeGraph 1).Walk a b)
    (post : (latticeGraph 1).Walk b (vtx n y))
    (hnear : PowNearTerminal n ω f k y ((pre.append mid).append post) h) :
    (walkCost ω mid : ℝ) ≤ (stripTime 0 n ω a b).toReal + h := by
  have hl := pow_direct_isStripWalk_left _ _ hnear.1
  have hpre := pow_direct_isStripWalk_left _ _ hl
  have hmid := pow_direct_isStripWalk_right _ _ hl
  have hpost := pow_direct_isStripWalk_right _ _ hnear.1
  have hfin := (stripTime_le_walkCost 0 n ω mid hmid).trans_lt ENNReal.coe_lt_top
  suffices hh : ENNReal.ofReal ((walkCost ω mid : ℝ) - h) ≤ stripTime 0 n ω a b by
    have hh' := ENNReal.toReal_mono hfin.ne hh
    rw [ENNReal.toReal_ofReal'] at hh'
    linarith only [(le_max_left ((walkCost ω mid : ℝ) - h) 0).trans hh']
  refine le_iInf₂ fun q hq => ?_
  have hcmp := pow_direct_cost_le_terminal_competitor hnear ((pre.append q).append post)
    ((hpre.append hq).append hpost)
  simp only [walkCost_append, NNReal.coe_add] at hcmp
  rw [← ENNReal.ofReal_coe_nnreal]
  exact ENNReal.ofReal_le_ofReal (by linarith only [hcmp])

/-- The triangle defect at three ordered vertices is bounded by the allowance and their
passage-time errors. In a nested comparison the middle vertex is the endpoint of the
contained displacement. In an opposite-side comparison it is the common starting center. -/
theorem pow_direct_triangle_of_passageTime_bounds {n : ℕ} {ω : Config 1} {f : ℤ → ℝ}
    {k y : ℤ} {a b c : Vertex 1} {h E : ℝ} (μ : PtNorm 1)
    (pre : (latticeGraph 1).Walk (vtx 0 k) a) (left : (latticeGraph 1).Walk a b)
    (right : (latticeGraph 1).Walk b c) (post : (latticeGraph 1).Walk c (vtx n y))
    (hnear : PowNearTerminal n ω f k y ((pre.append (left.append right)).append post) h)
    (hle₁ : μ.val (point b - point a) ≤ (passageTime ω a b : ℝ) + E)
    (hle₂ : μ.val (point c - point b) ≤ (passageTime ω b c : ℝ) + E)
    (hle₃ : (stripTime 0 n ω a c).toReal ≤ μ.val (point c - point a) + E) :
    μ.val (point b - point a) + μ.val (point c - point b) - μ.val (point c - point a) ≤ 3 * E +
        h := by
  have h₁ : (passageTime ω a b : ℝ) ≤ walkCost ω left := by
    exact_mod_cast CurvatureVariance.Infra.FPP.passageTime_le_walkCost ω left
  have h₂ : (passageTime ω b c : ℝ) ≤ walkCost ω right := by
    exact_mod_cast CurvatureVariance.Infra.FPP.passageTime_le_walkCost ω right
  have h₃ := pow_direct_middle_cost_le_stripTime pre (left.append right) post hnear
  rw [walkCost_append, NNReal.coe_add] at h₃
  linarith only [hle₁, hle₂, hle₃, h₁, h₂, h₃]

private theorem pow_direct_exists_walk_cuts {u v : Vertex 1}
    (γ : (latticeGraph 1).Walk u v) (i j k : ℕ) (hij : i ≤ j) (hjk : j ≤ k) :
    ∃ (pre : (latticeGraph 1).Walk u (γ.getVert i))
      (left : (latticeGraph 1).Walk (γ.getVert i) (γ.getVert j))
      (right : (latticeGraph 1).Walk (γ.getVert j) (γ.getVert k))
      (post : (latticeGraph 1).Walk (γ.getVert k) v),
      (pre.append (left.append right)).append post = γ := by
  let tail := γ.drop i
  have hj : tail.getVert (j - i) = γ.getVert j := by
    rw [Walk.drop_getVert, Nat.add_sub_of_le hij]
  let rest := tail.drop (j - i)
  have hk : rest.getVert (k - j) = γ.getVert k := by
    rw [Walk.drop_getVert, Walk.drop_getVert, ← Nat.add_assoc, Nat.add_sub_of_le hij,
      Nat.add_sub_of_le hjk]
  refine ⟨γ.take i, (tail.take (j - i)).copy rfl hj,
    (rest.take (k - j)).copy hj hk, (rest.drop (k - j)).copy hk rfl, ?_⟩
  rw [← Walk.append_assoc, ← Walk.append_assoc, Walk.append_copy_copy, rest.append_take_drop_eq]
  change ((γ.take i).append (((tail.take (j - i)).copy rfl hj).append
    ((tail.drop (j - i)).copy hj rfl))) = γ
  rw [Walk.append_copy_copy, tail.append_take_drop_eq, Walk.copy_rfl_rfl, γ.append_take_drop_eq]

/-- Local triangle control for three vertices given by indices in the original walk. -/
theorem pow_direct_triangle_of_passageTime_bounds_at_indices
    {n : ℕ} {ω : Config 1} {f : ℤ → ℝ} {a b : ℤ} {h E : ℝ} (μ : PtNorm 1)
    (γ : (latticeGraph 1).Walk (vtx 0 a) (vtx n b))
    (hnear : PowNearTerminal n ω f a b γ h) (i j k : ℕ) (hij : i ≤ j) (hjk : j ≤ k)
    (hle₁ : μ.val (point (γ.getVert j) - point (γ.getVert i)) ≤
      (passageTime ω (γ.getVert i) (γ.getVert j) : ℝ) + E)
    (hle₂ : μ.val (point (γ.getVert k) - point (γ.getVert j)) ≤
      (passageTime ω (γ.getVert j) (γ.getVert k) : ℝ) + E)
    (hle₃ : (stripTime 0 n ω (γ.getVert i) (γ.getVert k)).toReal ≤
      μ.val (point (γ.getVert k) - point (γ.getVert i)) + E) :
    μ.val (point (γ.getVert j) - point (γ.getVert i)) +
      μ.val (point (γ.getVert k) - point (γ.getVert j)) -
      μ.val (point (γ.getVert k) - point (γ.getVert i)) ≤ 3 * E + h := by
  obtain ⟨pre, left, right, post, hcuts⟩ := pow_direct_exists_walk_cuts γ i j k hij hjk
  rw [← hcuts] at hnear
  exact pow_direct_triangle_of_passageTime_bounds μ pre left right post hnear hle₁ hle₂ hle₃

end FPPLattice
