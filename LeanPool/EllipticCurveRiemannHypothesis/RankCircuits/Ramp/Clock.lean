/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
-- OAI.NumberTheory.EllipticRank: lazy smoothing schedule.

public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Ramp.Scale
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Ramp.Distribution

/-! # Time stamps and temperatures -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Ramp

open NSA Growth ScaleSeq Igneous

/-- The number `bits - Qbits 0 * 77` of starting steps. -/
def startSteps : ℕˢ := bits - Qbits 0 * 77

/-- The design schedule with `startSteps` targets and bias exponent from `Qbits 810`. -/
def schedule : Hy Design.Schedule :=
  ★[t:=startSteps, v:=Qbits 810](⟨t, Nat.clog 2 v⟩)

/-- The leaf tree of the design with `k` levels under the schedule. -/
def trees : ℕˢ ⟶ᵢ fixed Leaf.Tree :=
  ★[k:=bits, b:=schedule](Design.tree k b)

/-- The design tree at `steps` levels. -/
def tree : Hy Leaf.Tree := trees steps

/-- Offset of a leaf. -/
def stamp : ℕˢ ⟶ᵢ ℝˢ :=
  ★[k:=bits, m:=steps, b:=schedule, δ:=mesh](fun i => Design.stamp k b m i * δ)

/-- Temperature assigned to a bit with inclusion threshold x. -/
def temp : ℝˢ ⟶ᵢ ℝˢ :=
  ★[k:=bits, m:=steps, b:=schedule, δ:=mesh, g:=gain](
    fun x => g * Design.cdf k b m (x/δ))

theorem temp_eq (x : ℝˢ) :
    temp x = gain * ★[t:=tree,s:=stamp](t.avg (fun i => if s i ≤ x then 1 else 0)) := by
  unfold temp tree stamp trees
  have p := mesh_pos
  standardize with p
  simp only [Design.cdf, le_div_iff₀ p]

theorem stamp_bounds (i : ℕˢ) :
    0 ≤ stamp i ∧ stamp i ≤ W + cutoff := by
  have h : stamp i ≤ (steps + (2:ℝˢ)^bits) * mesh := by
    unfold stamp
    have p := mesh_pos.le
    standardize with p
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast Design.stamp_le ..) p
  constructor
  · unfold stamp; have p := mesh_pos
    standardize with p; positivity
  · rw [add_mul,mesh_exact] at h
    cash [steps_time]

theorem temp_bounds (x : ℝˢ) : 0 ≤ temp x ∧ temp x ≤ gain := by
  unfold temp; have p := gain_pos.le
  standardize with p
  constructor
  · exact mul_nonneg p (Design.cdf_bounds ..).1
  · exact mul_le_of_le_one_right p (Design.cdf_bounds ..).2

theorem temp_zero {x : ℝˢ} (h : x < 0) : temp x = 0 := by
  unfold temp; have p := mesh_pos
  standardize with p h
  beta_reduce
  rw [Design.cdf_zero _ _ _ (by cash), mul_zero]

theorem temp_full {x : ℝˢ} (h : W + cutoff ≤ x) : temp x = gain := by
  have h' : steps + (2:ℝˢ)^bits ≤ x/mesh := by
    rw [le_div_iff₀ mesh_pos,add_mul,mesh_exact]
    cash [steps_time]
  unfold temp; standardize with h'
  beta_reduce
  rw [Design.cdf_one _ _ _ h',mul_one]

theorem temp_mono {x y : ℝˢ} (h : x ≤ y) : temp x ≤ temp y := by
  have p := mesh_pos
  have q := gain_pos.le
  unfold temp; standardize with p q h
  exact mul_le_mul_of_nonneg_left (Design.cdf_mono _ _ _ (by cash)) q

private theorem rate (x y : ℝˢ) :
    (y-x+mesh)/gain =
    gain * ((y/mesh-x/mesh+1) / (2:ℝˢ)^bits) := by
  rw [← sub_div, ← div_self mesh_pos.ne', ← add_div, div_div,
    mul_comm mesh, mesh_exact, ← gain_sq, sq, ← div_div]
  rw [mul_div_cancel₀ _ gain_pos.ne']

theorem temp_upper {x y : ℝˢ} (h : x ≤ y) :
    temp y - temp x ≤ (y-x+mesh)/gain := by
  rw [rate]
  have hr : x/mesh ≤ y/mesh := by cash [mesh_pos]
  have q := gain_pos.le
  unfold temp; standardize with q hr
  beta_reduce
  rw [← mul_sub]
  apply mul_le_mul_of_nonneg_left _ q
  exact sub_le_iff_le_add'.mpr (Design.cdf_upper _ _ _ hr)

theorem temp_lower {x y : ℝˢ} (hx : cutoff ≤ x) (hy : y ≤ W) :
    (y-x-mesh)/gain ≤ temp y - temp x := by
  rw [show y-x-mesh = -(x-y+mesh) by ring, neg_div, rate]
  have rx : steps ≤ x/mesh := by cash [mesh_pos,steps_time]
  have ry : y/mesh ≤ (2:ℝˢ)^bits := by rwa [div_le_iff₀ mesh_pos, mesh_exact]
  have q := gain_pos.le
  unfold temp; standardize with q rx ry
  beta_reduce
  rw [← mul_sub, ← mul_neg]
  apply mul_le_mul_of_nonneg_left _ q
  rw [neg_le, neg_sub]
  exact sub_le_iff_le_add'.mpr (Design.cdf_lower _ _ _ rx ry)

end OAI.NumberTheory.RankCircuits.Ramp
