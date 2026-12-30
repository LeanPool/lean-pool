/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.BlockWalk
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.ConcatenatedWalk

/-! Deterministic concatenation of blocks with constant-clock connectors. -/

@[expose] public section

open Filter Set
open scoped Topology

namespace AhlbergHoffman.Strict.Improvement.BlockRuleExistsAux

theorem concatenate (W : ℤ → AnyWalk) (T : ℤ → ℤ) (θ : ℤ → ℝ → ℝ)
    (conn : ∀ a b : ℤ × ℤ, grid.Walk a b) (D : ℕ+)
    (hlen : ∀ m, 1 ≤ (W m).length)
    (hc : ∀ m, ContinuousOn (θ m) (Icc (0 : ℝ) ((W m).length : ℝ)))
    (hm : ∀ m, MonotoneOn (θ m) (Icc (0 : ℝ) ((W m).length : ℝ)))
    (hzero : ∀ m, θ m 0 = (T m : ℝ))
    (hend : ∀ m, θ m ((W m).length : ℝ) = (T (m + 1) : ℝ))
    (hinc : ∀ m, T m < T (m + 1))
    (htop : Tendsto (fun m => (T m : ℝ) / (D : ℝ)) atTop atTop)
    (hbot : Tendsto (fun m => (T m : ℝ) / (D : ℝ)) atBot atBot) :
    ∃ (p : ParametrizedWalk) (k : ℤ) (idx : ℤ → ℤ),
      idx 0 = 0 ∧
      (∀ m, idx (m + 1) = idx m + ((conn (W (m - 1)).finish (W m).start).length : ℤ) + ((W
        m).length : ℤ)) ∧
      (∀ (m : ℤ) (i : ℕ), i ≤ (conn (W (m - 1)).finish (W m).start).length →
        p.val.1 (idx m + (i : ℤ) + k) = (conn (W (m - 1)).finish (W m).start).getVert i) ∧
      (∀ (m : ℤ) (i : ℕ), i ≤ (W m).length →
        p.val.1 (idx m + ((conn (W (m - 1)).finish (W m).start).length : ℤ) + (i : ℤ) + k) =
          (W m).2.2.getVert i) ∧
      (∀ (m : ℤ) (y : ℝ), 0 ≤ y → y ≤ ((conn (W (m - 1)).finish (W m).start).length : ℝ) →
        p.val.2 (((idx m + k : ℤ) : ℝ) + y) = (T m : ℝ) / (D : ℝ)) ∧
      (∀ (m : ℤ) (y : ℝ), 0 ≤ y → y ≤ ((W m).length : ℝ) →
        p.val.2 (((idx m + ((conn (W (m - 1)).finish (W m).start).length : ℤ) + k : ℤ) : ℝ) + y) =
          θ m y / (D : ℝ)) := by
  let C m := conn (W (m - 1)).finish (W m).start
  let v m := (W (m - 1)).finish
  let Γ (m : ℤ) : grid.Walk (v m) (v (m + 1)) :=
    ((C m).append (W m).2.2).copy rfl (by dsimp only [v]; rw [show m + 1 - 1 = m by omega]; rfl)
  have hΓ m : (Γ m).length = (C m).length + (W m).length := by
    dsimp only [Γ, C, AnyWalk.start, AnyWalk.finish, AnyWalk.length]
    erw [SimpleGraph.Walk.length_copy, SimpleGraph.Walk.length_append]
  let l : ℤ → ℕ+ := fun m => ⟨(Γ m).length, by rw [hΓ]; have := hlen m; omega⟩
  let idx := Roads.blockStart l
  have hi m : idx (m + 1) = idx m + ((Γ m).length : ℤ) := Roads.blockStart_add_one l m
  let η m y := θ m (max (y - ((C m).length : ℝ)) 0) / (D : ℝ)
  have hD : (0 : ℝ) < D := by exact_mod_cast D.pos
  have hmap m : MapsTo (fun y : ℝ => max (y - ((C m).length : ℝ)) 0)
      (Icc 0 ((Γ m).length : ℝ)) (Icc 0 ((W m).length : ℝ)) := by
    intro y hy
    rw [hΓ, Nat.cast_add] at hy
    exact ⟨le_max_right _ _, max_le (by linarith [hy.2]) (Nat.cast_nonneg _)⟩
  have hη0 m : η m 0 = (T m : ℝ) / (D : ℝ) := by
    dsimp [η]
    rw [max_eq_right (by have := Nat.cast_nonneg (α := ℝ) (C m).length; linarith), hzero]
  have hη1 m : η m ((Γ m).length : ℝ) = (T (m + 1) : ℝ) / (D : ℝ) := by
    dsimp [η]
    rw [hΓ, Nat.cast_add, add_sub_cancel_left, max_eq_left (Nat.cast_nonneg _), hend]
  obtain ⟨p, k, hv, ht⟩ := concatenatedWalk_exists v Γ idx (Roads.blockStart_zero l) hi η
    (fun m => ((hc m).comp ((continuous_id.sub continuous_const).max continuous_const).continuousOn
      (hmap m)).div_const _)
    (fun m x hx y hy hxy => div_le_div_of_nonneg_right
      (hm m (hmap m hx) (hmap m hy) (max_le_max_right 0 (sub_le_sub_right hxy _))) hD.le)
    (fun m => (hη1 m).trans (hη0 (m + 1)).symm)
    (fun m => by rw [hη0, hη1]; exact div_lt_div_of_pos_right (by exact_mod_cast hinc m) hD)
    (by simpa only [hη0] using htop) (by simpa only [hη0] using hbot)
  refine ⟨p, k, idx, Roads.blockStart_zero l, ?_, ?_, ?_, ?_, ?_⟩
  · intro m
    rw [hi, hΓ, Nat.cast_add]
    exact (add_assoc _ _ _).symm
  · intro m i hi'
    rw [hv m i (by rw [hΓ]; change i ≤ (C m).length at hi'; omega)]
    dsimp only [Γ, C, AnyWalk.start, AnyWalk.finish]
    erw [SimpleGraph.Walk.getVert_copy, SimpleGraph.Walk.getVert_append', ite_eq_left hi']
  · intro m i hi'
    have hv' := hv m ((C m).length + i) (by rw [hΓ]; omega)
    rw [Nat.cast_add, ← add_assoc] at hv'
    rw [hv']
    dsimp only [Γ, C, AnyWalk.start, AnyWalk.finish]
    erw [SimpleGraph.Walk.getVert_copy]
    erw [SimpleGraph.Walk.getVert_append]
    rw [ite_eq_right (by omega), Nat.add_sub_cancel_left]
  · intro m y hy0 hy1
    rw [ht m y hy0 (by rw [hΓ, Nat.cast_add]; linarith [Nat.cast_nonneg (α := ℝ) (W m).length])]
    dsimp [η]
    rw [max_eq_right (by linarith), hzero]
  · intro m y hy0 hy1
    have he : (((idx m + ((C m).length : ℤ) + k : ℤ) : ℝ) + y) =
        (((idx m + k : ℤ) : ℝ) + (((C m).length : ℝ) + y)) := by push_cast; ring
    rw [he, ht m _ (by positivity) (by rw [hΓ, Nat.cast_add]; linarith)]
    dsimp [η]
    rw [add_sub_cancel_left, max_eq_left hy0]

end AhlbergHoffman.Strict.Improvement.BlockRuleExistsAux
