/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.BlockEncodingAux

/-! Translations of the replicated fields. -/

@[expose] public section

open MeasureTheory
open scoped NNReal

namespace AhlbergHoffman.Strict.Improvement.BlockEncodingConstruction

variable {μ : PlaneNorm} {f : FlatFace μ}

/-- The integer block containing a point in the first coordinate of the road frame. -/
noncomputable def spatialPhase (g : RoadGeometry f) (n : ℕ+) (L : ℕ) (x : Plane) : ℤ :=
  ⌊g.frame x 0 / ((blockLength L : ℝ) * (n : ℝ))⌋

theorem spatialPhase_translate (g : RoadGeometry f) (n : ℕ+) (L : ℕ) (hL : 0 < L)
    (k : ℤ) (z : ℤ × ℤ)
    (hz : toPlane z = ((k * blockLength L : ℤ) : ℝ) • ((n : ℝ) • directionA g)) (x : Plane) :
    spatialPhase g n L (x + toPlane z) = spatialPhase g n L x + k := by
  have hA : g.frame (directionA g) 0 = 1 := by
    simp [directionA, frameV, frameW]
  have hb : (blockLength L : ℝ) ≠ 0 := by
    simp only [blockLength, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast]
    exact mul_ne_zero (by norm_num) (by exact_mod_cast (Nat.ne_of_gt hL))
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast n.ne_zero
  have he : g.frame (x + toPlane z) 0 / ((blockLength L : ℝ) * (n : ℝ)) =
      g.frame x 0 / ((blockLength L : ℝ) * (n : ℝ)) + (k : ℝ) := by
    rw [hz, map_add, map_smul, map_smul]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hA, mul_one, Int.cast_mul]
    field_simp
  unfold spatialPhase
  rw [he, Int.floor_add_intCast]

theorem replica_shift (U : PrivateField) (b : ℤ) (phase : Plane → ℤ) (z : ℤ × ℤ) (k : ℤ)
    (hphase : ∀ x, phase (x + toPlane z) = phase x + k) (l : BlockLabel) (i : U.Index) :
    (replica U b phase).shift z (l, i) = (blockLabelShift (k * b) k l, U.shift z i) := by
  change (labelPerm b (phase (U.location (U.shift z i)) - phase (U.location i)) l, U.shift z i) = _
  rw [U.location_shift, hphase]
  simp only [add_sub_cancel_left]
  rfl

theorem decode_translate (F : Measure ℝ≥0) [IsProbabilityMeasure F] (U : PrivateField)
    (b : ℤ) (phase : Plane → ℤ) (z : ℤ × ℤ) (k : ℤ)
    (hphase : ∀ x, phase (x + toPlane z) = phase x + k)
    (q : Config × ((field F U b phase).Index → (field F U b phase).Sample)) :
    decode F U b phase (q.1 ∘ Bridge.edgeShift z, q.2 ∘ (field F U b phase).shift z) =
      ((q.1 ∘ Bridge.edgeShift z), fun l =>
        (((decode F U b phase q).2 (blockLabelShift (k * b) k l)).1 ∘ U.shift z,
          ((decode F U b phase q).2 (blockLabelShift (k * b) k l)).2 ∘ Bridge.edgeShift z)) := by
  refine Prod.ext ?_ ?_
  · rfl
  funext l
  apply Prod.ext
  · funext i
    change RoadFieldPair.right _ _ _ (q.2 (.inr ((replica U b phase).shift z (l, i)))) = _
    rw [replica_shift U b phase z k hphase]
    rfl
  · funext e
    change RoadFieldPair.left _ _ _ (q.2 (.inl ((replica (weights F) b phase).shift z (l, e)))) = _
    exact congrArg (fun j : (replica (weights F) b phase).Index =>
      RoadFieldPair.left (replica (weights F) b phase) (replica U b phase) (l, e) (q.2 (.inl j)))
      (replica_shift (weights F) b phase z k hphase l e)

theorem decode_merge (F : Measure ℝ≥0) [IsProbabilityMeasure F] (U : PrivateField)
    (b : ℤ) (phase : Plane → ℤ) (I : Set Plane)
    (q q' q'' : Config × ((field F U b phase).Index → (field F U b phase).Sample))
    (hω : ∀ e, edgeMidpoint e ∈ I → q''.1 e = q.1 e)
    (hω' : ∀ e, edgeMidpoint e ∉ I → q''.1 e = q'.1 e)
    (ha : ∀ i, (field F U b phase).location i ∈ I → q''.2 i = q.2 i)
    (ha' : ∀ i, (field F U b phase).location i ∉ I → q''.2 i = q'.2 i) :
    decode F U b phase q'' = mergeWorld I (decode F U b phase q) (decode F U b phase q') := by
  classical
  apply Prod.ext
  · funext e
    change q''.1 e = if edgeMidpoint e ∈ I then q.1 e else q'.1 e
    split_ifs with he
    · exact hω e he
    · exact hω' e he
  · funext l
    apply Prod.ext
    · funext i
      change RoadFieldPair.right _ _ _ (q''.2 (.inr (l, i))) =
        if U.location i ∈ I then ((decode F U b phase q).2 l).1 i
        else ((decode F U b phase q').2 l).1 i
      split_ifs with hi
      · rw [ha (.inr (l, i)) hi]; rfl
      · rw [ha' (.inr (l, i)) hi]; rfl
    · funext e
      change RoadFieldPair.left _ _ _ (q''.2 (.inl (l, e))) =
        if edgeMidpoint e ∈ I then ((decode F U b phase q).2 l).2 e
        else ((decode F U b phase q').2 l).2 e
      split_ifs with he
      · rw [ha (.inl (l, e)) he]; rfl
      · rw [ha' (.inl (l, e)) he]; rfl

end AhlbergHoffman.Strict.Improvement.BlockEncodingConstruction
