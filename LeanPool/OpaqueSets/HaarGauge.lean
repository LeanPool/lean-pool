/-
Copyright (c) 2026 The-Anh Vu-Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The-Anh Vu-Le
-/

/-
Modified from vltanh/lean4-opaque-sets for Lean Pool.
-/

module

public import LeanPool.OpaqueSets.HaarProjection

/-! The quotient norm of a linear projection in Euclidean coordinates. -/

@[expose] public section

namespace OpaqueSets

open Set Metric MeasureTheory
open scoped InnerProductSpace

/-- The offset gauge and the orthogonal minimum-norm representative of each fiber. -/
structure EuclideanOffsetGauge {d m : ℕ} (L : Space d →ₗ[ℝ] Space m) where
  /-- Coordinates giving the norm of the minimum-norm lift. -/
  gauge : Space m ≃L[ℝ] Space m
  /-- The linear lift into the orthogonal complement of the kernel. -/
  lift : Space m →ₗ[ℝ] Space d
  /-- The offset map sends the lift back to the given offset. -/
  right_inv : ∀ y, L (lift y) = y
  /-- The lifted vector and its gauge representative have the same norm. -/
  norm_lift : ∀ y, ‖lift y‖ = ‖gauge y‖
  /-- Adding a kernel vector increases the squared norm by its own squared norm. -/
  pythagoras : ∀ y v, L v = 0 → ‖lift y + v‖ ^ 2 = ‖lift y‖ ^ 2 + ‖v‖ ^ 2

/-- Construct the gauge and the minimum-norm lift for a surjective offset map. -/
noncomputable def euclideanOffsetGauge {d m : ℕ} (L : Space d →ₗ[ℝ] Space m)
    (hs : Function.Surjective L) : EuclideanOffsetGauge L := by
  let K := LinearMap.ker L
  let P := Kᗮ
  let A := L.comp P.subtype
  have hb : Function.Bijective A := by
    constructor
    · intro x y h
      have hk : (x : Space d) - y ∈ K := by
        change L ((x : Space d) - y) = 0
        rw [map_sub, sub_eq_zero]
        exact h
      have hp : (x : Space d) - y ∈ Kᗮ := P.sub_mem x.property y.property
      exact Subtype.ext (sub_eq_zero.mp (inner_self_eq_zero.mp
        (Submodule.inner_right_of_mem_orthogonal hk hp)))
    · intro y
      obtain ⟨x, hx⟩ := hs y
      refine ⟨⟨x - K.starProjection x, K.sub_starProjection_mem_orthogonal x⟩,?_⟩
      change L (x - K.starProjection x) = y
      have hk : L (K.starProjection x) = 0 := K.starProjection_apply_mem x
      rw [map_sub, hk, sub_zero, hx]
  let T := LinearEquiv.ofBijective A hb
  have hdim : Module.finrank ℝ P = m := T.finrank_eq.trans (finrank_euclideanSpace_fin)
  let U := ((stdOrthonormalBasis ℝ P).reindex (finCongr hdim)).repr
  refine { gauge := (T.symm.trans U.toLinearEquiv).toContinuousLinearEquiv,
           lift := P.subtype.comp T.symm.toLinearMap,
           right_inv := fun y => T.apply_symm_apply y,
           norm_lift := fun y => (U.norm_map (T.symm y)).symm,
           pythagoras := ?_ }
  intro y v hv
  have horth := Submodule.inner_left_of_mem_orthogonal (show v ∈ K from hv) (T.symm y).property
  change ‖(↑(T.symm y) : Space d) + v‖ ^ 2 = ‖(↑(T.symm y) : Space d)‖ ^ 2 + ‖v‖ ^ 2
  simpa only [pow_two] using norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth

theorem EuclideanOffsetGauge.image_closedBall {d m : ℕ} {L : Space d →ₗ[ℝ] Space m}
    (G : EuclideanOffsetGauge L) :
    L '' closedBall 0 1 = G.gauge ⁻¹' closedBall 0 1 := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    let v := x - G.lift (L x)
    have hz : L v = 0 := by simp [v, G.right_inv]
    have hp := G.pythagoras (L x) v hz
    rw [show G.lift (L x) + v = x by dsimp [v]; abel, G.norm_lift] at hp
    have hn : ‖x‖ ≤ 1 := by simpa only [mem_closedBall, dist_zero_right] using hx
    rw [Set.mem_preimage, mem_closedBall, dist_zero_right]
    apply (sq_le_sq₀ (norm_nonneg _) (zero_le_one : (0 : ℝ) ≤ 1)).mp
    rw [one_pow]
    exact (le_add_of_nonneg_right (sq_nonneg ‖v‖)).trans
      (hp.symm.le.trans (by simpa using pow_le_pow_left₀ (norm_nonneg x) hn 2))
  · intro hy
    refine ⟨G.lift y,?_, G.right_inv y⟩
    rw [Set.mem_preimage, mem_closedBall, dist_zero_right] at hy
    rw [mem_closedBall, dist_zero_right, G.norm_lift]
    exact hy

/-- Orthogonal frame coordinates. Its rows are the transposes of the sampled columns. -/
noncomputable def haarFrameCoordinates {d : ℕ} (Q : FrameOrthogonal d) :
    Space d ≃ₗᵢ[ℝ] Space d :=
  Unitary.linearIsometryEquiv
    ⟨Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) (Q⁻¹).val, by
      constructor
      · rw [← map_star, ← map_mul, (Q⁻¹).property.1, map_one]
      · rw [← map_star, ← map_mul, (Q⁻¹).property.2, map_one]⟩

theorem haarFrameCoordinates_apply {d : ℕ} (Q : FrameOrthogonal d) (x : Space d) (i : Fin d) :
    haarFrameCoordinates Q x i = ∑ j, Q.val j i * x j := by
  change (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) (Q⁻¹).val x).ofLp i = _
  rw [Matrix.ofLp_toEuclideanCLM]
  have h : (Q⁻¹).val = Q.val.transpose := by
    change star Q.val = _
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
  rw [h]
  rfl

private theorem haarFrameCoordinates_ofLp {d : ℕ} (Q : FrameOrthogonal d) (x : Space d) :
    (haarFrameCoordinates Q x).ofLp = Q.val.transpose.mulVec x.ofLp :=
  funext (haarFrameCoordinates_apply Q x)

theorem haarFrameCoordinates_mul {d : ℕ} (R Q : FrameOrthogonal d) (x : Space d) :
    haarFrameCoordinates (R * Q) x = haarFrameCoordinates Q (haarFrameCoordinates R x) := by
  apply WithLp.ofLp_injective 2
  rw [haarFrameCoordinates_ofLp, haarFrameCoordinates_ofLp Q, haarFrameCoordinates_ofLp R]
  change (R.val * Q.val).transpose.mulVec x.ofLp =
    Q.val.transpose.mulVec (R.val.transpose.mulVec x.ofLp)
  rw [Matrix.transpose_mul, Matrix.mulVec_mulVec]

theorem haarFrameCoordinates_symm_apply {d : ℕ} (Q : FrameOrthogonal d) (x : Space d) (i : Fin d) :
    (haarFrameCoordinates Q).symm x i = ∑ j, Q.val i j * x j := by
  let y : Space d := WithLp.toLp 2 (Q.val.mulVec x.ofLp)
  have h : haarFrameCoordinates Q y = x := by
    apply WithLp.ofLp_injective 2
    rw [haarFrameCoordinates_ofLp]
    change Q.val.transpose.mulVec (Q.val.mulVec x.ofLp) = x.ofLp
    rw [Matrix.mulVec_mulVec, show Q.val.transpose * Q.val = 1 from Q.property.1,
      Matrix.one_mulVec]
  exact congrArg (fun z : Space d => z i) ((haarFrameCoordinates Q).symm_apply_eq.mpr h.symm)

/-- The first and last frame coordinate blocks. -/
noncomputable def offsetBlock {m : ℕ} (x : Space (m + 2)) : Space m :=
  WithLp.toLp 2 (fun i => x (Fin.castAdd 2 i))

/-- The last two coordinates in a frame decomposition. -/
noncomputable def planeBlock {m : ℕ} (x : Space (m + 2)) : Space 2 :=
  WithLp.toLp 2 (fun i => x (Fin.natAdd m i))

/-- Combine an offset and a planar coordinate vector in the frame. -/
noncomputable def frameJoin {m : ℕ} (y : Space m) (z : Space 2) : Space (m + 2) :=
  WithLp.toLp 2 (Fin.append (fun i => y i) (fun j => z j))

@[simp] theorem offsetBlock_join {m : ℕ} (y : Space m) (z : Space 2) :
    offsetBlock (frameJoin y z) = y := by
  ext i
  exact Fin.append_left ..

@[simp] theorem planeBlock_join {m : ℕ} (y : Space m) (z : Space 2) :
    planeBlock (frameJoin y z) = z := by
  ext i
  exact Fin.append_right ..

theorem frameJoin_blocks {m : ℕ} (x : Space (m + 2)) :
    frameJoin (offsetBlock x) (planeBlock x) = x := by
  ext i
  obtain ⟨j, rfl⟩ := (finSumFinEquiv : Fin m ⊕ Fin 2 ≃ _).surjective i
  cases j <;> simp [PiLp.toLp_apply, frameJoin, offsetBlock, planeBlock]

theorem haarOffsetMap_eq {m : ℕ} (Q : FrameOrthogonal (m + 2)) (a : Fin (m + 2) → ℝ)
    (ha : ∀ i, 0 < a i) (x : Space (m + 2)) :
    haarOffsetMap Q a x = offsetBlock (haarFrameCoordinates Q (baseEquiv a ha x)) := by
  ext i
  change (haarOffsetMap Q a x).ofLp i =
    (haarFrameCoordinates Q (baseEquiv a ha x)).ofLp (Fin.castAdd 2 i)
  rw [haarFrameCoordinates_apply]
  change (∑ j, (Q.val j (Fin.castAdd 2 i) * a j) * x j) =
    ∑ j, Q.val j (Fin.castAdd 2 i) * (a j * x j)
  simp only [mul_assoc]

theorem haarOffsetMap_surjective {m : ℕ} (Q : FrameOrthogonal (m + 2)) (a : Fin (m + 2) → ℝ)
    (ha : ∀ i, 0 < a i) : Function.Surjective (haarOffsetMap Q a) := by
  intro y
  refine ⟨(baseEquiv a ha).symm ((haarFrameCoordinates Q).symm (frameJoin y 0)),?_⟩
  rw [haarOffsetMap_eq Q a ha, LinearEquiv.apply_symm_apply, LinearIsometryEquiv.apply_symm_apply,
    offsetBlock_join]

/-- The minimum-norm gauge of the offset map for a sampled orientation. -/
noncomputable def haarGauge {m : ℕ} (Q : FrameOrthogonal (m + 2)) (a : Fin (m + 2) → ℝ)
    (ha : ∀ i, 0 < a i) : EuclideanOffsetGauge (haarOffsetMap Q a) :=
  euclideanOffsetGauge _ (haarOffsetMap_surjective Q a ha)

/-- The projected-volume hypothesis for the chosen gauge holds in every orientation. -/
theorem haarGauge_projected_volume {m : ℕ} (Q : FrameOrthogonal (m + 2)) (a : Fin (m + 2) → ℝ)
    (ha : ∀ i, 0 < a i) :
    unitVolume m * longProduct a * haarSliceMinor m Q ≤
      volume.real ((haarGauge Q a ha).gauge ⁻¹' closedBall (0 : Space m) 1) := by
  rw [← (haarGauge Q a ha).image_closedBall]
  exact haarOffset_volume Q a (fun i => (ha i).le)

end OpaqueSets
