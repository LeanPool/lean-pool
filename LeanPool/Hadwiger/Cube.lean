/-
Copyright (c) 2026 Yegor Gorodzha. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yegor Gorodzha
-/

/- Lean Pool moved this file from lean-hadwiger and ported it to its pinned Mathlib. -/
module

public import LeanPool.Hadwiger.Illumination

/-!
# The cube and the dimension-dependent covering number

Distinct cube vertices cannot lie in the same translate of a proper dilate. The cube
therefore supplies the lower bound used in the final statement of Theorem 2.
-/

open Set ConvexGeom
open scoped ENat ENNReal NNReal Pointwise

namespace Hadwiger

public section

/-- Interior membership is strict in every coordinate. -/
theorem mem_interior_unitCube_iff {d : ℕ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ interior (unitCube d : Set (EuclideanSpace ℝ (Fin d))) ↔
      ∀ i, -1 < x i ∧ x i < 1 := by
  let e := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)).symm.toHomeomorph
  rw [coe_unitCube]
  change x ∈ interior (e '' Icc (-1) 1) ↔ _
  rw [← e.image_interior, ← e.apply_symm_apply x, e.injective.mem_set_image]
  have hBox : (Icc (-1) 1 : Set (Fin d → ℝ)) =
      Set.pi univ (fun _ : Fin d => Icc (-1 : ℝ) 1) := by
    ext y
    change ((∀ i, -1 ≤ y i) ∧ (∀ i, y i ≤ 1)) ↔ ∀ i ∈ (univ : Set (Fin d)), -1 ≤ y i ∧ y i ≤ 1
    simp only [Set.mem_univ, forall_const]
    exact forall_and.symm
  rw [hBox, interior_pi_set Set.finite_univ]
  simp [e, interior_Icc]

/-- The origin is interior to the cube in the ambient Euclidean space. -/
theorem zero_mem_interior_unitCube (d : ℕ) :
    (0 : EuclideanSpace ℝ (Fin d)) ∈ interior (unitCube d : Set (EuclideanSpace ℝ (Fin d))) := by
  exact mem_interior_unitCube_iff.mpr (fun _ => by simp)

/-- The vertex corresponding to a choice of endpoint in each coordinate. -/
@[expose]
noncomputable def cubeVertex {d : ℕ} (ε : Fin d → Bool) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun i => if ε i then 1 else -1)

@[simp]
theorem cubeVertex_apply {d : ℕ} (ε : Fin d → Bool) (i : Fin d) :
    cubeVertex ε i = if ε i then 1 else -1 := rfl

theorem cubeVertex_mem_unitCube {d : ℕ} (ε : Fin d → Bool) :
    cubeVertex ε ∈ unitCube d := by
  apply mem_unitCube_iff.mpr
  intro i
  cases h : ε i <;> simp [h]

private theorem cubeVertex_injective_on_translate {d : ℕ}
    {r : ℝ} (hr : r ∈ Ioo 0 1) {z : EuclideanSpace ℝ (Fin d)}
    {ε η : Fin d → Bool}
    (hε : cubeVertex ε - z ∈ r • (unitCube d : Set (EuclideanSpace ℝ (Fin d))))
    (hη : cubeVertex η - z ∈ r • (unitCube d : Set (EuclideanSpace ℝ (Fin d)))) : ε = η := by
  obtain ⟨x, hx, hxEq⟩ := hε
  obtain ⟨y, hy, hyEq⟩ := hη
  funext i
  have hxI := mem_unitCube_iff.mp hx i
  have hyI := mem_unitCube_iff.mp hy i
  have hxIeq : r * x i = cubeVertex ε i - z i := congrArg (fun a => a i) hxEq
  have hyIeq : r * y i = cubeVertex η i - z i := congrArg (fun a => a i) hyEq
  have hxl := mul_le_mul_of_nonneg_left hxI.1 hr.1.le
  have hxu := mul_le_mul_of_nonneg_left hxI.2 hr.1.le
  have hyl := mul_le_mul_of_nonneg_left hyI.1 hr.1.le
  have hyu := mul_le_mul_of_nonneg_left hyI.2 hr.1.le
  cases hεi : ε i <;> cases hηi : η i <;> simp_all <;> linarith [hr.2]

/-- At least two to the dimension translates of any proper dilate are needed for the cube. -/
theorem pow_two_le_translativeCoveringNumber_unitCube (d : ℕ) {r : ℝ}
    (hr : r ∈ Ioo 0 1) :
    (2 : ℕ∞) ^ d ≤
      translativeCoveringNumber (unitCube d : Set (EuclideanSpace ℝ (Fin d)))
        (r • (unitCube d : Set (EuclideanSpace ℝ (Fin d)))) := by
  apply le_translativeCoveringNumber_iff.mpr
  intro C hC
  have hex (ε : Fin d → Bool) :
      ∃ z ∈ C, cubeVertex ε - z ∈ r • (unitCube d : Set (EuclideanSpace ℝ (Fin d))) := by
    obtain ⟨z, hz, x, hx, hEq⟩ := Set.mem_add.mp (hC (cubeVertex_mem_unitCube ε))
    refine ⟨z, hz, ?_⟩
    rwa [← hEq, add_comm, add_sub_cancel_right]
  choose f hf hfTile using hex
  have hfi : Function.Injective f := by
    intro ε η he
    exact cubeVertex_injective_on_translate hr (hfTile ε) (by rw [he]; exact hfTile η)
  have hc := Set.encard_le_encard_of_injOn
    (s := Set.univ) (t := C) (f := f) (fun ε _ => hf ε) hfi.injOn
  simpa [ENat.card_eq_coe_fintype_card] using hc

/-- The number of proper homothets required for the cube is at least two to the dimension. -/
theorem pow_two_le_homotheticCoveringNumber_unitCube (d : ℕ) :
    (2 : ℕ∞) ^ d ≤ homotheticCoveringNumber (unitCube d) := by
  rw [homotheticCoveringNumber_eq_iInf_translativeCoveringNumber]
  exact le_iInf fun r => pow_two_le_translativeCoveringNumber_unitCube d r.property

/-- The cube gives the lower bound required for the optimal exponential rate. -/
theorem pow_two_le_worstCaseCoveringNumber (d : ℕ) :
    (2 : ℕ∞) ^ d ≤ worstCaseCoveringNumber d :=
  (pow_two_le_homotheticCoveringNumber_unitCube d).trans
    (le_iSup (fun K : {K : ConvexBody (EuclideanSpace ℝ (Fin d)) //
      (interior (K : Set (EuclideanSpace ℝ (Fin d)))).Nonempty} => homotheticCoveringNumber K.val)
      ⟨unitCube d, 0, zero_mem_interior_unitCube d⟩)

private theorem cubeVertex_mem_frontier {d : ℕ} (hd : 0 < d) (ε : Fin d → Bool) :
    cubeVertex ε ∈ frontier (unitCube d : Set (EuclideanSpace ℝ (Fin d))) := by
  refine ⟨subset_closure (cubeVertex_mem_unitCube ε), ?_⟩
  intro hi
  let i : Fin d := ⟨0, hd⟩
  have h := mem_interior_unitCube_iff.mp hi i
  cases hsign : ε i <;> simp [hsign] at h

private theorem eq_of_illuminates_cubeVertex {d : ℕ} {ε η : Fin d → Bool}
    {u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1}
    (hε : Illuminates (unitCube d) u (cubeVertex ε))
    (hη : Illuminates (unitCube d) u (cubeVertex η)) : ε = η := by
  obtain ⟨t, ht, ht'⟩ := hε
  obtain ⟨s, hs, hs'⟩ := hη
  funext i
  have hti := mem_interior_unitCube_iff.mp ht' i
  have hsi := mem_interior_unitCube_iff.mp hs' i
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, cubeVertex_apply] at hti hsi
  cases hεi : ε i <;> cases hηi : η i <;>
    simp only [hεi, hηi, Bool.false_eq_true, Bool.true_eq_false, ite_false, ite_true] at hti hsi ⊢
  · have hpos : 0 < t * (u : EuclideanSpace ℝ (Fin d)) i := by linarith [hti.1]
    have hneg : s * (u : EuclideanSpace ℝ (Fin d)) i < 0 := by linarith [hsi.2]
    exact (not_lt_of_ge (mul_nonneg hs.le (pos_of_mul_pos_right hpos ht.le).le)) hneg
  · have hpos : 0 < s * (u : EuclideanSpace ℝ (Fin d)) i := by linarith [hsi.1]
    have hneg : t * (u : EuclideanSpace ℝ (Fin d)) i < 0 := by linarith [hti.2]
    exact (not_lt_of_ge (mul_nonneg ht.le (pos_of_mul_pos_right hpos hs.le).le)) hneg

/-- Each direction illuminates at most one vertex, so the vertex constraints give the
fractional lower bound. -/
theorem pow_two_le_fractionalIlluminationNumber_unitCube {d : ℕ} (hd : 0 < d) :
    (2 : ℝ≥0∞) ^ d ≤ fractionalIlluminationNumber (unitCube d) := by
  classical
  apply le_sInf
  rintro m ⟨S, w, hWeight, rfl⟩
  have hCard (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
      (Finset.univ.filter
        (fun ε : Fin d → Bool => Illuminates (unitCube d) u (cubeVertex ε))).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro ε hε η hη
    exact eq_of_illuminates_cubeVertex (Finset.mem_filter.mp hε).2 (Finset.mem_filter.mp hη).2
  have hLe : (2 : ℝ≥0) ^ d ≤ ∑ u ∈ S, w u := calc
    (2 : ℝ≥0) ^ d = ∑ _ε : Fin d → Bool, (1 : ℝ≥0) := by simp [Fintype.card_pi]
    _ ≤ ∑ ε : Fin d → Bool, ∑ u ∈ S.filter (fun u => Illuminates (unitCube d) u (cubeVertex ε)),
        w u := Finset.sum_le_sum fun ε _ => hWeight _ (cubeVertex_mem_frontier hd ε)
    _ = ∑ u ∈ S, ∑ _ε ∈ Finset.univ.filter
        (fun ε : Fin d → Bool => Illuminates (unitCube d) u (cubeVertex ε)), w u := by
      simp only [Finset.sum_filter]
      rw [Finset.sum_comm]
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro u _
      rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_of_le_one_left (zero_le) (by exact_mod_cast hCard u)
  exact_mod_cast hLe

/-- The normalized negatives of the vertices give a unit-weight illumination of the cube. -/
theorem fractionalIlluminationNumber_unitCube_le {d : ℕ} (hd : 0 < d) :
    fractionalIlluminationNumber (unitCube d) ≤ (2 : ℝ≥0∞) ^ d := by
  classical
  have hVert (ε : Fin d → Bool) : -(cubeVertex ε) ≠ 0 := by
    intro he
    have hz : cubeVertex ε = 0 := by simpa using he
    let i : Fin d := ⟨0, hd⟩
    have hi := congrArg (fun x : EuclideanSpace ℝ (Fin d) => x i) hz
    cases hsign : ε i <;> norm_num [hsign] at hi
  let u (ε : Fin d → Bool) : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 :=
    ⟨NormedSpace.normalize (-(cubeVertex ε)), by
      rw [Metric.mem_sphere, dist_zero_right]
      exact NormedSpace.norm_normalize (hVert ε)⟩
  refine (fractionalIlluminationNumber_le_indexed (unitCube d) Finset.univ u (fun _ => 1) ?_).trans
    (by simp [Fintype.card_pi])
  intro x hx
  let ε : Fin d → Bool := fun i => decide (0 ≤ x i)
  have hxCube : x ∈ (unitCube d : Set (EuclideanSpace ℝ (Fin d))) := by
    rw [← (unitCube d).isClosed.closure_eq]
    exact frontier_subset_closure hx
  have hu : Illuminates (unitCube d) (u ε) x := by
    refine ⟨(1 / 2 : ℝ) * ‖-cubeVertex ε‖, mul_pos (by norm_num) (norm_pos_iff.mpr (hVert ε)), ?_⟩
    rw [show (u ε : EuclideanSpace ℝ (Fin d)) = NormedSpace.normalize (-cubeVertex ε) from rfl,
      mul_smul, NormedSpace.norm_smul_normalize]
    apply mem_interior_unitCube_iff.mpr
    intro i
    obtain ⟨hl, hh⟩ := mem_unitCube_iff.mp hxCube i
    simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul, cubeVertex_apply]
    by_cases h : 0 ≤ x i <;> simp [ε, h] <;> constructor <;> linarith
  have hm : ε ∈ Finset.univ.filter (fun j => Illuminates (unitCube d) (u j) x) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩
  exact Finset.single_le_sum (f := fun _ : Fin d → Bool => (1 : ℝ≥0)) (fun _ _ => zero_le) hm

/-- The cube attains the sharp fractional illumination bound. -/
theorem fractionalIlluminationNumber_unitCube {d : ℕ} (hd : 0 < d) :
    fractionalIlluminationNumber (unitCube d) = (2 : ℝ≥0∞) ^ d :=
  le_antisymm (fractionalIlluminationNumber_unitCube_le hd)
    (pow_two_le_fractionalIlluminationNumber_unitCube hd)

end

end Hadwiger
