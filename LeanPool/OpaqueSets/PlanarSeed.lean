/-
Copyright (c) 2026 The-Anh Vu-Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The-Anh Vu-Le
-/

/-
Modified from vltanh/lean4-opaque-sets for Lean Pool.
-/

module

public import LeanPool.OpaqueSets.PlanarCrofton
public import LeanPool.OpaqueSets.External.Tanaka.EquilateralTriangle

/-! Transfer of finite straight barriers to Toru Tanaka's countable-curve
formalization. The comparison uses the Hausdorff length of the actual union,
even for input lists with overlaps or repeated segments. -/

@[expose] public section

namespace OpaqueSets

open MeasureTheory Set
open scoped ENNReal BigOperators

theorem BlocksLines.tanakaOpaque {K B : Set (Space 2)} (hb : BlocksLines K B) :
    PlanarOpaqueSets.IsOpaque K B := by
  intro α t hline
  obtain ⟨p, hp, hpt⟩ := hline
  let v := PlanarOpaqueSets.mkE2 (-Real.sin α) (Real.cos α)
  have hv : v ≠ 0 := by
    intro he
    have hs := congrArg (fun w : Space 2 => w 0) he
    have hc := congrArg (fun w : Space 2 => w 1) he
    simp [v] at hs hc
    have h := Real.sin_sq_add_cos_sq α
    simp [hs, hc] at h
  have hvp : PlanarOpaqueSets.proj α v = 0 := by simp [PlanarOpaqueSets.proj, v]; ring
  obtain ⟨s, hs⟩ := hb p hp v hv
  exact ⟨p + s • v, hs, by rw [PlanarOpaqueSets.proj_add, PlanarOpaqueSets.proj_smul, hvp,
    mul_zero, add_zero, hpt]⟩

/-- Parametrizing a straight segment traverses exactly its endpoint distance. -/
theorem segment_eVariation (a b : Space 2) :
    eVariationOn (AffineMap.lineMap a b : ℝ → Space 2) (Icc 0 1) = edist a b := by
  have hLip : LipschitzWith (nndist a b) (AffineMap.lineMap a b : ℝ → Space 2) :=
    lipschitzWith_lineMap a b
  have hid : eVariationOn (id : ℝ → ℝ) (Icc 0 1) = 1 := by simp
  apply le_antisymm
  · have h := hLip.lipschitzOnWith.comp_eVariationOn_le
      (g := (id : ℝ → ℝ)) (s := Icc 0 1) (mapsTo_univ _ _)
    simpa only [Function.comp_id, hid, mul_one, edist_nndist] using h
  · have h := eVariationOn.edist_le (f := (AffineMap.lineMap a b : ℝ → Space 2))
      (show (0 : ℝ) ∈ Icc 0 1 from ⟨le_rfl, zero_le_one⟩)
      (show (1 : ℝ) ∈ Icc 0 1 from ⟨zero_le_one, le_rfl⟩)
    simpa using h

/-- Embed a finite family in a countable family of continuous curves with
constant curves in all unused slots. -/
private theorem parametrize_edge_family (u : Finset (Space 2 × Space 2)) :
    ∃ γ : ℕ → ℝ → Space 2,
      (∀ n, ContinuousOn (γ n) (Icc 0 1)) ∧
      (⋃ q ∈ u, segment ℝ q.1 q.2) ⊆ ⋃ n, γ n '' Icc 0 1 ∧
      (∑' n, eVariationOn (γ n) (Icc 0 1)) = ∑ q ∈ u, edist q.1 q.2 := by
  classical
  induction u using Finset.induction_on with
  | empty =>
    refine ⟨fun _ _ => 0, fun _ => continuousOn_const, by simp,?_⟩
    have hzero : eVariationOn (fun _ : ℝ => (0 : Space 2)) (Icc 0 1) = 0 := by
      apply eVariationOn.constant_on
      exact (subsingleton_singleton (a := (0 : Space 2))).anti (by rintro _ ⟨_, _, rfl⟩; rfl)
    simp [hzero]
  | @insert q u hq ih =>
    obtain ⟨γ, hc, hcov, hsum⟩ := ih
    let f : ℕ → ℝ → Space 2
      | 0 => AffineMap.lineMap q.1 q.2
      | n + 1 => γ n
    refine ⟨f,?_,?_,?_⟩
    · rintro (_|n)
      · exact AffineMap.lineMap_continuous.continuousOn
      · exact hc _
    · rw [Finset.set_biUnion_insert]
      rintro x (hx|hx)
      · exact mem_iUnion.mpr ⟨0, (segment_eq_image_lineMap ℝ q.1 q.2) ▸ hx⟩
      · obtain ⟨n, hn⟩ := mem_iUnion.mp (hcov hx)
        exact mem_iUnion.mpr ⟨n + 1, hn⟩
    · rw [tsum_eq_zero_add' CompleteLattice.summable, Finset.sum_insert hq]
      change eVariationOn (AffineMap.lineMap q.1 q.2 : ℝ → Space 2) (Icc 0 1) +
        (∑' n, eVariationOn (γ n) (Icc 0 1)) = _
      rw [segment_eVariation, hsum]

/-- The parametrized and Hausdorff conventions agree in the lower-bound
direction on every finite segment union meeting all the required lines. -/
theorem finite_opaque_to_curveBarrier {ι : Type*} (s : Finset ι) (a b : ι → Space 2)
    {K : Set (Space 2)} (hop : BlocksLines K (⋃ i ∈ s, segment ℝ (a i) (b i))) :
    ∃ B : PlanarOpaqueSets.RectifiableBarrier K,
      B.length = hmeasure 1 (⋃ i ∈ s, segment ℝ (a i) (b i)) := by
  obtain ⟨u, hu, hcost⟩ := exists_measure_exact_segment_family s a b
  obtain ⟨γ, hc, hcov, hsum⟩ := parametrize_edge_family u
  refine ⟨⟨γ, hc, PlanarOpaqueSets.isOpaque_mono hop.tanakaOpaque (hu.le.trans hcov)⟩,?_⟩
  exact hsum.trans hcost.symm

/-- Unconditional equilateral seed for all finite straight barriers,
measured by the Hausdorff measure of the union. -/
theorem finite_equilateral_barrier_lower {ι : Type*} (s : Finset ι) (a b : ι → Space 2)
    (hop : BlocksLines PlanarOpaqueSets.unitEquilateralTriangle (⋃ i ∈ s, segment ℝ (a i) (b i))) :
    ENNReal.ofReal (3 / 2 + 166 / 10 ^ 6) ≤ hmeasure 1 (⋃ i ∈ s, segment ℝ (a i) (b i)) := by
  obtain ⟨B, hB⟩ := finite_opaque_to_curveBarrier s a b hop
  rw [← hB]
  exact PlanarOpaqueSets.equilateralTriangle_opaque_lower_bound B

open PlanarOpaqueSets in
/-- The unit triangle's frontier is covered by its three unit segments. -/
theorem equilateral_edge_data :
    let A := mkE2 0 0
    let B := mkE2 1 0
    let C := mkE2 (1 / 2) (Real.sqrt 3 / 2)
    (frontier unitEquilateralTriangle ⊆ (segment ℝ A B ∪ segment ℝ B C) ∪ segment ℝ A C) ∧
      dist A B = 1 ∧ dist B C = 1 ∧ dist A C = 1 := by
  let A := mkE2 0 0
  let B := mkE2 1 0
  let C := mkE2 (1 / 2) (Real.sqrt 3 / 2)
  let k : ℝ := Real.sqrt 3
  have hk : 0 < k := by dsimp [k]; positivity
  have hk2 : k ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  let U := {x : E2 | 0 < x 1 ∧ k * x 0 + x 1 < k ∧ 0 < k * x 0 - x 1}
  have hc0 : Continuous (fun x : E2 => x 0) := (EuclideanSpace.proj (0 : Fin 2)).continuous
  have hc1 : Continuous (fun x : E2 => x 1) := (EuclideanSpace.proj (1 : Fin 2)).continuous
  have hU : IsOpen U := (isOpen_lt continuous_const hc1).inter
    ((isOpen_lt ((continuous_const.mul hc0).add hc1) continuous_const).inter
      (isOpen_lt continuous_const ((continuous_const.mul hc0).sub hc1)))
  have hin : U ⊆ interior unitEquilateralTriangle := interior_maximal (fun p hp =>
    (mem_unitEquilateralTriangle_iff p).mpr ⟨hp.1.le, hp.2.1.le, hp.2.2.le⟩) hU
  have hfront : frontier unitEquilateralTriangle ⊆
      (segment ℝ A B ∪ segment ℝ B C) ∪ segment ℝ A C := by
    intro p hp
    have h := (mem_unitEquilateralTriangle_iff p).mp
      (isCompact_unitEquilateralTriangle.isClosed.frontier_subset hp)
    change 0 ≤ p 1 ∧ k * p 0 + p 1 ≤ k ∧ 0 ≤ k * p 0 - p 1 at h
    have hnot : p ∉ interior unitEquilateralTriangle := hp.2
    have hx0 : 0 ≤ p 0 := nonneg_of_mul_nonneg_right (show 0 ≤ k * p 0 by linarith [h.1, h.2.2]) hk
    have hx1 : p 0 ≤ 1 := le_of_mul_le_mul_left (show k * p 0 ≤ k * 1 by linarith [h.1, h.2.1]) hk
    rcases eq_or_lt_of_le h.1 with hbottom|hbottom
    · left; left
      rw [segment_eq_image_lineMap]
      refine ⟨p 0, ⟨hx0, hx1⟩,?_⟩
      ext i
      fin_cases i <;> simp [A, B, AffineMap.lineMap_apply_module, PiLp.smul_apply, PiLp.add_apply,
        smul_eq_mul, hbottom.symm]
    rcases eq_or_lt_of_le h.2.1 with hright|hright
    · left; right
      rw [segment_eq_image_lineMap]
      have hhalf : 1 ≤ 2 * p 0 := le_of_mul_le_mul_left
        (show k * 1 ≤ k * (2 * p 0) by nlinarith [h.2.2]) hk
      refine ⟨2 * (1 - p 0), ⟨by linarith, by linarith⟩,?_⟩
      ext i
      fin_cases i <;> simp [B, C, AffineMap.lineMap_apply_module, PiLp.smul_apply, PiLp.add_apply,
        smul_eq_mul, ← show k = Real.sqrt 3 from rfl] <;> nlinarith
    rcases eq_or_lt_of_le h.2.2 with hleft|hleft
    · right
      rw [segment_eq_image_lineMap]
      have hhalf : 2 * p 0 ≤ 1 := le_of_mul_le_mul_left
        (show k * (2 * p 0) ≤ k * 1 by nlinarith [h.2.1]) hk
      refine ⟨2 * p 0, ⟨by linarith, hhalf⟩,?_⟩
      ext i
      fin_cases i <;> simp [A, C, AffineMap.lineMap_apply_module, PiLp.smul_apply, PiLp.add_apply,
        smul_eq_mul, ← show k = Real.sqrt 3 from rfl] <;> nlinarith
    · exact (hnot (hin ⟨hbottom, hright, hleft⟩)).elim
  have hAB : dist A B = 1 := by
    apply (sq_eq_sq₀ dist_nonneg (zero_le_one' ℝ)).mp
    rw [dist_sq_eq]
    norm_num [A, B]
  have hBC : dist B C = 1 := by
    have h := dist_sq_eq B C
    simp [B, C, ← show k = Real.sqrt 3 from rfl] at h
    nlinarith [dist_nonneg (x := B) (y := C)]
  have hAC : dist A C = 1 := by
    have h := dist_sq_eq A C
    simp [A, C, ← show k = Real.sqrt 3 from rfl] at h
    nlinarith [dist_nonneg (x := A) (y := C)]
  exact ⟨hfront, hAB, hBC, hAC⟩

open PlanarOpaqueSets in
/-- The three sides cover the topological frontier, so its Hausdorff
length is at most three. The inequality suffices for the excess bound. -/
theorem equilateral_frontier_le_three : hmeasure 1 (frontier unitEquilateralTriangle) ≤ 3 := by
  let A := mkE2 0 0
  let B := mkE2 1 0
  let C := mkE2 (1 / 2) (Real.sqrt 3 / 2)
  obtain ⟨hfront, hAB, hBC, hAC⟩ := equilateral_edge_data
  change dist A B = 1 at hAB
  change dist B C = 1 at hBC
  change dist A C = 1 at hAC
  calc
    _ ≤ _ := measure_mono hfront
    _ ≤ hmeasure 1 (segment ℝ A B ∪ segment ℝ B C) + hmeasure 1 (segment ℝ A C) :=
      measure_union_le _ _
    _ ≤ (hmeasure 1 (segment ℝ A B) + hmeasure 1 (segment ℝ B C)) + hmeasure 1 (segment ℝ A C) :=
      add_le_add_left (measure_union_le _ _) _
    _ = _ := by simp only [hmeasure_segment, edist_dist, hAB, hBC, hAC]; norm_num

/-- A strict unconditional Hausdorff Jones excess with an explicit constant
for finite straight barriers of the unit equilateral triangle. -/
theorem finite_equilateral_jones_gap {ι : Type*} (s : Finset ι) (a b : ι → Space 2)
    (hop : BlocksLines PlanarOpaqueSets.unitEquilateralTriangle (⋃ i ∈ s, segment ℝ (a i) (b i))) :
    hmeasure 1 (frontier PlanarOpaqueSets.unitEquilateralTriangle) / 2 +
      ENNReal.ofReal (166 / 10 ^ 6) ≤ hmeasure 1 (⋃ i ∈ s, segment ℝ (a i) (b i)) := by
  refine le_trans ?_ (finite_equilateral_barrier_lower s a b hop)
  calc
    _ ≤ (3 : ℝ≥0∞) / 2 + ENNReal.ofReal (166 / 10 ^ 6) := by gcongr; exact
      equilateral_frontier_le_three
    _ = _ := by rw [ENNReal.ofReal_add (by norm_num) (by positivity)]; norm_num
      [ENNReal.ofReal_div_of_pos]

end OpaqueSets
