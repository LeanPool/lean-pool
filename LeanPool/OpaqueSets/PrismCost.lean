/-
Copyright (c) 2026 The-Anh Vu-Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The-Anh Vu-Le
-/

/-
Modified from vltanh/lean4-opaque-sets for Lean Pool.
-/

module

public import LeanPool.OpaqueSets.PrismBarrier
public import LeanPool.OpaqueSets.FaceCoarea

/-! The open interior of a thin box is blocked by a finite family of compact
flat rectangular faces. Its summed normalized Hausdorff area is explicit. -/

@[expose] public section

namespace OpaqueSets

open MeasureTheory Set Metric
open scoped ENNReal BigOperators

/-- The interior of the model rectangular prism of horizontal radius and half-height. -/
def flatPrismInterior {k : ℕ} (r h : ℝ) : Set (Space (k + 1)) :=
  {z | (∀ i : Fin k, |z i.castSucc| < r) ∧ |z (Fin.last k)| < h}

theorem isOpen_flatPrismInterior {k : ℕ} (r h : ℝ) : IsOpen (flatPrismInterior (k := k) r h) := by
  have hopen (j : Fin (k + 1)) (t : ℝ) :
      IsOpen {z : Space (k + 1) | |z j| < t} :=
    isOpen_lt ((PiLp.continuous_apply 2 _ j).abs) continuous_const
  have hb := isOpen_iInter_of_finite (fun i : Fin k => hopen i.castSucc r)
  simpa only [flatPrismInterior, Set.iInter_ofPred, ← Set.ofPred_and] using hb.inter (hopen
    (Fin.last k) h)

private theorem rectangle_preimage {k : ℕ} (w : Fin k → ℝ) :
    coordinateRectangle w = (WithLp.ofLp : Space k → (Fin k → ℝ)) ⁻¹' Icc (-w) w := by
  ext x
  change (∀ i, |x i| ≤ w i) ↔ ((∀ i, -w i ≤ x i) ∧ ∀ i, x i ≤ w i)
  simp only [abs_le, forall_and]

theorem coordinateRectangle_compact {k : ℕ} (w : Fin k → ℝ) :
    IsCompact (coordinateRectangle w) := by
  rw [rectangle_preimage]
  exact (PiLp.homeomorph 2 (fun _ : Fin k => ℝ)).isCompact_preimage.mpr isCompact_Icc

theorem coordinateRectangle_volume {k : ℕ} (w : Fin k → ℝ) :
    volume (coordinateRectangle w) = ∏ j, ENNReal.ofReal (2 * w j) := by
  rw [rectangle_preimage, (PiLp.volume_preserving_ofLp (Fin k)).measure_preimage
    measurableSet_Icc.nullMeasurableSet, Real.volume_Icc_pi]
  congr 1
  funext j
  simp [two_mul]

/-- Insert a fixed coordinate into a point of the face. -/
noncomputable def insertFace {k : ℕ} (j : Fin (k + 1)) (t : ℝ) (x : Space k) :
    Space (k + 1) :=
  (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap j (Fin.last k))) (joinHeight x t)

private theorem insertFace_isometry {k : ℕ} (j : Fin (k + 1)) (t : ℝ) :
    Isometry (insertFace j t) := by
  have hj : Isometry (fun x : Space k => joinHeight x t) := by
    apply Isometry.of_dist_eq
    intro x y
    apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
    simpa using joinHeight_dist_sq x y t t
  exact (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap j (Fin.last k))).isometry.comp hj

private theorem insertFace_coord {k : ℕ} (i j : Fin (k + 1)) (s : ℝ) (x : Space k) :
    insertFace j s x i = joinHeight x s (Equiv.swap j (Fin.last k) i) := rfl

/-- Each face is an isometric image of a closed coordinate rectangle.
The index none selects the top. The other indices select both signs
for each horizontal coordinate. -/
noncomputable def prismFace {k : ℕ} (r h : ℝ) :
    Option (Fin k × Bool) → Set (Space (k + 1))
  | none => (fun x : Space k => joinHeight x h) '' coordinateRectangle (fun _ => r)
  | some (j, b) => insertFace j.castSucc (if b then r else -r) ''
      coordinateRectangle (Function.update (fun _ => r) j h)

theorem prismFace_chart {k : ℕ} (r h : ℝ) (i : Option (Fin k × Bool)) :
    ∃ (f : Space k → Space (k + 1)) (w : Fin k → ℝ), Isometry f ∧
      prismFace r h i = f '' coordinateRectangle w := by
  cases i with
  | none =>
    refine ⟨fun x => joinHeight x h, _,?_, rfl⟩
    apply Isometry.of_dist_eq
    intro x y
    exact (sq_eq_sq₀ dist_nonneg dist_nonneg).mp (by simpa using joinHeight_dist_sq x y h h)
  | some i => exact ⟨_, _, insertFace_isometry _ _, rfl⟩

private theorem side_contains {k : ℕ} {x : Space k} {z r h : ℝ}
    (hx : x ∈ coordinateRectangle (fun _ => r)) (hz : |z| ≤ h)
    (i : Fin k) (b : Bool) (he : x i = if b then r else -r) :
    joinHeight x z ∈ prismFace r h (some (i, b)) := by
  classical
  let y : Space k := WithLp.toLp 2 (Function.update (fun j => x j) i z)
  refine ⟨y, ?_, ?_⟩
  · intro j
    by_cases hji : j = i
    · simpa [y, hji] using hz
    · simpa [y, Function.update_of_ne hji] using hx j
  · ext a
    refine Fin.lastCases ?_ (fun j => ?_) a
    · simp [insertFace_coord, y]
    · by_cases hj : j = i
      · subst j
        simp [insertFace_coord, he]
      · have hne : j.castSucc ≠ i.castSucc := fun eq => hj (Fin.castSucc_injective _ eq)
        simp [insertFace_coord, Equiv.swap_apply_of_ne_of_ne hne (Fin.castSucc_ne_last _),
          y, Function.update_of_ne hj]

private theorem base_frontier_contact {k : ℕ} {r : ℝ} {x : Space k}
    (hx : x ∈ frontier (coordinateRectangle (fun _ => r))) :
    x ∈ coordinateRectangle (fun _ => r) ∧ ∃ j : Fin k, |x j| = r := by
  have hm := (coordinateRectangle_compact (fun _ : Fin k => r)).isClosed.frontier_subset hx
  refine ⟨hm,?_⟩
  by_contra! hn
  let U := {u : Space k | ∀ j, |u j| < r}
  have ho : IsOpen U := by
    simpa only [U, Set.iInter_ofPred] using isOpen_iInter_of_finite (fun j : Fin k =>
      isOpen_lt ((PiLp.continuous_apply 2 _ j).abs) (continuous_const (y := r)))
  have hu : U ⊆ coordinateRectangle (fun _ => r) := fun _ h j => (h j).le
  exact hx.2 (interior_maximal hu ho (fun j => lt_of_le_of_ne (hm j) (hn j)))

theorem prismFaces_block {k : ℕ} {r h : ℝ} :
    BlocksLines (flatPrismInterior (k := k) r h) (⋃ i, prismFace r h i) := by
  let D := coordinateRectangle (fun _ : Fin k => r)
  let T := (WithLp.linearEquiv 2 ℝ (Space k × ℝ)).symm.trans (sheetCoordinates k).toLinearEquiv
  have hblock := affinePrismBarrier_blocksLines (coordinateRectangle_compact (fun _ : Fin k => r))
    (-h) h T (0 : Space (k + 1))
  intro z hz v hv
  have hz' : z ∈ (fun p => (0 : Space (k + 1)) + T p) '' (D ×ˢ Icc (-h) h) := by
    refine ⟨(horizontalPart z, z (Fin.last k)), ⟨fun j => (hz.1 j).le, abs_le.mp hz.2.le⟩,?_⟩
    exact (zero_add _).trans (reconstruct_height z)
  obtain ⟨s, p, hp, he⟩ := hblock z hz' v hv
  refine ⟨s,?_⟩
  rw [← he]
  change 0 + T p ∈ _
  rw [zero_add]
  change joinHeight p.1 p.2 ∈ _
  rcases hp with ⟨hp, ht⟩ | ⟨hp, ht⟩
  · exact mem_iUnion.mpr ⟨none, p.1, hp, by rw [show p.2 = h from ht]⟩
  · obtain ⟨hin, i, hi⟩ := base_frontier_contact hp
    by_cases hpos : 0 ≤ p.1 i
    · refine mem_iUnion.mpr ⟨some (i, true), side_contains hin (abs_le.mpr ht) i true ?_⟩
      change p.1 i = r
      simpa only [abs_of_nonneg hpos] using hi
    · refine mem_iUnion.mpr ⟨some (i, false), side_contains hin (abs_le.mpr ht) i false ?_⟩
      rw [abs_of_neg (lt_of_not_ge hpos)] at hi
      change p.1 i = -r
      linarith

theorem prismFaces_cost {k : ℕ} {r h : ℝ} (hr : 0 < r) (hh : 0 < h) :
    (∑ i, hmeasure k (prismFace (k := k) r h i)) =
      ENNReal.ofReal ((2 * r) ^ k + 2 * (k : ℝ) * (2 * r) ^ (k - 1) * (2 * h)) := by
  classical
  have htop : hmeasure k (prismFace (k := k) r h none) = (ENNReal.ofReal (2 * r)) ^ k := by
    let f := fun x : Space k => joinHeight x h
    have hi : Isometry f := Isometry.of_dist_eq fun x y => (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
      (by simpa [f] using joinHeight_dist_sq x y h h)
    change hmeasure k (f '' _) = _
    rw [hi.euclideanHausdorffMeasure_image, EuclideanSpace.euclideanHausdorffMeasure_eq_volume,
      coordinateRectangle_volume]
    simp
  have hside (i : Fin k) (b : Bool) : hmeasure k (prismFace r h (some (i, b))) =
      (ENNReal.ofReal (2 * r)) ^ (k - 1) * ENNReal.ofReal (2 * h) := by
    change hmeasure k (insertFace _ _ '' _) = _
    rw [(insertFace_isometry _ _).euclideanHausdorffMeasure_image,
      EuclideanSpace.euclideanHausdorffMeasure_eq_volume, coordinateRectangle_volume]
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
    simp only [Function.update_self]
    congr 1
    calc
      _ = ∏ _j ∈ Finset.univ.erase i, ENNReal.ofReal (2 * r) := by
        apply Finset.prod_congr rfl
        intro j hj
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
      _ = _ := by simp
  rw [Fintype.sum_option, htop, Fintype.sum_prod_type]
  simp only [hside, Finset.sum_const, Finset.card_univ, Fintype.card_fin, Fintype.card_bool,
    nsmul_eq_mul]
  rw [ENNReal.ofReal_add (by positivity) (by positivity)]
  have hbase : 0 ≤ 2 * r := by positivity
  have hcoeff : 0 ≤ 2 * (k : ℝ) := by positivity
  rw [ENNReal.ofReal_mul (q := 2 * h) (mul_nonneg hcoeff (pow_nonneg hbase (k - 1))),
    ENNReal.ofReal_mul (q := (2 * r) ^ (k - 1)) hcoeff,
    ENNReal.ofReal_mul (q := (k : ℝ)) (show (0 : ℝ) ≤ 2 by norm_num)]
  simp only [ENNReal.ofReal_pow hbase, ENNReal.ofReal_natCast, ENNReal.ofReal_ofNat]
  ring

end OpaqueSets
