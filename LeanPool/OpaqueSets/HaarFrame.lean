/-
Copyright (c) 2026 The-Anh Vu-Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The-Anh Vu-Le
-/

/-
Modified from vltanh/lean4-opaque-sets for Lean Pool.
-/

module

public import LeanPool.OpaqueSets.MinorMoment
public import Mathlib.LinearAlgebra.Matrix.Permutation
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Topology.Algebra.Star.Unitary
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-! The normalized Haar measure of the real orthogonal group and the law of
two of its columns. Orthogonality holds for every sample, and the law is
invariant under every orthogonal matrix. -/

@[expose] public section

namespace OpaqueSets

open MeasureTheory Set TopologicalSpace
open scoped BigOperators

/-- Real orthogonal matrices, including both determinant signs. -/
abbrev FrameOrthogonal (d : ℕ) := Matrix.unitaryGroup (Fin d) ℝ

/-- The sampled column, in standard real coordinates. -/
def frameColumn {d : ℕ} (s : Fin d) (Q : FrameOrthogonal d) (i : Fin d) : ℝ :=
  Q.val i s

theorem frameColumn_gram {d : ℕ} (Q : FrameOrthogonal d) (s t : Fin d) :
    (∑ i, frameColumn s Q i * frameColumn t Q i) = if s = t then 1 else 0 := by
  have hg : Q.val.transpose * Q.val = 1 := Q.property.1
  have h := congrArg (fun A : Matrix (Fin d) (Fin d) ℝ => A s t) hg
  simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, frameColumn] using h

instance frameOrthogonal_compact (d : ℕ) : CompactSpace (FrameOrthogonal d) := by
  apply isCompact_iff_compactSpace.mp
  have hbox : IsCompact ((Icc (-1 : ℝ) 1).matrix : Set (Matrix (Fin d) (Fin d) ℝ)) :=
    isCompact_Icc.matrix
  refine hbox.of_isClosed_subset isClosed_unitary ?_
  intro A hA i j
  let Q : FrameOrthogonal d := ⟨A, hA⟩
  have hsum : (∑ k, (A k j) ^ 2) = 1 := by
    simpa [frameColumn, Q, pow_two] using frameColumn_gram Q j j
  have hsq := (Finset.single_le_sum (f := fun k => (A k j) ^ 2)
    (fun k _ => sq_nonneg _) (Finset.mem_univ i)).trans_eq hsum
  constructor <;> nlinarith [sq_nonneg (A i j - 1), sq_nonneg (A i j + 1)]

/-- The whole compact orthogonal group as a positive compact set. -/
def orthogonalUniverse (d : ℕ) : PositiveCompacts (FrameOrthogonal d) := ⊤

/-- Haar probability normalized on the whole compact orthogonal group. -/
noncomputable def orthogonalHaar (d : ℕ) : Measure (FrameOrthogonal d) :=
  Measure.haarMeasure (orthogonalUniverse d)

instance orthogonalHaar_probability (d : ℕ) : IsProbabilityMeasure (orthogonalHaar d) where
  measure_univ := by
    simpa only [orthogonalHaar, orthogonalUniverse, PositiveCompacts.coe_top] using
      (Measure.haarMeasure_self (K₀ := orthogonalUniverse d))

instance orthogonalHaar_haar (d : ℕ) : Measure.IsHaarMeasure (orthogonalHaar d) := by
  unfold orthogonalHaar
  infer_instance

theorem orthogonalHaar_invariant {d : ℕ} (R : FrameOrthogonal d) :
    MeasurePreserving (fun Q => R * Q) (orthogonalHaar d) (orthogonalHaar d) :=
  measurePreserving_mul_left _ R

/-- An ordered pair of columns of a uniformly sampled orientation. -/
def twoFrameColumns {d : ℕ} (s t : Fin d) (Q : FrameOrthogonal d) :
    (Fin d → ℝ) × (Fin d → ℝ) :=
  (frameColumn s Q, frameColumn t Q)

theorem continuous_frameColumn {d : ℕ} (s : Fin d) :
    Continuous (frameColumn s) :=
  continuous_pi fun i => continuous_subtype_val.matrix_elem i s

theorem continuous_twoFrameColumns {d : ℕ} (s t : Fin d) :
    Continuous (twoFrameColumns s t) :=
  (continuous_frameColumn s).prodMk (continuous_frameColumn t)

/-- The pushforward distribution on ordered pairs of coordinate vectors. -/
noncomputable def haarTwoFrameLaw {d : ℕ} (s t : Fin d) :
    Measure ((Fin d → ℝ) × (Fin d → ℝ)) :=
  (orthogonalHaar d).map (twoFrameColumns s t)

instance haarTwoFrameLaw_probability {d : ℕ} (s t : Fin d) :
    IsProbabilityMeasure (haarTwoFrameLaw s t) where
  measure_univ := by
    rw [haarTwoFrameLaw, Measure.map_apply (continuous_twoFrameColumns s t).measurable .univ,
      Set.preimage_univ, measure_univ]

/-- Every orthogonal transformation preserves the distribution of the pair,
acting simultaneously on the two vectors. -/
theorem haarTwoFrameLaw_invariant {d : ℕ} (s t : Fin d) (R : FrameOrthogonal d) :
    MeasurePreserving
      (fun p : (Fin d → ℝ) × (Fin d → ℝ) => (R.val.mulVec p.1, R.val.mulVec p.2))
      (haarTwoFrameLaw s t) (haarTwoFrameLaw s t) := by
  let rot (p : (Fin d → ℝ) × (Fin d → ℝ)) := (R.val.mulVec p.1, R.val.mulVec p.2)
  have hrot : Continuous rot := (continuous_const.matrix_mulVec continuous_fst).prodMk
    (continuous_const.matrix_mulVec continuous_snd)
  have heq : rot ∘ twoFrameColumns s t = twoFrameColumns s t ∘ (fun Q => R * Q) := by
    funext Q
    apply Prod.ext <;> funext i <;> rfl
  refine ⟨hrot.measurable, ?_⟩
  change Measure.map rot (Measure.map _ (orthogonalHaar d)) = _
  rw [Measure.map_map hrot.measurable (continuous_twoFrameColumns s t).measurable, heq,
    ← Measure.map_map (continuous_twoFrameColumns s t).measurable (measurable_const_mul R),
    (orthogonalHaar_invariant R).map_eq]; rfl

theorem haarTwoFrameLaw_orthonormal {d : ℕ} {s t : Fin d} (hst : s ≠ t) :
    ∀ᵐ p ∂haarTwoFrameLaw s t, (∑ i, (p.1 i) ^ 2) = 1 ∧
      (∑ i, (p.2 i) ^ 2) = 1 ∧ (∑ i, p.1 i * p.2 i) = 0 := by
  apply (ae_map_iff (continuous_twoFrameColumns s t).aemeasurable (by measurability)).2
  refine Filter.Eventually.of_forall fun Q => ⟨?_, ?_, ?_⟩
  · simpa [twoFrameColumns, pow_two] using frameColumn_gram Q s s
  · simpa [twoFrameColumns, pow_two] using frameColumn_gram Q t t
  · simpa [twoFrameColumns, hst] using frameColumn_gram Q s t

private noncomputable def framePerm {d : ℕ} (e : Equiv.Perm (Fin d)) : FrameOrthogonal d :=
  ⟨e.permMatrix ℝ, by
    apply Matrix.mem_unitaryGroup_iff.mpr
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_permMatrix, ← Matrix.permMatrix_mul]
    simp⟩

private theorem framePerm_column {d : ℕ} (e : Equiv.Perm (Fin d))
    (Q : FrameOrthogonal d) (s i : Fin d) :
    frameColumn s (framePerm e * Q) i = frameColumn s Q (e i) := by
  change ((e.toPEquiv.toMatrix : Matrix (Fin d) (Fin d) ℝ) * Q.val) i s = Q.val (e i) s
  rw [PEquiv.toMatrix_toPEquiv_mul]; rfl

private theorem permute_distinct_pair {d : ℕ} {i j a b : Fin d} (hij : i ≠ j) (hab : a ≠ b) :
    ∃ e : Equiv.Perm (Fin d), e i = a ∧ e j = b := by
  let e := Equiv.swap i a
  have hi : e i = a := Equiv.swap_apply_left _ _
  have haj : a ≠ e j := fun h => hij (e.injective (hi.trans h))
  refine ⟨e.trans (Equiv.swap (e j) b), ?_, ?_⟩
  · change Equiv.swap (e j) b (e i) = a
    rw [hi, Equiv.swap_apply_of_ne_of_ne haj hab]
  · exact Equiv.swap_apply_left _ _

/-- For any distinct columns and any distinct coordinate axes in dimension
m+2, the expected squared coordinate minor equals the reciprocal of the
number of coordinate two-planes. -/
theorem haarFrame_minor_second_moment {m : ℕ} {s t i j : Fin (m + 2)}
    (hst : s ≠ t) (hij : i ≠ j) :
    (∫ Q, (frameColumn s Q i * frameColumn t Q j -
      frameColumn s Q j * frameColumn t Q i) ^ 2 ∂orthogonalHaar (m + 2)) =
      1 / ((m + 2).choose 2 : ℝ) := by
  let f (a b : Fin (m + 2)) (Q : FrameOrthogonal (m + 2)) :=
    (frameColumn s Q a * frameColumn t Q b - frameColumn s Q b * frameColumn t Q a) ^ 2
  have hc (a b : Fin (m + 2)) : Continuous (f a b) := by
    have h (s' i' : Fin (m + 2)) : Continuous fun Q => frameColumn s' Q i' :=
      (continuous_apply i').comp (continuous_frameColumn s')
    exact (((h s a).mul (h t b)).sub ((h s b).mul (h t a))).pow 2
  have hs (i' j' a b : Fin (m + 2)) (hne : i' ≠ j') (hab : a ≠ b) :
      (∫ Q, f i' j' Q ∂orthogonalHaar (m + 2)) = ∫ Q, f a b Q ∂orthogonalHaar (m + 2) := by
    obtain ⟨e, hi, hj⟩ := permute_distinct_pair hne hab
    rw [← integral_mul_left_eq_self (f i' j') (framePerm e)]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun Q => by simp only [f, framePerm_column, hi, hj]
  have h := frame_minor_second_moment (orthogonalHaar (m + 2)) (frameColumn s) (frameColumn t)
    i j hij (Filter.Eventually.of_forall fun Q => ⟨by simpa [pow_two] using frameColumn_gram Q s s,
      by simpa [pow_two] using frameColumn_gram Q t t, by simpa [hst] using frameColumn_gram Q s t⟩)
    (fun a b => (hc a b).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) hs
  have hpos : 0 < ((m + 2).choose 2 : ℝ) := by
    exact_mod_cast (Nat.choose_pos (show 2 ≤ m + 2 by omega))
  apply (eq_div_iff hpos.ne').2
  simpa only [Fintype.card_fin, mul_comm] using h

theorem haarTwoFrameLaw_minor_second_moment {m : ℕ} {s t i j : Fin (m + 2)}
    (hst : s ≠ t) (hij : i ≠ j) :
    (∫ p, (p.1 i * p.2 j - p.1 j * p.2 i) ^ 2 ∂haarTwoFrameLaw s t) =
      1 / ((m + 2).choose 2 : ℝ) := by
  have hc : Continuous (fun p : (Fin (m + 2) → ℝ) × (Fin (m + 2) → ℝ) =>
      (p.1 i * p.2 j - p.1 j * p.2 i) ^ 2) := by fun_prop
  rw [haarTwoFrameLaw, integral_map (continuous_twoFrameColumns s t).aemeasurable
    hc.aestronglyMeasurable]
  exact haarFrame_minor_second_moment hst hij

/-- The absolute minor of the last two columns projected to the last two axes. -/
noncomputable def haarSliceMinor (m : ℕ) (Q : FrameOrthogonal (m + 2)) : ℝ :=
  let s : Fin (m + 2) := ⟨m, by omega⟩
  let t := Fin.last (m + 1)
  |frameColumn s Q s * frameColumn t Q t - frameColumn s Q t * frameColumn t Q s|

theorem haarSliceMinor_nonneg (m : ℕ) (Q : FrameOrthogonal (m + 2)) :
    0 ≤ haarSliceMinor m Q := abs_nonneg _

theorem haarSliceMinor_moment (m : ℕ) :
    (∫ Q, (haarSliceMinor m Q) ^ 2 ∂orthogonalHaar (m + 2)) =
      1 / ((m + 2).choose 2 : ℝ) := by
  let s : Fin (m + 2) := ⟨m, by omega⟩
  let t := Fin.last (m + 1)
  have hst : s ≠ t := by
    intro h
    have hv := congrArg Fin.val h
    change m = m + 1 at hv
    omega
  simpa only [haarSliceMinor, sq_abs, s, t] using haarFrame_minor_second_moment hst hst

/-- Existence of an orthogonally invariant probability law on actual orthonormal
two-frames, together with the expectation of each squared coordinate minor. -/
theorem exists_invariant_frame_law (m : ℕ) :
    ∃ μ : Measure ((Fin (m + 2) → ℝ) × (Fin (m + 2) → ℝ)), IsProbabilityMeasure μ ∧
      (∀ R : Matrix.unitaryGroup (Fin (m + 2)) ℝ,
        MeasurePreserving (fun p : (Fin (m + 2) → ℝ) × (Fin (m + 2) → ℝ) =>
          (R.val.mulVec p.1, R.val.mulVec p.2)) μ μ) ∧
      (∀ᵐ p ∂μ, (∑ i, (p.1 i) ^ 2) = 1 ∧ (∑ i, (p.2 i) ^ 2) = 1 ∧
        (∑ i, p.1 i * p.2 i) = 0) ∧
      ∀ i j : Fin (m + 2), i ≠ j →
        (∫ p, (p.1 i * p.2 j - p.1 j * p.2 i) ^ 2 ∂μ) = 1 / ((m + 2).choose 2 : ℝ) := by
  let s : Fin (m + 2) := ⟨m, by omega⟩
  let t := Fin.last (m + 1)
  have hst : s ≠ t := by
    intro h
    have hh := congrArg Fin.val h
    change m = m + 1 at hh
    omega
  exact ⟨haarTwoFrameLaw s t, inferInstance, haarTwoFrameLaw_invariant s t,
    haarTwoFrameLaw_orthonormal hst, fun _ _ h => haarTwoFrameLaw_minor_second_moment hst h⟩

end OpaqueSets
