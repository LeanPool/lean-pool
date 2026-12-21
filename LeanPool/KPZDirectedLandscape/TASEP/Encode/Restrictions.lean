/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.TASEP.Encode.Transfers
public import LeanPool.KPZDirectedLandscape.TASEP.Array.Triangle2
public import LeanPool.KPZDirectedLandscape.TASEP.Layer.Kernel
import LeanPool.KPZDirectedLandscape.TASEP.Encode.BlockSign2
import LeanPool.KPZDirectedLandscape.TASEP.Layer.Void
import LeanPool.KPZDirectedLandscape.TASEP.Minors.Forced3
import LeanPool.KPZDirectedLandscape.TASEP.Schur.Determinant
import LeanPool.KPZDirectedLandscape.TASEP.Layer.Inverse
import LeanPool.KPZDirectedLandscape.TASEP.Layer.PathForward2
import Mathlib.Probability.ConditionalProbability

/-! Restricted signed sums, normalized correlations and void probabilities in the finite rectangle.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal NNReal Topology

namespace KPZDirectedLandscape.TASEP

open Classical in
private theorem eq_rectangle_encoding {N : ℕ} {L U : ℤ} (A : RectangleSortedArray N L U)
    (S : Finset (RectanglePoint N L U))
    (h : ∀ p : RectanglePoint N L U, p ∈ S ↔ arrayHasPoint A.val (p.1, p.2.val)) :
    S = (rectangleSortedArrayEquiv N L U A).val :=
  Finset.ext fun p => (h p).trans (mem_rectangleSortedArrayEquiv A p).symm

open Classical in
private theorem exists_rectangle_encoding {N : ℕ} {L U : ℤ} (A : RectangleSortedArray N L U)
    (E : Finset (RectanglePoint N L U) → Prop) :
    (∃ S : Finset (RectanglePoint N L U), E S ∧
      (∀ p : RectanglePoint N L U, p ∈ S ↔ arrayHasPoint A.val (p.1, p.2.val))) ↔
      E (rectangleSortedArrayEquiv N L U A).val := by
  constructor
  · rintro ⟨S, hE, h⟩
    rwa [eq_rectangle_encoding A S h] at hE
  · intro hE
    exact ⟨_, hE, mem_rectangleSortedArrayEquiv A⟩

open Classical in
theorem sum_rectangle_forcedMinor {N : ℕ} {L U : ℤ} (g : ℤ → Fin N → ℝ)
    (E : Finset (RectanglePoint N L U) → Prop) :
    (∑ S ∈ Finset.univ.powerset with E S, forcedMinor (rectangleL g) S) =
      (-1 : ℝ) ^ N * ∑ A ∈ rectangleArrays N L U with arrayInterlaces A,
        if ∃ S : Finset (RectanglePoint N L U), E S ∧
          (∀ p : RectanglePoint N L U, p ∈ S ↔ arrayHasPoint A (p.1, p.2.val)) then
            arrayTerminalWeight g A else 0 := by
  classical
  let e := rectangleSortedArrayEquiv N L U
  let encodes (A : ParticleArray N) := ∃ S : Finset (RectanglePoint N L U), E S ∧
    ∀ p : RectanglePoint N L U, p ∈ S ↔ arrayHasPoint A (p.1, p.2.val)
  let valid (S : Finset (RectanglePoint N L U)) :=
    ∃ h : rectangleBalanced S, arrayInterlaces (e.symm ⟨S, h⟩).val
  let subsets := Finset.univ.powerset.filter E
  let arrays := (rectangleArrays N L U).filter arrayInterlaces
  change (∑ S ∈ subsets, forcedMinor (rectangleL g) S) =
    (-1 : ℝ) ^ N * ∑ A ∈ arrays, if encodes A then arrayTerminalWeight g A else 0
  have hs : (∑ S ∈ subsets.filter valid, forcedMinor (rectangleL g) S) =
      ∑ S ∈ subsets, forcedMinor (rectangleL g) S := by
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro S hS hn
    have hv : ¬valid S := fun h => hn (Finset.mem_filter.mpr ⟨hS, h⟩)
    by_cases h : rectangleBalanced S
    · let A := e.symm ⟨S, h⟩
      have he : (e A).val = S := congrArg Subtype.val (e.apply_symm_apply ⟨S, h⟩)
      have hi : ¬arrayInterlaces A.val := fun ha => hv ⟨h, ha⟩
      rw [← he]
      exact (rectangle_forcedMinor_sorted g A).trans (by rw [ite_eq_right hi, mul_zero])
    · exact rectangle_forcedMinor_zero_of_unbalanced g S h
  rw [← hs, ← Finset.sum_filter, Finset.mul_sum]
  let decode (S : Finset (RectanglePoint N L U)) (hS : S ∈ subsets.filter valid) :
      RectangleSortedArray N L U := e.symm ⟨S, (Finset.mem_filter.mp hS).2.choose⟩
  have hdecode (S : Finset (RectanglePoint N L U)) (hS : S ∈ subsets.filter valid) :
      (e (decode S hS)).val = S := congrArg Subtype.val (e.apply_symm_apply _)
  have hInter (S : Finset (RectanglePoint N L U)) (hS : S ∈ subsets.filter valid) :
      arrayInterlaces (decode S hS).val := (Finset.mem_filter.mp hS).2.choose_spec
  refine Finset.sum_bij (fun S hS => (decode S hS).val) ?_ ?_ ?_ ?_
  · intro S hS
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨(decode S hS).property.1, hInter S hS⟩, ?_⟩
    apply (exists_rectangle_encoding (decode S hS) E).mpr
    change E (e (decode S hS)).val
    rw [hdecode S hS]
    exact (Finset.mem_filter.mp (Finset.mem_filter.mp hS).1).2
  · intro S hS T hT he
    have hAT : decode S hS = decode T hT := Subtype.ext he
    rw [← hdecode S hS, ← hdecode T hT, hAT]
  · intro A hA
    obtain ⟨hmem, hinter⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp hA).1
    let B : RectangleSortedArray N L U := ⟨A, hmem, strictMono_arrayRow A hinter⟩
    have hS : (e B).val ∈ subsets.filter valid := by
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), ?_⟩, ?_⟩
      · exact (exists_rectangle_encoding B E).mp (Finset.mem_filter.mp hA).2
      · exact ⟨(e B).property, by rw [e.symm_apply_apply]; exact hinter⟩
    refine ⟨(e B).val, hS, ?_⟩
    have hd : decode (e B).val hS = B := e.injective (Subtype.ext (hdecode (e B).val hS))
    exact congrArg Subtype.val hd
  · intro S hS
    calc
      _ = forcedMinor (rectangleL g) (e (decode S hS)).val :=
        congrArg (forcedMinor (rectangleL g)) (hdecode S hS).symm
      _ = _ := by rw [rectangle_forcedMinor_sorted, ite_eq_left (hInter S hS)]

open Classical in
theorem rectangle_one_sub_W_det_ne_zero {N : ℕ} {L U : ℤ} :
    (1 - (rectangleW : Matrix (RectanglePoint N L U) (RectanglePoint N L U) ℝ)).det ≠ 0 := by
  refine forward_matrix_det_ne_zero_of_pow_eq_zero _ N (forward_matrix_pow_eq_zero Prod.fst _ ?_)
  intro p q hpq
  by_contra hn
  exact hpq (ite_eq_right fun h => hn (show p.1.val < q.1.val by omega))

open Classical in
/-- The total signed array weight in the finite window. -/
noncomputable def rectangleSignedMass {N : ℕ} (L U : ℤ) (g : ℤ → Fin N → ℝ) : ℝ :=
  ∑ A ∈ rectangleArrays N L U with arrayInterlaces A, arrayTerminalWeight g A

open Classical in
/-- Adding the optional identity sums the signed array weights with the common sign. -/
theorem rectangle_total_minor_det {N : ℕ} {L U : ℤ} (g : ℤ → Fin N → ℝ) :
    (Matrix.fromBlocks 0 rectangleB (rectangleC g)
      (1 - rectangleW : Matrix (RectanglePoint N L U) (RectanglePoint N L U) ℝ)).det =
      (-1 : ℝ) ^ N * rectangleSignedMass L U g := by
  classical
  have he := det_add_optional_identity (rectangleL g : Matrix
    (Fin N ⊕ RectanglePoint N L U) (Fin N ⊕ RectanglePoint N L U) ℝ) Finset.univ
  simp only [Finset.mem_univ, ite_true, Matrix.diagonal_one, Finset.sdiff_self,
    Finset.empty_subset, Finset.filter_true] at he
  rw [rectangleL, signed_layer_add_optional_one] at he
  rw [he]
  have h := sum_rectangle_forcedMinor (L := L) (U := U) g (fun _ => True)
  simp only [true_and, rectangleL, Finset.filter_true] at h
  rw [h, rectangleSignedMass]
  congr 1
  apply Finset.sum_congr rfl
  intro A hA
  obtain ⟨hb, hi⟩ := Finset.mem_filter.mp hA
  let B : RectangleSortedArray N L U := ⟨A, hb, strictMono_arrayRow A hi⟩
  have hex : ∃ S : Finset (RectanglePoint N L U),
      ∀ p : RectanglePoint N L U, p ∈ S ↔ arrayHasPoint A (p.1, p.2.val) :=
    ⟨_, mem_rectangleSortedArrayEquiv B⟩
  rw [ite_eq_left hex]

open Classical in
/-- A nonzero array partition function gives a nonsingular finite moment matrix. -/
theorem rectangle_moment_det_ne_zero {N : ℕ} {L U : ℤ} (g : ℤ → Fin N → ℝ)
    (hZ : rectangleSignedMass L U g ≠ 0) :
    ((rectangleB *
      (1 - rectangleW : Matrix (RectanglePoint N L U) (RectanglePoint N L U) ℝ)⁻¹) *
        rectangleC g).det ≠ 0 := by
  intro he
  have full := rectangle_total_minor_det (L := L) (U := U) g
  rw [det_schur_fromBlocks_eq_det_mul_det_neg _ _ _ _ rectangle_one_sub_W_det_ne_zero,
    sub_zero, Matrix.det_neg, he, mul_zero, mul_zero] at full
  exact (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) hZ) full.symm

open Classical in
private theorem rectangle_normalize_minor {N : ℕ} {L U : ℤ}
    (g : ℤ → Fin N → ℝ) (hZ : rectangleSignedMass L U g ≠ 0)
    (E : Finset (RectanglePoint N L U) → Prop) (r : ℝ)
    (h : (∑ S ∈ Finset.univ.powerset with E S, forcedMinor (rectangleL g) S) =
      (Matrix.fromBlocks 0 rectangleB (rectangleC g)
        (1 - rectangleW : Matrix (RectanglePoint N L U) (RectanglePoint N L U) ℝ)).det * r) :
    (∑ A ∈ rectangleArrays N L U with arrayInterlaces A,
      if ∃ S : Finset (RectanglePoint N L U), E S ∧
        (∀ p : RectanglePoint N L U, p ∈ S ↔ arrayHasPoint A (p.1, p.2.val)) then
          arrayTerminalWeight g A else 0) / rectangleSignedMass L U g = r := by
  rw [sum_rectangle_forcedMinor, rectangle_total_minor_det, mul_assoc] at h
  exact (div_eq_iff hZ).mpr
    ((mul_left_cancel₀ (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) h).trans (mul_comm _ _))

open Classical in
/-- The normalized weight of arrays containing the prescribed points is a kernel minor. -/
theorem rectangle_correlations {N : ℕ} {L U : ℤ} (g : ℤ → Fin N → ℝ)
    (hZ : rectangleSignedMass L U g ≠ 0) (O : Finset (RectanglePoint N L U)) :
    let K := signedLayerKernel rectangleB (rectangleC g) (1 - rectangleW)
      rectangle_one_sub_W_det_ne_zero (rectangle_moment_det_ne_zero g hZ)
    (∑ A ∈ rectangleArrays N L U with arrayInterlaces A,
      if ∀ p ∈ O, arrayHasPoint A (p.1, p.2.val) then arrayTerminalWeight g A else 0) /
        rectangleSignedMass L U g =
      (K.submatrix (fun a : O => a.val) (fun a : O => a.val)).det := by
  classical
  dsimp only
  let K := signedLayerKernel rectangleB (rectangleC g) (1 - rectangleW)
    rectangle_one_sub_W_det_ne_zero (rectangle_moment_det_ne_zero g hZ)
  have h := rectangle_normalize_minor g hZ (fun S => O ⊆ S)
    ((K.submatrix (fun a : O => a.val) (fun a : O => a.val)).det) (by
      have hc := signed_layer_correlations rectangleB (rectangleC g) rectangleW
        rectangle_one_sub_W_det_ne_zero (rectangle_moment_det_ne_zero g hZ) O
      dsimp only [K] at hc ⊢
      rw [← hc]
      refine Finset.sum_congr (Finset.filter_congr_decidable _ _ _) (fun _ _ => rfl))
  refine (congrArg (fun x : ℝ => x / rectangleSignedMass L U g) ?_).trans h
  apply Finset.sum_congr rfl
  intro A hA
  obtain ⟨hb, hi⟩ := Finset.mem_filter.mp hA
  let B : RectangleSortedArray N L U := ⟨A, hb, strictMono_arrayRow A hi⟩
  have he : (∃ S : Finset (RectanglePoint N L U), O ⊆ S ∧
      (∀ p : RectanglePoint N L U, p ∈ S ↔ arrayHasPoint A (p.1, p.2.val))) ↔
      ∀ p ∈ O, arrayHasPoint A (p.1, p.2.val) :=
    (exists_rectangle_encoding B (fun S => O ⊆ S)).trans
      ⟨fun h p hp => (mem_rectangleSortedArrayEquiv B p).mp (h hp),
        fun h p hp => (mem_rectangleSortedArrayEquiv B p).mpr (h p hp)⟩
  by_cases hp : ∀ p ∈ O, arrayHasPoint A (p.1, p.2.val)
  · rw [ite_eq_left hp, ite_eq_left (he.mpr hp)]
  · rw [ite_eq_right hp, ite_eq_right (mt he.mp hp)]

open Classical in
/-- The normalized weight of arrays avoiding the prescribed points is the corresponding
minor of the complementary kernel. -/
theorem rectangle_void {N : ℕ} {L U : ℤ} (g : ℤ → Fin N → ℝ)
    (hZ : rectangleSignedMass L U g ≠ 0) (O : Finset (RectanglePoint N L U)) :
    let K := signedLayerKernel rectangleB (rectangleC g) (1 - rectangleW)
      rectangle_one_sub_W_det_ne_zero (rectangle_moment_det_ne_zero g hZ)
    (∑ A ∈ rectangleArrays N L U with arrayInterlaces A,
      if ∀ p ∈ O, ¬arrayHasPoint A (p.1, p.2.val) then arrayTerminalWeight g A else 0) /
        rectangleSignedMass L U g =
      (1 - K.submatrix (fun a : O => a.val) (fun a : O => a.val)).det := by
  classical
  dsimp only
  let K := signedLayerKernel rectangleB (rectangleC g) (1 - rectangleW)
    rectangle_one_sub_W_det_ne_zero (rectangle_moment_det_ne_zero g hZ)
  have h := rectangle_normalize_minor g hZ (fun S => Disjoint S O)
    ((1 - K.submatrix (fun a : O => a.val) (fun a : O => a.val)).det) (by
      have hc := signed_layer_void rectangleB (rectangleC g) rectangleW
        rectangle_one_sub_W_det_ne_zero (rectangle_moment_det_ne_zero g hZ) O
      dsimp only [K] at hc ⊢
      rw [← hc]
      refine Finset.sum_congr (Finset.filter_congr_decidable _ _ _) (fun _ _ => rfl))
  refine (congrArg (fun x : ℝ => x / rectangleSignedMass L U g) ?_).trans h
  apply Finset.sum_congr rfl
  intro A hA
  obtain ⟨hb, hi⟩ := Finset.mem_filter.mp hA
  let B : RectangleSortedArray N L U := ⟨A, hb, strictMono_arrayRow A hi⟩
  have he : (∃ S : Finset (RectanglePoint N L U), Disjoint S O ∧
      (∀ p : RectanglePoint N L U, p ∈ S ↔ arrayHasPoint A (p.1, p.2.val))) ↔
      ∀ p ∈ O, ¬arrayHasPoint A (p.1, p.2.val) := by
    refine (exists_rectangle_encoding B (fun S => Disjoint S O)).trans ?_
    rw [disjoint_comm, Finset.disjoint_left]
    simp only [mem_rectangleSortedArrayEquiv]
    exact ⟨fun h _ hp => h hp, fun h _ hp => h _ hp⟩
  by_cases hp : ∀ p ∈ O, ¬arrayHasPoint A (p.1, p.2.val)
  · rw [ite_eq_left hp, ite_eq_left (he.mpr hp)]
  · rw [ite_eq_right hp, ite_eq_right (mt he.mp hp)]

end KPZDirectedLandscape.TASEP
