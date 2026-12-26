/-
Copyright (c) 2026 k.a.256 and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: k.a.256 and contributors
-/
module

public import LeanPool.FourTranslations.Fan
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! # The area convention agrees with planar Lebesgue measure

Split the unit square into congruent halves and apply the determinant
change of variables. Lines have zero area, so the closed radial
triangles may be summed without any boundary convention.
-/
@[expose] public section

namespace FourTranslations
open MeasureTheory Set
open scoped ComplexConjugate ENNReal
noncomputable section

variable {a b c : ℂ}

theorem null_line (ab : a ≠ b) : volume {z | turn a b z = 0} = 0 := by
  let L : Submodule ℝ ℂ :=
    { carrier := {z | cross (b - a) z = 0}
      zero_mem' := cross_zero _
      add_mem' := fun {x y} hx hy => by
        change cross (b - a) (x + y) = 0
        rw [cross_add, hx, hy, add_zero]
      smul_mem' := fun s x hx => by
        change cross (b - a) (s • x) = 0
        rw [cross_smul, hx, mul_zero] }
  have ne : L ≠ ⊤ := by
    intro h
    have g : Complex.I * (b - a) ∈ L := h.symm ▸ Submodule.mem_top
    have eq (x : ℂ) : cross x (Complex.I * x) = ‖x‖^2 := by
      simp [cross_def, Complex.sq_norm, Complex.normSq_apply]
    exact (pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr ab.symm)))
      ((eq _).symm.trans g)
  have e : {z | turn a b z = 0} = (fun x => -a + x) ⁻¹' (L : Set ℂ) := by
    ext x
    change cross (b - a) (x - a) = 0 ↔ cross (b - a) (-a + x) = 0
    rw [sub_eq_neg_add x a]
  rw [e, measure_preimage_add, Measure.addHaar_submodule _ _ ne]

private def basic := {z : ℂ | 0 ≤ z.re ∧ 0 ≤ z.im ∧ z.re + z.im ≤ 1}

private theorem basic_volume : volume basic = ENNReal.ofReal (1 / 2) := by
  let J := Icc (0 : ℝ) 1
  let B := Complex.measurableEquivRealProd ⁻¹' (J ×ˢ J)
  let H := (fun z : ℂ => -(-(1 + Complex.I) + z)) ⁻¹' basic
  have desc (z : ℂ) : z ∈ H ↔ z.re ≤ 1 ∧ z.im ≤ 1 ∧ 1 ≤ z.re + z.im := by
    change - (-(1 + Complex.I) + z) ∈ basic ↔ _
    simp only [basic, mem_ofPred_eq, Complex.neg_re, Complex.neg_im, Complex.add_re, Complex.add_im,
      Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im]
    constructor <;> rintro ⟨a, b, c⟩ <;> refine ⟨?_, ?_, ?_⟩ <;> linarith
  have union : basic ∪ H = B := by
    ext z
    rw [mem_union, desc]
    change (_ ∨ _) ↔ z.re ∈ J ∧ z.im ∈ J
    simp only [J, mem_Icc, basic, mem_ofPred_eq]
    constructor
    · rintro (⟨a, b, c⟩|⟨a, b, c⟩) <;> refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
    rintro ⟨⟨a, b⟩, c, d⟩
    rcases le_total (z.re + z.im) 1 with e | e
    · exact .inl ⟨a, c, e⟩
    exact .inr ⟨b, d, e⟩
  have dis : AEDisjoint volume basic H := by
    change volume (basic ∩ H) = 0
    apply measure_mono_null _ (null_line (by intro h; simpa using congrArg Complex.re h : (1 : ℂ) ≠
      Complex.I))
    rintro z ⟨⟨_, _, a⟩, h⟩
    have b := ((desc z).mp h).2.2
    simp only [mem_ofPred_eq, turn, cross_def, Complex.sub_re, Complex.sub_im,
      Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im]
    linarith
  have meas : MeasurableSet basic :=
    ((isClosed_le continuous_const Complex.continuous_re).inter
      ((isClosed_le continuous_const Complex.continuous_im).inter
      (isClosed_le (Complex.continuous_re.add Complex.continuous_im)
        continuous_const))).measurableSet
  have m : volume B = 1 := by
    have j : MeasurableSet J := measurableSet_Icc
    unfold B
    rw [Complex.volume_preserving_equiv_real_prod.measure_preimage (j.prod j).nullMeasurableSet]
    change (volume.prod volume) (J ×ˢ J) = 1
    rw [Measure.prod_prod]
    norm_num [J, Real.volume_Icc]
  have v : volume H = volume basic := by
    change volume ((fun z : ℂ => -(1 + Complex.I) + z) ⁻¹'
      ((fun z : ℂ => -z) ⁻¹' basic)) = volume basic
    rw [measure_preimage_add]
    simpa only [abs_inv, abs_pow, abs_neg, abs_one, one_pow, inv_one, ENNReal.ofReal_one, one_mul,
      neg_smul, one_smul] using Measure.addHaar_preimage_smul volume (by norm_num : (-1 : ℝ) ≠ 0)
        basic
  have sum := measure_union₀' meas.nullMeasurableSet dis
  rw [union, v, m] at sum
  have ne : volume basic ≠ ⊤ := by intro h; rw [h] at sum; simp at sum
  have g := congrArg ENNReal.toReal sum
  rw [ENNReal.toReal_one, ENNReal.toReal_add ne ne] at g
  rw [← ENNReal.ofReal_toReal ne, show (volume basic).toReal = 1 / 2 by linarith]

private def frame (p q : ℂ) : ℂ →ₗ[ℝ] ℂ where
  toFun z := z.re • p + z.im • q
  map_add' x y := by simp only [Complex.add_re, Complex.add_im, add_smul]; abel
  map_smul' t x := by simp only [Complex.smul_re, Complex.smul_im, smul_add, smul_assoc,
    RingHom.id_apply]

private theorem frame_det (p q : ℂ) : LinearMap.det (frame p q) = cross p q := by
  rw [← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, Complex.coe_basisOneI, Complex.coe_basisOneI_repr,
    frame, cross_def, mul_comm]

private theorem image_triangle (h : 0 < turn a b c) :
    triangle a b c = (fun y => a + y) '' (frame (b - a) (c - a) '' basic) := by
  let f := frame (b - a) (c - a)
  have ne : LinearMap.det f ≠ 0 := by rw [show f = frame _ _ from rfl, frame_det]; exact h.ne'
  have sur : Function.Surjective f := (f.equivOfDetNeZero ne).surjective
  have inj : Function.Injective f := (f.equivOfDetNeZero ne).injective
  ext x
  obtain ⟨z, hz⟩ := sur (x - a)
  have e : x = a + f z := by rw [hz]; abel
  rw [e, (add_right_injective a).mem_set_image, inj.mem_set_image]
  have t : turn a b (a + f z) = z.im * turn a b c := by
    change turn a b (a + (z.re • (b - a) + z.im • (c - a))) = _
    rw [turn, add_sub_cancel_left, cross_add, cross_smul, cross_self, mul_zero, zero_add,
      cross_smul, turn]
  have u : turn c a (a + f z) = z.re * turn a b c := by
    rw [turn_cyc, turn, cross_comm]
    change - cross (c - a) ((a + (z.re • (b - a) + z.im • (c - a))) - a) = _
    rw [add_sub_cancel_left, cross_add, cross_smul, cross_smul, cross_self, mul_zero, add_zero,
      cross_comm, turn]; ring
  have v : turn b c (a + f z) = (1 - (z.re + z.im)) * turn a b c := by
    linarith only [t, u, turns a b c (a + f z)]
  simp only [triangle, mem_ofPred_eq, t, u, v, mul_nonneg_iff_of_pos_right h, sub_nonneg, basic]
  tauto

theorem triangle_volume (h : 0 < turn a b c) :
    volume (triangle a b c) = ENNReal.ofReal (turn a b c / 2) := by
  rw [image_triangle h, image_add_left, measure_preimage_add, Measure.addHaar_image_linearMap,
    frame_det, basic_volume,← ENNReal.ofReal_mul (abs_nonneg _)]
  rw [← show turn a b c = cross (b - a) (c - a) from rfl, abs_of_pos h,← div_eq_mul_one_div]


private def wallsOf (f : Face) :=
  {x | turn f.a f.b x = 0} ∪ {x | turn f.b f.c x = 0} ∪ {x | turn f.c f.a x = 0}

private theorem walls_null (f : Face) : volume (wallsOf f) = 0 :=
  measure_union_null (measure_union_null (null_line (first_ne f.pos)) (null_line (next_ne f.pos)))
    (null_line (last_ne f.pos))

private theorem off_walls {f : Face} {x : ℂ} (hx : x ∈ f.closed) (e : x ∉ wallsOf f) :
    x ∈ f.openSet := by
  simp only [wallsOf, mem_union, mem_ofPred_eq, not_or] at e
  exact ⟨lt_of_le_of_ne hx.1 (Ne.symm e.1.1), lt_of_le_of_ne hx.2.1 (Ne.symm e.1.2),
    lt_of_le_of_ne hx.2.2 (Ne.symm e.2)⟩

theorem regular_volume {n : ℕ} {r : ℂ} (hn : 3 ≤ n) (hr : r ≠ 0) (o : ℂ) :
    volume (regular n o r) = ENNReal.ofReal (area n r) := by
  let f := fan hn hr o
  let T (i : ℕ) := (f i).closed
  have e : regular n o r = ⋃ i ∈ Finset.range n, T i := by
    ext v; simp [regular, T, f, fan, vertex, Face.closed]
  have dis (i : ℕ) (hi : i ∈ Finset.range n) (j : ℕ) (hj : j ∈ Finset.range n)
      (ne : i ≠ j) : AEDisjoint volume (T i) (T j) := by
    change volume (T i ∩ T j) = 0
    apply measure_mono_null _ (measure_union_null (walls_null (f i)) (walls_null (f j)))
    rintro x ⟨a, b⟩
    refine Classical.byContradiction fun h => ?_
    exact ne (sector_unique (x := x) (o := o) hn hr (Finset.mem_range.mp hi) (Finset.mem_range.mp
      hj)
      (off_walls (f := f i) (x := x) a (fun v => h (Or.inl v))) (off_walls (f := f j) (x := x) b
        (fun v => h (Or.inr v))))
  have p := radial_pos hn hr 0
  rw [radial_zero] at p
  have v (i : ℕ) : volume (T i) = ENNReal.ofReal (cross r (radial n r 1) / 2) := by
    rw [show T i = triangle o (vertex n o r i) (vertex n o r (i + 1)) from rfl,
      triangle_volume (fan_pos hn hr o i)]
    have g := cross_radial n r 0
    rw [radial_zero] at g
    simp only [vertex, turn, add_sub_cancel_left, cross_radial, g]
  rw [e, measure_biUnion_finset₀ (fun _ hi _ hj ne => dis _ hi _ hj ne)
    (fun i _ => (closed_triangle _ _ _).measurableSet.nullMeasurableSet)]
  simp only [v,← ENNReal.ofReal_sum_of_nonneg (fun _ _ => (div_pos p (by norm_num : (0 : ℝ)<2)).le),
    Finset.sum_const, Finset.card_range, nsmul_eq_mul, area, mul_div_assoc]

end
end FourTranslations
