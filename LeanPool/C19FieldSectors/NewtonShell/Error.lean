/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/- Adapted from the MIT-licensed LeanGravityDerivation Newton shell extension. -/
module

public import LeanPool.C19FieldSectors.NewtonShell.Native

/-! # Uniform separated-detector estimates -/

@[expose] public section

namespace LeanEinstein.Stage2.NewtonShell

noncomputable section

open Filter Topology MeasureTheory Set BigOperators
open scoped Stage2
open Stage1Native Stage1Native.SharedAction V37WeakSourceBalance

/-- The asymptotic coefficient of the native unit-source Green kernel. -/
def greenConstant : ℝ := 1 / (4 * Real.pi)

theorem greenConstant_pos : 0 < greenConstant := by
  unfold greenConstant
  positivity

theorem green_error_at_large_radius {η : ℝ} (hη : 0 < η) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ i : Site, L < latticeRadius i →
      |latticeRadius i * c19SliceKernel i - greenConstant| ≤ η := by
  let bad : Set Site := {i | ¬ |latticeRadius i * c19SliceKernel i - greenConstant| ≤ η}
  have he : ∀ᶠ i : Site in cofinite, |latticeRadius i * c19SliceKernel i - greenConstant| ≤ η := by
    filter_upwards [Metric.tendsto_nhds.mp c19_slice_kernel_asymptotic η hη] with i hi
    exact le_of_lt (by simpa only [Real.dist_eq, greenConstant] using hi)
  have hfinite : bad.Finite := eventually_cofinite.mp he
  obtain ⟨L, hL⟩ := (hfinite.image latticeRadius).bddAbove
  refine ⟨max 0 L, le_max_left _ _, fun i hi => ?_⟩
  by_contra! hf
  have hb : i ∈ bad := not_le.mpr hf
  exact (not_le.mpr ((le_max_right 0 L).trans_lt hi)) (hL ⟨i, hb, rfl⟩)

/-- A quantitative inverse-distance comparison at physical gap δ. The two
terms account, respectively, for the native kernel error and the cell rounding
of both endpoints. -/
theorem separated_kernel_error {a d δ η : ℝ} (ha : 0 < a) (hδ : 0 < δ)
    (hd : δ ≤ d) (haδ : 8 * a ≤ δ) {i : Site}
    (hround : |a * latticeRadius i - d| ≤ 4 * a)
    (hgreen : |latticeRadius i * c19SliceKernel i - greenConstant| ≤ η) :
    |c19SliceKernel i / a / χref - greenConstant / d / χref| ≤
      η / (δ / 2 * χref) + (greenConstant * (4 * a)) / (δ / 2 * δ * χref) := by
  let r := latticeRadius i
  let z := a * r
  have hχ : 0 < χref := by norm_num
  have hd' : 0 < d := hδ.trans_le hd
  have hz : δ / 2 ≤ z := by
    have h := (abs_le.mp hround).1
    change -(4 * a) ≤ z - d at h
    linarith
  have hz' : 0 < z := (half_pos hδ).trans_le hz
  have hr : r ≠ 0 := by
    intro h
    have he : z = 0 := by simp [z, h]
    exact hz'.ne' he
  have he :
      c19SliceKernel i / a / χref - greenConstant / d / χref =
        (r * c19SliceKernel i - greenConstant) / (z * χref) +
        greenConstant * (d - z) / (z * d * χref) := by
    dsimp [z]
    field_simp [ha.ne', hd'.ne', hχ.ne', show latticeRadius i ≠ 0 from hr]
    ring
  rw [he]
  apply (abs_add_le _ _).trans
  simp only [abs_div, abs_mul, abs_of_pos greenConstant_pos,
    abs_of_pos hz', abs_of_pos hd', abs_of_pos hχ]
  apply add_le_add
  · apply div_le_div₀ ((abs_nonneg _).trans hgreen) hgreen (by positivity)
    exact mul_le_mul_of_nonneg_right hz hχ.le
  · have hzround : |d - z| ≤ 4 * a := by
      rw [abs_sub_comm d z]
      exact hround
    exact div_le_div₀ (mul_nonneg greenConstant_pos.le (by positivity))
      (mul_le_mul_of_nonneg_left hzround greenConstant_pos.le) (by positivity)
      (mul_le_mul_of_nonneg_right (mul_le_mul hz hd hδ.le hz'.le) hχ.le)


/-- Uniform small-spacing kernel error at every detector-source pair with a
common positive separation. No angular assumption on the lattice is used. -/
theorem uniform_kernel {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) :
    ∃ A : ℝ, 0 < A ∧ ∀ a : ℝ, 0 < a → a < A →
      ∀ y x : PhysicalSpace, δ ≤ ‖y - x‖ →
        |c19SliceKernel (cellOf a y - cellOf a x) / a / χref -
          greenConstant / ‖y - x‖ / χref| ≤ ε := by
  have hχ : 0 < χref := by norm_num
  let η := ε * (δ / 2 * χref) / 2
  have hη : 0 < η := by dsimp [η]; positivity
  obtain ⟨L, hL, hgreen⟩ := green_error_at_large_radius hη
  let B := δ / (8 * (L + 1))
  let C := (ε / 2 * (δ / 2 * δ * χref)) / (4 * greenConstant)
  have hB : 0 < B := by dsimp [B]; positivity
  have hC : 0 < C := by dsimp [C]; positivity [greenConstant_pos]
  refine ⟨min B C, lt_min hB hC, fun a ha hs y x hd => ?_⟩
  have hab := lt_of_lt_of_le hs (min_le_left B C)
  have hac := lt_of_lt_of_le hs (min_le_right B C)
  have hLa := (lt_div_iff₀ (by positivity : 0 < 8 * (L + 1))).mp hab
  have h8 : 8 * a ≤ δ := by nlinarith only [hLa, mul_nonneg ha.le hL]
  let i := cellOf a y - cellOf a x
  have hround := cubic_rounding ha y x
  have hrad : L < latticeRadius i := by
    have hlow := (abs_le.mp hround).1
    change -(4 * a) ≤ a * latticeRadius i - ‖y - x‖ at hlow
    have hscale : a * L < a * latticeRadius i := by
      nlinarith only [hLa, hlow, hd, ha, mul_nonneg ha.le hL]
    exact lt_of_mul_lt_mul_left hscale ha.le
  have he := separated_kernel_error ha hδ hd h8 hround (hgreen i hrad)
  refine he.trans ?_
  have h1 : η / (δ / 2 * χref) = ε / 2 := by
    dsimp [η]
    field_simp [hδ.ne', hχ.ne']
  have h2 : greenConstant * (4 * a) / (δ / 2 * δ * χref) ≤ ε / 2 := by
    apply (div_le_iff₀ (by positivity)).2
    have h := (lt_div_iff₀ (by positivity [greenConstant_pos] : 0 < 4 * greenConstant)).mp hac
    nlinarith only [h.le]
  linarith

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]

/-- Quadrature on the exact same cells used by the history. -/
theorem clock_as_kernel_integral (X : Ω → PhysicalSpace) (hX : Measurable X) (R : ℝ)
    (bounded : ∀ x, ‖X x‖ ≤ R) {a : ℝ} (ha : 0 < a) (t : ℕ) (y : PhysicalSpace) :
    cellDent (bodyProfile μ X R a) a t (cellOf a y) =
      ∫ x, c19SliceKernel (cellOf a y - cellOf a (X x)) / a / χref ∂μ := by
  classical
  let C := cover R a
  let p := loadAt μ X a
  have hin x : cellOf a (X x) ∈ C := in_cover ha _ (bounded x)
  have out (i : Site) (hi : i ∉ C) : p i = 0 := by
    have empty : (fun x => cellOf a (X x)) ⁻¹' {i} = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro x hx
      have eq : cellOf a (X x) = i := hx
      exact hi (eq ▸ hin x)
    simp [p, loadAt, cellMass, empty]
  have hcell : Measurable (fun x => cellOf a (X x)) := by
    apply Measurable.of_eval
    intro j
    exact Measurable.floor (((PiLp.continuous_apply 2 _ j).measurable.comp hX).div_const _)
  have hmeas := measured_cells C p out a ha t
  rw [show bodyProfile μ X R a = potential C p from rfl, hmeas.2.2.1,
    ← cell_quadrature μ _ hcell C hin (fun j => c19SliceKernel (cellOf a y - j) / a / χref)]
  unfold potential
  simp only [Finset.sum_div]
  exact Finset.sum_congr rfl fun _ _ => by
    dsimp [p, loadAt]
    ring

/-- Source integrals converge uniformly for all detectors with a common
minimum separation. The bound uses total measured support weight only. -/
theorem uniform_clock_integral (X : Ω → PhysicalSpace) (hX : Measurable X) (R : ℝ)
    (bounded : ∀ x, ‖X x‖ ≤ R) {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) :
    ∃ A : ℝ, 0 < A ∧ ∀ a : ℝ, 0 < a → a < A → ∀ t (y : PhysicalSpace),
      (∀ x, δ ≤ ‖y - X x‖) →
      |cellDent (bodyProfile μ X R a) a t (cellOf a y) -
        (∫ x, greenConstant / ‖y - X x‖ / χref ∂μ)| ≤ ε * μ.real univ := by
  obtain ⟨A, hA, hker⟩ := uniform_kernel hδ hε
  refine ⟨A, hA, fun a ha haA t y hsep => ?_⟩
  rw [clock_as_kernel_integral μ X hX R bounded ha t y]
  let f := fun x => c19SliceKernel (cellOf a y - cellOf a (X x)) / a / χref
  let g := fun x => greenConstant / ‖y - X x‖ / χref
  have hm : Measurable (fun x => cellOf a (X x)) := by
    apply Measurable.of_eval
    intro j
    exact Measurable.floor (((PiLp.continuous_apply 2 _ j).measurable.comp hX).div_const _)
  have hf : Measurable f :=
    (measurable_of_countable (fun i : Site => c19SliceKernel (cellOf a y - i) / a / χref)).comp hm
  have hg : Measurable g :=
    (measurable_const.div (measurable_const.sub hX).norm).div_const _
  have hχ : 0 < χref := by norm_num
  have hgap (x : Ω) : 0 < ‖y - X x‖ := hδ.trans_le (hsep x)
  have hgInt : Integrable g μ := by
    apply (integrable_const (greenConstant / δ / χref)).mono' hg.aestronglyMeasurable
    filter_upwards with x
    have hc := greenConstant_pos
    rw [Real.norm_of_nonneg (by dsimp [g]; positivity [hgap x])]
    exact div_le_div_of_nonneg_right
      (div_le_div_of_nonneg_left greenConstant_pos.le hδ (hsep x)) hχ.le
  have hdiff (x : Ω) : ‖f x - g x‖ ≤ ε := by
    simpa only [Real.norm_eq_abs, f, g] using hker a ha haA y (X x) (hsep x)
  have hfg : Integrable (fun x => f x - g x) μ := by
    exact (integrable_const ε).mono' (hf.sub hg).aestronglyMeasurable (ae_of_all _ hdiff)
  have hfInt : Integrable f μ := by
    apply (hfg.add hgInt).congr
    exact ae_of_all _ fun x => by simp only [Pi.add_apply, sub_add_cancel]
  change |(∫ x, f x ∂μ) - (∫ x, g x ∂μ)| ≤ _
  rw [← integral_sub hfInt hgInt, ← Real.norm_eq_abs]
  exact norm_integral_le_of_norm_le_const (ae_of_all _ hdiff)

end

end LeanEinstein.Stage2.NewtonShell
