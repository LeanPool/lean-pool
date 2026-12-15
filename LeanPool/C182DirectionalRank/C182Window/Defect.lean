/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.C182DirectionalRank.C182Joint.Fields

/-! For a penalizing spatial field, shift the physical finite pencil to a
hole determinant against the positive missing-weight measure. This removes
the outer-window dependence except for the support of the defect. -/

@[expose] public section
noncomputable section
open MeasureTheory Filter Finset C182Joint C182Fredholm
open scoped ComplexConjugate ENNReal
namespace C182Window
variable {X I : Type*} [MeasurableSpace X]
/-- The measure obtained by weighting `μ` by the nonnegative part of `1 - g`. -/
def defect (μ : Measure X) (g : X → ℝ) := μ.withDensity (fun y => ENNReal.ofReal (1-g y))
theorem defect_le (μ : Measure X) (g : X → ℝ) (hn : ∀ y, 0 ≤ g y) :
    defect μ g ≤ μ := by
  calc
    _ ≤ μ.withDensity 1 := withDensity_mono (Eventually.of_forall fun y => by
      change ENNReal.ofReal (1-g y) ≤ 1
      rw [←ENNReal.ofReal_one];exact ENNReal.ofReal_le_ofReal (by linarith [hn y]))
    _ = μ := withDensity_one
theorem defect_local (vol : Measure X) {A : Set X} (hA : MeasurableSet A)
    {g : X → ℝ} (off : ∀ y ∉ A, g y = 1) :
    defect (vol.restrict A) g = defect vol g := by
  rw [defect,←withDensity_indicator hA]
  apply congrArg (Measure.withDensity vol)
  funext y;by_cases hy : y ∈ A <;> simp [hy,off]
theorem pencil_defect [DecidableEq I] (μ : Measure X) (φ : I → X → ℂ) (x : I → ℝ)
    (hi : ∀ i j, Integrable (fun y => φ i y * conj (φ j y)) μ) (ho : Ort μ φ x)
    (a g : X → ℝ) (ha : Measurable a) (hg : Measurable g)
    (hs : ∀ y, (a y) ^ 2 = g y) (hb : ∀ y, g y ≤ 1) (s : Finset I) :
    pencil μ x φ a s = 1 - sectionGram (defect μ g) φ s := by
  classical
  have hm := cross_marked μ φ hi a ha (B:=1) (fun y => (hs y).trans_le (hb y))
  ext i j
  let F := fun y => φ i.val y * conj (φ j.val y)
  let M := fun y => marked a φ i.val y * conj (marked a φ j.val y)
  have sub : (∫ y, F y ∂defect μ g) = (∫ y, F y ∂μ) - ∫ y, M y ∂μ := by
    have hme : Measurable (fun y => ENNReal.ofReal (1-g y)) := (measurable_const.sub
        hg).ennreal_ofReal
    rw [defect,integral_withDensity_eq_integral_toReal_smul hme
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top),←integral_sub (hi _ _) (hm _ _)]
    apply integral_congr_ae;apply Eventually.of_forall;intro y
    change (ENNReal.ofReal (1-g y)).toReal • F y = F y - M y
    rw [ENNReal.toReal_ofReal (sub_nonneg.mpr (hb y))]
    simp only [F,M,marked,map_mul,Complex.conj_ofReal,
      Complex.real_smul,Complex.ofReal_sub,Complex.ofReal_one,← hs y,Complex.ofReal_pow]
    ring
  change Matrix.diagonal (fun j : s => ((1-x j.val:ℝ):ℂ)) i j + ∫ y, M y ∂μ =
    (1 : Matrix s s ℂ) i j - ∫ y, F y ∂defect μ g
  rw [sub,show (∫ y, F y ∂μ) = _ from ho i.val j.val]
  by_cases e : i=j
  · subst j;simp;ring
  · simp [e,show i.val ≠ j.val from fun eq => e (Subtype.ext eq)]
theorem ae_zero_of_ort [DecidableEq I] (μ : Measure X) (φ : I → X → ℂ) (x : I → ℝ)
    (hi : ∀ i j, Integrable (fun y => φ i y * conj (φ j y)) μ) (ho : Ort μ φ x)
    {i : I} (hz : x i = 0) : ∀ᵐ y ∂μ, φ i y = 0 := by
  have h := ho i i
  have hr := congrArg Complex.re h
  simp only [ite_true,hz,Complex.ofReal_zero,Complex.zero_re] at hr
  have nn (y : X) : (φ i y * conj (φ i y)).re = ‖φ i y‖^2 := by rw [Complex.mul_conj'];norm_cast
  have zero := (integral_eq_zero_iff_of_nonneg (f:=fun y => (φ i y * conj (φ i y)).re)
    (fun y => by change 0 ≤ (φ i y * conj (φ i y)).re; rw [nn]; positivity) (hi i
        i).re).mp ((integral_re (hi i i)).trans hr)
  filter_upwards [zero] with y hy
  simpa [nn] using hy
omit [MeasurableSpace X] in
theorem field_range {m} (W : Fin m → Set X) (z : Fin m → ℝ) (hz : ∀ i, z i ∈ Set.Icc 0 1) (y : X) :
    siteField W z y ∈ Set.Icc 0 1 := by
  classical
  refine ⟨Finset.prod_nonneg fun i _ => pow_nonneg (hz i).1 _,?_⟩
  apply Finset.prod_le_one₀ (fun i _ => pow_nonneg (hz i).1 _)
  intro i _;exact pow_le_one₀ (hz i).1 (hz i).2
omit [MeasurableSpace X] in
theorem field_off {m} {W : Fin m → Set X} {A : Set X} (sub : ∀ i, W i ⊆ A)
    (z : Fin m → ℝ) (y : X) (hy : y ∉ A) : siteField W z y = 1 := by
  classical
  have ho (i) : y ∉ W i := fun h => hy (sub i h)
  simp [siteField,ho]
end C182Window
