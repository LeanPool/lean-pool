/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.StochasticIntegral.SimpleAux
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

/-! # Covariance and representation independence of elementary Brownian sums -/

@[expose] public section

namespace PathLaws
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
variable {Ω ι : Type*} {mΩ : MeasurableSpace Ω} [Fintype ι] [DecidableEq ι]
variable {ℱ : Filtration ℝ≥0 mΩ} {T : ℝ≥0} {P : Measure Ω}
variable {a : Matrix ι ι ℝ} {B : Set.Iic T → Ω → EuclideanSpace ℝ ι}

private theorem integral_past_mul_increment
    (hB : IsBrownianVectorOn ℱ a T B P) (s t : Set.Iic T) (hst : s ≤ t)
    (X ξ : Ω → ℝ) (hX : MemLp X 2 P) (hmX : Measurable[ℱ s.val] X)
    (hξ : MemLp ξ 2 P) (hmξ : Measurable[ℱ s.val] ξ) (i : ι) :
    (∫ ω, X ω * (ξ ω * (B t ω i - B s ω i)) ∂P) = 0 := by
  have : IsProbabilityMeasure P := hB.probability
  have hY := memLp_weighted_increment hB s t hst i ξ hmξ hξ
  have hpull := condExp_mul_of_stronglyMeasurable_left hmX.stronglyMeasurable
    (hX.integrable_mul hY) (hY.integrable one_le_two)
  simp only [Pi.mul_def] at hpull
  have hz := condExp_weighted_increment_zero hB s s t le_rfl hst i ξ hmξ hξ
  calc
    _ = ∫ ω, P[(fun ω => X ω * (ξ ω * (B t ω i - B s ω i))) | ℱ s.val] ω ∂P :=
      (integral_condExp (ℱ.le s.val)).symm
    _ = 0 := by
      apply integral_eq_zero_of_ae
      filter_upwards [hpull, hz] with ω hp hzω
      simpa only [Pi.mul_apply, hzω, Pi.zero_apply, mul_zero] using hp

private theorem integral_same_cell
    (hB : IsBrownianVectorOn ℱ a T B P) (s t : Set.Iic T) (hst : s ≤ t)
    (ξ η : Ω → ℝ) (hξ : MemLp ξ 2 P) (hη : MemLp η 2 P)
    (hmξ : Measurable[ℱ s.val] ξ) (hmη : Measurable[ℱ s.val] η) (i j : ι) :
    (∫ ω, (ξ ω * (B t ω i - B s ω i)) *
      (η ω * (B t ω j - B s ω j)) ∂P) =
      a i j * ((t.val : ℝ) - (s.val : ℝ)) * ∫ ω, ξ ω * η ω ∂P := by
  have : IsProbabilityMeasure P := hB.probability
  let Δ := fun ω => B t ω - B s ω
  have hv : MemLp Δ 2 P := (hB.hasLaw_sub s t hst).memLp IsGaussian.memLp_two_id
  have hcoord (k : ι) : MemLp (fun ω => B t ω k - B s ω k) 2 P :=
    (EuclideanSpace.proj (𝕜 := ℝ) k).comp_memLp' hv
  have hz (k : ι) : (∫ ω, B t ω k - B s ω k ∂P) = 0 := by
    simpa only [one_mul] using integral_weighted_increment hB s t hst k
      (fun _ => 1) measurable_const (memLp_const 1)
  have hcov := (hB.hasLaw_sub s t hst).covariance_comp
    (EuclideanSpace.proj (𝕜 := ℝ) i).measurable.aemeasurable
    (EuclideanSpace.proj (𝕜 := ℝ) j).measurable.aemeasurable
  have hpos : (((t.val : ℝ) - (s.val : ℝ)) • a).PosSemidef :=
    hB.posSemidef.smul (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hst))
  change cov[fun ω => B t ω i - B s ω i, fun ω => B t ω j - B s ω j; P] =
    cov[fun x : EuclideanSpace ℝ ι => x i, fun x : EuclideanSpace ℝ ι => x j;
      multivariateGaussian 0 (((t.val : ℝ) - (s.val : ℝ)) • a)] at hcov
  rw [covariance_eval_multivariateGaussian hpos] at hcov
  rw [covariance_eq_sub (hcoord i) (hcoord j), hz i, hz j, mul_zero, sub_zero] at hcov
  simp only [Pi.mul_def] at hcov
  have hi : IndepFun (fun ω => ξ ω * η ω) Δ P :=
    (IndepFun_iff_Indep _ _ _).mpr
      (indep_of_indep_of_le_left (hB.indep_past s t hst).symm (hmξ.mul hmη).comap_le)
  have hi' := hi.comp measurable_id
    ((EuclideanSpace.proj (𝕜 := ℝ) i).measurable.mul
      (EuclideanSpace.proj (𝕜 := ℝ) j).measurable)
  have heq := hi'.integral_mul_eq_mul_integral
    (hξ.aestronglyMeasurable.mul hη.aestronglyMeasurable)
    ((hcoord i).aestronglyMeasurable.mul (hcoord j).aestronglyMeasurable)
  calc
    _ = ∫ ω, (ξ ω * η ω) * ((B t ω i - B s ω i) * (B t ω j - B s ω j)) ∂P := by
      congr 1; ext ω; ring
    _ = (∫ ω, ξ ω * η ω ∂P) *
        (∫ ω, (B t ω i - B s ω i) * (B t ω j - B s ω j) ∂P) := heq
    _ = _ := by rw [hcov]; simp only [Matrix.smul_apply, smul_eq_mul]; ring

private abbrev cell (B : Set.Iic T → Ω → EuclideanSpace ℝ ι)
    (s t : Set.Iic T) (ξ : Ω → ℝ) (i : ι) (ω : Ω) :=
  ξ ω * (B t ω i - B s ω i)

private theorem measurable_cell (hB : IsBrownianVectorOn ℱ a T B P)
    (s t : Set.Iic T) (hst : s ≤ t) (ξ : Ω → ℝ)
    (hm : Measurable[ℱ s.val] ξ) (i : ι) : Measurable[ℱ t.val] (cell B s t ξ i) :=
  (hm.mono (ℱ.mono hst) le_rfl).mul
    (((EuclideanSpace.proj i).measurable.comp (hB.adapted t)).sub
      ((EuclideanSpace.proj i).measurable.comp
        ((hB.adapted s).mono (ℱ.mono hst) le_rfl)))

private theorem integral_nested_cells
    (hB : IsBrownianVectorOn ℱ a T B P) (s r t : Set.Iic T)
    (hsr : s ≤ r) (hrt : r ≤ t) (ξ η : Ω → ℝ)
    (hξ : MemLp ξ 2 P) (hη : MemLp η 2 P)
    (hmξ : Measurable[ℱ s.val] ξ) (hmη : Measurable[ℱ s.val] η) (i j : ι) :
    (∫ ω, cell B s r ξ i ω * cell B s t η j ω ∂P) =
      a i j * ((r.val : ℝ) - (s.val : ℝ)) * ∫ ω, ξ ω * η ω ∂P := by
  have hX := memLp_weighted_increment hB s r hsr i ξ hmξ hξ
  have hY := memLp_weighted_increment hB s r hsr j η hmη hη
  have hZ := memLp_weighted_increment hB r t hrt j η
    (hmη.mono (ℱ.mono hsr) le_rfl) hη
  have hsplit : cell B s t η j = fun ω => cell B s r η j ω + cell B r t η j ω := by
    ext ω; dsimp only [cell]; ring
  rw [hsplit]
  simp_rw [mul_add]
  have hXY : Integrable (fun ω => cell B s r ξ i ω * cell B s r η j ω) P :=
    hX.integrable_mul hY
  have hXZ : Integrable (fun ω => cell B s r ξ i ω * cell B r t η j ω) P :=
    hX.integrable_mul hZ
  rw [integral_add hXY hXZ]
  rw [integral_same_cell hB s r hsr ξ η hξ hη hmξ hmη i j]
  have hz := integral_past_mul_increment hB r t hrt (cell B s r ξ i) η hX
    (measurable_cell hB s r hsr ξ hmξ i) hη
    (hmη.mono (ℱ.mono hsr) le_rfl) j
  rw [hz, add_zero]

private theorem integral_common_start
    (hB : IsBrownianVectorOn ℱ a T B P) (s r t : Set.Iic T)
    (hsr : s ≤ r) (hst : s ≤ t) (ξ η : Ω → ℝ)
    (hξ : MemLp ξ 2 P) (hη : MemLp η 2 P)
    (hmξ : Measurable[ℱ s.val] ξ) (hmη : Measurable[ℱ s.val] η) (i j : ι) :
    (∫ ω, cell B s r ξ i ω * cell B s t η j ω ∂P) =
      a i j * (((min r t).val : ℝ) - (s.val : ℝ)) * ∫ ω, ξ ω * η ω ∂P := by
  obtain hrt | htr := le_total r t
  · simpa only [min_eq_left hrt] using
      integral_nested_cells hB s r t hsr hrt ξ η hξ hη hmξ hmη i j
  · have hsym : a j i = a i j := hB.posSemidef.isHermitian.apply i j
    calc
      _ = ∫ ω, cell B s t η j ω * cell B s r ξ i ω ∂P := by
        congr 1; ext ω; exact mul_comm _ _
      _ = a j i * ((t.val : ℝ) - (s.val : ℝ)) * ∫ ω, η ω * ξ ω ∂P :=
        integral_nested_cells hB s t r hst htr η ξ hη hξ hmη hmξ j i
      _ = _ := by simp only [hsym, min_eq_right htr, mul_comm (η _) (ξ _)]

private theorem integral_cells_ordered
    (hB : IsBrownianVectorOn ℱ a T B P) (l r s t : Set.Iic T)
    (hlr : l ≤ r) (hst : s ≤ t) (hls : l ≤ s) (ξ η : Ω → ℝ)
    (hξ : MemLp ξ 2 P) (hη : MemLp η 2 P)
    (hmξ : Measurable[ℱ l.val] ξ) (hmη : Measurable[ℱ s.val] η) (i j : ι) :
    (∫ ω, cell B l r ξ i ω * cell B s t η j ω ∂P) =
      a i j * max 0 (((min r t).val : ℝ) - (s.val : ℝ)) * ∫ ω, ξ ω * η ω ∂P := by
  by_cases hrs : r ≤ s
  · -- Disjoint cells are orthogonal by conditioning at the later left endpoint.
    have hX := memLp_weighted_increment hB l r hlr i ξ hmξ hξ
    have hz := integral_past_mul_increment hB s t hst (cell B l r ξ i) η hX
      ((measurable_cell hB l r hlr ξ hmξ i).mono (ℱ.mono hrs) le_rfl) hη hmη j
    have hle : ((min r t).val : ℝ) ≤ (s.val : ℝ) :=
      NNReal.coe_le_coe.mpr ((min_le_left r t).trans hrs)
    rw [max_eq_left (sub_nonpos.mpr hle), mul_zero, zero_mul]
    exact hz
  · -- Split at the later left endpoint; only the common future portion survives.
    have hsr : s ≤ r := le_of_not_ge hrs
    have hmξs := hmξ.mono (ℱ.mono hls) le_rfl
    have hX := memLp_weighted_increment hB l s hls i ξ hmξ hξ
    have hY := memLp_weighted_increment hB s r hsr i ξ hmξs hξ
    have hZ := memLp_weighted_increment hB s t hst j η hmη hη
    have hsplit : cell B l r ξ i = fun ω => cell B l s ξ i ω + cell B s r ξ i ω := by
      ext ω; dsimp only [cell]; ring
    have hXZ : Integrable (fun ω => cell B l s ξ i ω * cell B s t η j ω) P :=
      hX.integrable_mul hZ
    have hYZ : Integrable (fun ω => cell B s r ξ i ω * cell B s t η j ω) P :=
      hY.integrable_mul hZ
    rw [hsplit]
    simp_rw [add_mul]
    rw [integral_add hXZ hYZ]
    have hz := integral_past_mul_increment hB s t hst (cell B l s ξ i) η hX
      (measurable_cell hB l s hls ξ hmξ i) hη hmη j
    rw [hz, zero_add, integral_common_start hB s r t hsr hst ξ η hξ hη hmξs hmη i j]
    have hle : (s.val : ℝ) ≤ ((min r t).val : ℝ) := NNReal.coe_le_coe.mpr (le_min hsr hst)
    rw [max_eq_right (sub_nonneg.mpr hle)]

private theorem integral_cells
    (hB : IsBrownianVectorOn ℱ a T B P) (l r s t : Set.Iic T)
    (hlr : l ≤ r) (hst : s ≤ t) (ξ η : Ω → ℝ)
    (hξ : MemLp ξ 2 P) (hη : MemLp η 2 P)
    (hmξ : Measurable[ℱ l.val] ξ) (hmη : Measurable[ℱ s.val] η) (i j : ι) :
    (∫ ω, cell B l r ξ i ω * cell B s t η j ω ∂P) =
      a i j * max 0 (((min r t).val : ℝ) - ((max l s).val : ℝ)) * ∫ ω, ξ ω * η ω ∂P := by
  obtain hls | hsl := le_total l s
  · simpa only [max_eq_right hls] using
      integral_cells_ordered hB l r s t hlr hst hls ξ η hξ hη hmξ hmη i j
  · have hsym : a j i = a i j := hB.posSemidef.isHermitian.apply i j
    calc
      _ = ∫ ω, cell B s t η j ω * cell B l r ξ i ω ∂P := by
        congr 1; ext ω; exact mul_comm _ _
      _ = a j i * max 0 (((min t r).val : ℝ) - (l.val : ℝ)) * ∫ ω, η ω * ξ ω ∂P :=
        integral_cells_ordered hB s t l r hst hlr hsl η ξ hη hξ hmη hmξ j i
      _ = _ := by simp only [hsym, min_comm t r, max_eq_left hsl, mul_comm (η _) (ξ _)]

private theorem time_measure_Ioc (u l r : ℝ≥0) :
    (Measure.map Real.toNNReal (volume.restrict (Icc (0 : ℝ) (u : ℝ)))).real (Ioc l r) =
      max 0 ((min r u : ℝ≥0) - (l : ℝ)) := by
  have hpre : Real.toNNReal ⁻¹' Ioc l r = Ioc (l : ℝ) (r : ℝ) := by
    ext x
    simp only [mem_preimage, mem_Ioc, Real.lt_toNNReal_iff_coe_lt, Real.toNNReal_le_iff_le_coe]
  have hinter : Ioc (l : ℝ) (r : ℝ) ∩ Icc (0 : ℝ) (u : ℝ) =
      Ioc (l : ℝ) (min (r : ℝ) (u : ℝ)) := by
    ext x
    simp only [mem_inter_iff, mem_Ioc, mem_Icc, le_min_iff]
    constructor
    · rintro ⟨⟨hl, hr⟩, _, hu⟩; exact ⟨hl, hr, hu⟩
    · rintro ⟨hl, hr, hu⟩; exact ⟨⟨hl, hr⟩, l.val_nonneg.trans hl.le, hu⟩
  rw [measureReal_def, Measure.map_apply (by fun_prop) measurableSet_Ioc,
    hpre, Measure.restrict_apply measurableSet_Ioc, hinter, Real.volume_Ioc,
    ENNReal.toReal_ofReal']
  rw [NNReal.coe_min, max_comm]

private theorem integral_time_cell [IsProbabilityMeasure P]
    (u l r s t : ℝ≥0) (ξ η : Ω → ℝ)
    (hξη : Integrable (fun ω => ξ ω * η ω) P) :
    Integrable (fun z => (if l < z.1 ∧ z.1 ≤ r then ξ z.2 else 0) *
      (if s < z.1 ∧ z.1 ≤ t then η z.2 else 0)) (timeProbabilityMeasure u P) ∧
    (∫ z, (if l < z.1 ∧ z.1 ≤ r then ξ z.2 else 0) *
      (if s < z.1 ∧ z.1 ≤ t then η z.2 else 0) ∂timeProbabilityMeasure u P) =
      max 0 (((min (min r t) u : ℝ≥0) : ℝ) - ((max l s : ℝ≥0) : ℝ)) * ∫ ω, ξ ω * η ω ∂P := by
  classical
  let A := Ioc (max l s) (min r t)
  have heq : (fun z : ℝ≥0 × Ω => (if l < z.1 ∧ z.1 ≤ r then ξ z.2 else 0) *
      (if s < z.1 ∧ z.1 ≤ t then η z.2 else 0)) =
      fun z => (A.indicator (fun _ => (1 : ℝ))) z.1 * (ξ z.2 * η z.2) := by
    ext z
    simp only [A, Set.indicator_apply, mem_Ioc, max_lt_iff, le_min_iff]
    by_cases h₁ : l < z.1 <;> by_cases h₂ : z.1 ≤ r <;>
      by_cases h₃ : s < z.1 <;> by_cases h₄ : z.1 ≤ t <;> simp [h₁, h₂, h₃, h₄]
  rw [heq]
  have hA : Integrable (A.indicator (fun _ => (1 : ℝ)))
      (Measure.map Real.toNNReal (volume.restrict (Icc (0 : ℝ) (u : ℝ)))) :=
    (integrable_const 1).indicator measurableSet_Ioc
  refine ⟨hA.mul_prod hξη, ?_⟩
  change (∫ z, (A.indicator (fun _ => (1 : ℝ))) z.1 * (ξ z.2 * η z.2)
    ∂(Measure.map Real.toNNReal (volume.restrict (Icc (0 : ℝ) (u : ℝ)))).prod P) = _
  calc
    _ = (∫ v, A.indicator (fun _ => (1 : ℝ)) v
      ∂Measure.map Real.toNNReal (volume.restrict (Icc (0 : ℝ) (u : ℝ)))) *
        ∫ ω, ξ ω * η ω ∂P := integral_prod_mul _ _
    _ = _ := by
      rw [integral_indicator_const 1 measurableSet_Ioc, smul_eq_mul, mul_one, time_measure_Ioc]


private theorem time_min (x y : Set.Iic T) : (min x y).val = min x.val y.val := by
  obtain h | h := le_total x y
  · rw [min_eq_left h, min_eq_left (show x.val ≤ y.val from h)]
  · rw [min_eq_right h, min_eq_right (show y.val ≤ x.val from h)]

private theorem time_max (x y : Set.Iic T) : (max x y).val = max x.val y.val := by
  obtain h | h := le_total x y
  · rw [max_eq_right h, max_eq_right (show x.val ≤ y.val from h)]
  · rw [max_eq_left h, max_eq_left (show y.val ≤ x.val from h)]

private theorem integral_clipped_cells
    (hB : IsBrownianVectorOn ℱ a T B P) (l r s t u : Set.Iic T)
    (hlr : l ≤ r) (hst : s ≤ t) (ξ η : Ω → ℝ)
    (hξ : MemLp ξ 2 P) (hη : MemLp η 2 P)
    (hmξ : Measurable[ℱ l.val] ξ) (hmη : Measurable[ℱ s.val] η) (i j : ι) :
    (∫ ω, cell B (min l u) (min r u) ξ i ω * cell B (min s u) (min t u) η j ω ∂P) =
      a i j * ∫ z, (if l.val < z.1 ∧ z.1 ≤ r.val then ξ z.2 else 0) *
        (if s.val < z.1 ∧ z.1 ≤ t.val then η z.2 else 0) ∂timeProbabilityMeasure u.val P := by
  have : IsProbabilityMeasure P := hB.probability
  rw [(integral_time_cell u.val l.val r.val s.val t.val ξ η (hξ.integrable_mul hη)).2]
  by_cases hl : l ≤ u
  · by_cases hs : s ≤ u
    · have hc := integral_cells hB l (min r u) s (min t u)
        (le_min hlr hl) (le_min hst hs) ξ η hξ hη hmξ hmη i j
      simpa only [min_eq_left hl, min_eq_left hs, min_assoc, min_left_comm,
        min_comm, min_self, time_min, time_max, mul_assoc] using hc
    · have hus : u ≤ s := le_of_not_ge hs
      have hle : min (min r.val t.val) u.val ≤ max l.val s.val :=
        (min_le_right _ _).trans (hus.trans (le_max_right _ _))
      rw [max_eq_left (sub_nonpos.mpr (NNReal.coe_le_coe.mpr hle))]
      simp only [min_eq_right hus, min_eq_right (hus.trans hst), cell,
        sub_self, mul_zero, integral_zero, zero_mul]
  · have hul : u ≤ l := le_of_not_ge hl
    have hle : min (min r.val t.val) u.val ≤ max l.val s.val :=
      (min_le_right _ _).trans (hul.trans (le_max_left _ _))
    rw [max_eq_left (sub_nonpos.mpr (NNReal.coe_le_coe.mpr hle))]
    simp only [min_eq_right hul, min_eq_right (hul.trans hlr), cell,
      sub_self, mul_zero, zero_mul, integral_zero]

private theorem memLp_clipped_cell
    (hB : IsBrownianVectorOn ℱ a T B P) (l r u : Set.Iic T) (hlr : l ≤ r)
    (ξ : Ω → ℝ) (hξ : MemLp ξ 2 P) (hmξ : Measurable[ℱ l.val] ξ) (i : ι) :
    MemLp (cell B (min l u) (min r u) ξ i) 2 P := by
  change MemLp (fun ω => ξ ω * (B (min r u) ω i - B (min l u) ω i)) 2 P
  have : IsProbabilityMeasure P := hB.probability
  by_cases hl : l ≤ u
  · simpa only [min_eq_left hl] using
      memLp_weighted_increment hB l (min r u) (le_min hlr hl) i ξ hmξ hξ
  · have hul : u ≤ l := le_of_not_ge hl
    simpa only [cell, min_eq_right hul, min_eq_right (hul.trans hlr), sub_self, mul_zero] using
      (memLp_const (0 : ℝ) : MemLp (fun _ : Ω => (0 : ℝ)) 2 P)

private theorem memLp_time_cell [IsProbabilityMeasure P]
    (u l r : ℝ≥0) (ξ : Ω → ℝ) (hξ : MemLp ξ 2 P) :
    MemLp (fun z => if l < z.1 ∧ z.1 ≤ r then ξ z.2 else 0) 2
      (timeProbabilityMeasure u P) := by
  classical
  have hc := hξ.comp_snd (Measure.map Real.toNNReal
    (volume.restrict (Icc (0 : ℝ) (u : ℝ))))
  change MemLp (fun z : ℝ≥0 × Ω => if l < z.1 ∧ z.1 ≤ r then ξ z.2 else 0) 2
    ((Measure.map Real.toNNReal (volume.restrict (Icc (0 : ℝ) (u : ℝ)))).prod P)
  have hIoc : MeasurableSet (Prod.fst ⁻¹' Ioc l r : Set (ℝ≥0 × Ω)) :=
    measurableSet_Ioc.preimage measurable_fst
  convert hc.indicator hIoc.nullMeasurableSet using 1
  ext z
  simp only [Set.indicator_apply, mem_preimage, mem_Ioc]

private theorem integral_sum_mul_sum {A : Type*} {mA : MeasurableSpace A} {μ : Measure A}
    {m n : ℕ} {F : Fin m → A → ℝ} {G : Fin n → A → ℝ}
    (hF : ∀ k, MemLp (F k) 2 μ) (hG : ∀ l, MemLp (G l) 2 μ) :
    (∫ ω, (∑ k, F k ω) * (∑ l, G l ω) ∂μ) =
      ∑ k, ∑ l, ∫ ω, F k ω * G l ω ∂μ := by
  have hp (k : Fin m) (l : Fin n) : Integrable (fun ω => F k ω * G l ω) μ :=
    (hF k).integrable_mul (hG l)
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [integral_finsetSum _ (fun k _ => integrable_finsetSum _ (fun l _ => hp k l))]
  apply Finset.sum_congr rfl
  intro k _
  exact integral_finsetSum _ (fun l _ => hp k l)

/-- The elementary Brownian covariance identity. Taking `H = K` and
`i = j` gives the isometry; a zero matrix entry gives orthogonality.
Both coefficients may observe the entire filtration. This is the step
calculation underlying [BI-3.4a] and [BI-4.5]. -/
theorem PredictableElementary.integral_brownianSum_mul_provider
    (H K : PredictableElementary ℱ T P)
    (hB : IsBrownianVectorOn ℱ a T B P) (i j : ι) (u : Set.Iic T) :
    Integrable (fun ω => H.brownianSum B i u ω * K.brownianSum B j u ω) P ∧
      Integrable (fun z => H.process z.1 z.2 * K.process z.1 z.2)
        (timeProbabilityMeasure u.val P) ∧
      (∫ ω, H.brownianSum B i u ω * K.brownianSum B j u ω ∂P) =
        a i j * ∫ z, H.process z.1 z.2 * K.process z.1 z.2
          ∂timeProbabilityMeasure u.val P := by
  classical
  have : IsProbabilityMeasure P := hB.probability
  let F := fun k => cell B (min (H.left k) u) (min (H.right k) u) (H.coeff k) i
  let G := fun l => cell B (min (K.left l) u) (min (K.right l) u) (K.coeff l) j
  let U := fun k (z : ℝ≥0 × Ω) =>
    if (H.left k).val < z.1 ∧ z.1 ≤ (H.right k).val then H.coeff k z.2 else 0
  let V := fun l (z : ℝ≥0 × Ω) =>
    if (K.left l).val < z.1 ∧ z.1 ≤ (K.right l).val then K.coeff l z.2 else 0
  have hF k : MemLp (F k) 2 P := memLp_clipped_cell hB _ _ u (H.left_le_right k)
    _ (H.memLp_coeff k) (H.measurable_coeff k) i
  have hG l : MemLp (G l) 2 P := memLp_clipped_cell hB _ _ u (K.left_le_right l)
    _ (K.memLp_coeff l) (K.measurable_coeff l) j
  have hU k : MemLp (U k) 2 (timeProbabilityMeasure u.val P) :=
    memLp_time_cell _ _ _ _ (H.memLp_coeff k)
  have hV l : MemLp (V l) 2 (timeProbabilityMeasure u.val P) :=
    memLp_time_cell _ _ _ _ (K.memLp_coeff l)
  refine ⟨(H.memLp_brownianSum_provider hB i u).integrable_mul
    (K.memLp_brownianSum_provider hB j u), ?_, ?_⟩
  · exact (memLp_finsetSum _ (fun k _ => hU k)).integrable_mul
      (memLp_finsetSum _ (fun l _ => hV l))
  · -- Expand both finite sums and apply the refined two-cell covariance calculation.
    change (∫ ω, (∑ k, F k ω) * (∑ l, G l ω) ∂P) =
      a i j * ∫ z, (∑ k, U k z) * (∑ l, V l z) ∂timeProbabilityMeasure u.val P
    rw [integral_sum_mul_sum hF hG, integral_sum_mul_sum hU hV, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro l _
    exact integral_clipped_cells hB (H.left k) (H.right k) (K.left l) (K.right l) u
      (H.left_le_right k) (K.left_le_right l) (H.coeff k) (K.coeff l)
      (H.memLp_coeff k) (K.memLp_coeff l) (H.measurable_coeff k) (K.measurable_coeff l) i j

omit [Fintype ι] [DecidableEq ι] in
private theorem brownianSum_add (H K : PredictableElementary ℱ T P)
    (i : ι) (u : Set.Iic T) (ω : Ω) :
    (elementaryAdd H K).brownianSum B i u ω =
      H.brownianSum B i u ω + K.brownianSum B i u ω := by
  classical
  change (∑ k : Fin (H.count + K.count), Fin.addCases H.coeff K.coeff k ω *
    (B (min (Fin.addCases H.right K.right k) u) ω i -
      B (min (Fin.addCases H.left K.left k) u) ω i)) = _
  rw [Fin.sum_univ_add]
  simp only [Fin.addCases_left, Fin.addCases_right, PredictableElementary.brownianSum]

omit [Fintype ι] [DecidableEq ι] in
private theorem brownianSum_smul (c : ℝ) (H : PredictableElementary ℱ T P)
    (i : ι) (u : Set.Iic T) (ω : Ω) :
    (elementarySmul c H).brownianSum B i u ω = c * H.brownianSum B i u ω := by
  classical
  change (∑ k, (c * H.coeff k ω) *
    (B (min (H.right k) u) ω i - B (min (H.left k) u) ω i)) =
      c * ∑ k, H.coeff k ω * (B (min (H.right k) u) ω i - B (min (H.left k) u) ω i)
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun _ _ => mul_assoc _ _ _)

/-- An almost-everywhere linear relation between elementary integrands
gives the same relation between their sums, independently of their
interval representations. This permits the `L²` extension in
[BI-3.4a] and [BI-4.5]. -/
theorem PredictableElementary.brownianSum_linear_provider
    (H K L : PredictableElementary ℱ T P)
    (hB : IsBrownianVectorOn ℱ a T B P) (c d : ℝ)
    (hL : ∀ᵐ z ∂timeProbabilityMeasure T P,
      L.process z.1 z.2 = c * H.process z.1 z.2 + d * K.process z.1 z.2)
    (i : ι) (u : Set.Iic T) :
    L.brownianSum B i u =ᵐ[P]
      fun ω => c * H.brownianSum B i u ω + d * K.brownianSum B i u ω := by
  have : IsProbabilityMeasure P := hB.probability
  let N := elementaryAdd L (elementaryAdd (elementarySmul (-c) H) (elementarySmul (-d) K))
  -- Form the difference process, which vanishes on the full time-probability space.
  have hN : ∀ᵐ z ∂timeProbabilityMeasure T P, N.process z.1 z.2 = 0 := by
    filter_upwards [hL] with z hz
    dsimp only [N]
    rw [process_add, process_add, process_smul, process_smul, hz]
    ring
  -- The shorter-horizon measure is dominated by the full-horizon measure.
  have hμ : timeProbabilityMeasure u.val P ≤ timeProbabilityMeasure T P := by
    apply Measure.prod_mono _ le_rfl
    apply Measure.map_mono _ (by fun_prop)
    apply Measure.restrict_mono _ le_rfl
    intro x hx
    exact ⟨hx.1, hx.2.trans (NNReal.coe_le_coe.mpr u.property)⟩
  have hNu := (MeasureTheory.ae_mono hμ) hN
  obtain ⟨hint, _, hcov⟩ := N.integral_brownianSum_mul_provider N hB i i u
  have htime : (∫ z, N.process z.1 z.2 * N.process z.1 z.2 ∂timeProbabilityMeasure u.val P) = 0 :=
      by
    apply integral_eq_zero_of_ae
    filter_upwards [hNu] with z hz
    simp only [hz, zero_mul, Pi.zero_apply]
  rw [htime, mul_zero] at hcov
  -- Zero square expectation identifies the random variables almost everywhere.
  have hsq := (integral_eq_zero_iff_of_nonneg
    (fun ω => mul_self_nonneg (N.brownianSum B i u ω)) hint).mp hcov
  filter_upwards [hsq] with ω hω
  change N.brownianSum B i u ω * N.brownianSum B i u ω = 0 at hω
  have hz := mul_self_eq_zero.mp hω
  dsimp only [N] at hz
  rw [brownianSum_add, brownianSum_add, brownianSum_smul, brownianSum_smul] at hz
  linarith only [hz]

end PathLaws
end
