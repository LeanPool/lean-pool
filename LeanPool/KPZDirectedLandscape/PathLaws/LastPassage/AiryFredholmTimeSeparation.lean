/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.AirySpectralTimeSymmetries
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.AiryKernelTimeDecoupling
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianFredholmConvergence
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.FredholmBlockFactorization

/-! # Airy fredholm time separation -/

@[expose] public section

namespace PathLaws
open Filter MeasureTheory Set
open scoped Topology

/-- Both cross-block branches of `physicalAirySpectralKernel` decay as their
clock separation grows, by `physical_airyContour_spectral_branches_decay`. -/
theorem physicalAirySpectralKernel_cross_decay (x y : ℝ) :
    Tendsto (fun t : ℝ => physicalAirySpectralKernel t x y) atTop (𝓝 0) ∧
    Tendsto (fun t : ℝ => physicalAirySpectralKernel (-t) x y) atTop (𝓝 0) := by
  -- Eventually the positive separation selects the negative-energy branch.
  have h := physical_airyContour_spectral_branches_decay x y
  have hp : Tendsto (fun t : ℝ => physicalAirySpectralKernel t x y) atTop (𝓝 0) := by
    apply h.2.2.2.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    simp [physicalAirySpectralKernel, ht, physicalAiryProfile]
  -- The reversed separation selects the positive-energy branch.
  have hn : Tendsto (fun t : ℝ => physicalAirySpectralKernel (-t) x y) atTop (𝓝 0) := by
    apply h.2.2.1.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    simp [physicalAirySpectralKernel, show ¬ 0 < -t by linarith, physicalAiryProfile]
  exact ⟨hp, hn⟩


/-- A single contour offset gives the shared spatial product bound, by
`exists_airyContour_exp_bound`. The contour integrals are integrable. -/
theorem physicalAiryProfile_shared_product_bound {c : ℝ} (hc : 0 < c) :
    (∀ u : ℝ, Integrable (airyVertical u 1) ∧ Integrable (airyVertical u c)) ∧
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x y z : ℝ,
      |physicalAiryProfile (x+z) * physicalAiryProfile (y+z)| ≤
        C^2 * Real.exp (-c*(x+y)) * Real.exp (-2*c*z) := by
  -- Shift both contours by the same positive offset.
  obtain ⟨_, hi, C, hC, hbound⟩ := exists_airyContour_exp_bound hc
  have heq (u : ℝ) : physicalAiryProfile u =
      (∫ t : ℝ, airyVertical u 1 t).re / (2 * Real.pi) := by
    have hv : airyVertical u 1 = fun t : ℝ => Complex.exp
        ((1 + (t : ℂ)*Complex.I)^3/3 - (u : ℂ)*(1 + (t : ℂ)*Complex.I)) := by
      funext t
      simp only [airyVertical, airyEntire, Complex.ofReal_one]
      congr 1
      norm_num
      ring
    rw [hv]
    change physicalAiryProfile u = RCLike.re (∫ t : ℝ, Complex.exp
      ((1 + (t : ℂ)*Complex.I)^3/3 - (u : ℂ)*(1 + (t : ℂ)*Complex.I))) / (2 * Real.pi)
    rw [← integral_re (airyContour_exponential_integrable u)]
    change physicalAiryProfile u = (∫ t : ℝ, (Complex.exp
      ((1 + (t : ℂ)*Complex.I)^3/3 - (u : ℂ)*(1 + (t : ℂ)*Complex.I))).re) / (2 * Real.pi)
    unfold physicalAiryProfile
    ring
  refine ⟨hi, C, hC, fun x y z => ?_⟩
  -- Multiply the two contour estimates and combine their exponential factors.
  rw [abs_mul]
  calc
    _ ≤ (C * Real.exp (-c*(x+z))) * (C * Real.exp (-c*(y+z))) := by
      gcongr <;> simpa only [heq] using hbound _
    _ = _ := by
      calc
        _ = C^2 * (Real.exp (-c*(x+z)) * Real.exp (-c*(y+z))) := by ring
        _ = C^2 * Real.exp ((-c*(x+z)) + (-c*(y+z))) := by rw [Real.exp_add]
        _ = C^2 * Real.exp ((-c*(x+y)) + (-2*c*z)) := by congr 2; ring
        _ = _ := by rw [Real.exp_add]; ring

/-- The exponential majorants for the two branches are integrable, with the
half-line integrals given by `integral_exp_mul_Ioi` and `integral_exp_mul_Iic`. -/
theorem airy_time_separation_majorants {c δ : ℝ} (hc : 0 < c) (hδ : 2 * c < δ) :
    IntegrableOn (fun z : ℝ => Real.exp ((-2*c)*z)) (Ioi 0) ∧
    IntegrableOn (fun z : ℝ => Real.exp ((δ-2*c)*z)) (Iio 0) ∧
    (∫ z in Ioi (0 : ℝ), Real.exp ((-2*c)*z)) = 1/(2*c) ∧
    (∫ z in Iio (0 : ℝ), Real.exp ((δ-2*c)*z)) = 1/(δ-2*c) := by
  -- The two exponential rates have the required signs.
  have hp : -2*c < 0 := by linarith
  have hn : 0 < δ-2*c := by linarith
  refine ⟨integrableOn_exp_mul_Ioi hp 0, ?_, ?_, ?_⟩
  · exact (integrableOn_exp_mul_Iic hn 0).mono_set Iio_subset_Iic_self
  · rw [integral_exp_mul_Ioi hp]
    simp only [mul_zero, Real.exp_zero]
    ring
  · rw [← integral_Iic_eq_integral_Iio, integral_exp_mul_Iic hn]
    simp

/-- The physical spectral entry has a common spatial envelope, by
`physicalAirySpectralKernel_integrability` and `airy_time_separation_majorants`. -/
theorem physicalAirySpectralKernel_shared_bound {c δ : ℝ} (hc : 0 < c)
    (hδ : 2 * c < δ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ d x y : ℝ, (d ≤ 0 ∨ δ ≤ d) →
      |physicalAirySpectralKernel d x y| ≤ B * Real.exp (-c*x) * Real.exp (-c*y) := by
  -- Use one contour offset and the larger of the two integrated constants.
  obtain ⟨_, C, hC, hprod⟩ := physicalAiryProfile_shared_product_bound hc
  obtain ⟨hip, hin, hep, hen⟩ := airy_time_separation_majorants hc hδ
  let M := max (1/(2*c)) (1/(δ-2*c))
  have hM : 0 ≤ M := (by positivity : 0 ≤ 1/(2*c)).trans (le_max_left _ _)
  refine ⟨C^2 * M, mul_nonneg (sq_nonneg _) hM, fun d x y hd => ?_⟩
  let A := C^2 * Real.exp (-c*(x+y))
  have hA : 0 ≤ A := by dsimp [A]; positivity
  let f := fun z : ℝ => Real.exp (d*z) * physicalAiryProfile (x+z) *
    physicalAiryProfile (y+z)
  have hi := (physicalAirySpectralKernel_integrability d x y).2
  have hcompare (s : Set ℝ) (hs : MeasurableSet s) (k : ℝ)
      (hf : IntegrableOn f s) (hg : IntegrableOn (fun z : ℝ => Real.exp (k*z)) s)
      (hk : ∀ z ∈ s, d*z + (-2*c)*z ≤ k*z) :
      |∫ z in s, f z| ≤ A * ∫ z in s, Real.exp (k*z) := by
    -- Move the product bound under the norm integral on the chosen half-line.
    rw [← integral_const_mul]
    calc
      _ ≤ ∫ z in s, ‖f z‖ := by
        rw [← Real.norm_eq_abs]; exact norm_integral_le_integral_norm f
      _ ≤ _ := by
        apply integral_mono_ae hf.norm (hg.const_mul A)
        filter_upwards [ae_restrict_mem hs] with z hz
        rw [Real.norm_eq_abs, show f z = Real.exp (d*z) *
          (physicalAiryProfile (x+z) * physicalAiryProfile (y+z)) by
            simp only [f, mul_assoc], abs_mul, abs_of_pos (Real.exp_pos _)]
        calc
          _ ≤ Real.exp (d*z) * (A * Real.exp ((-2*c)*z)) :=
            mul_le_mul_of_nonneg_left (hprod x y z) (Real.exp_pos _).le
          _ = A * Real.exp (d*z + (-2*c)*z) := by rw [Real.exp_add]; ring
          _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (hk z hz)) hA
  have hb : |physicalAirySpectralKernel d x y| ≤ A * M := by
    -- The occupied branch uses z > 0. The other branch uses z < 0.
    rcases hd with hd | hd
    · simp only [physicalAirySpectralKernel, ite_eq_right (not_lt.mpr hd)]
      simp only [ite_eq_right (not_lt.mpr hd)] at hi
      refine (hcompare _ measurableSet_Ioi _ hi hip (fun z hz => ?_)).trans ?_
      · exact add_le_of_nonpos_left (mul_nonpos_of_nonpos_of_nonneg hd (le_of_lt hz))
      · rw [hep]
        exact mul_le_mul_of_nonneg_left (le_max_left _ _) hA
    · have hp : 0 < d := by linarith
      simp only [physicalAirySpectralKernel, ite_eq_left hp, abs_neg]
      simp only [ite_eq_left hp] at hi
      refine (hcompare _ measurableSet_Iio _ hi hin (fun z hz => ?_)).trans ?_
      · have hm := mul_le_mul_of_nonpos_right hd (le_of_lt hz)
        linarith
      · rw [hen]
        exact mul_le_mul_of_nonneg_left (le_max_right _ _) hA
  convert hb using 1
  dsimp [A]
  rw [show -c*(x+y) = -c*x + -c*y by ring, Real.exp_add]
  ring

/-- The spectral entry is measurable by integrating its two measurable branches, as in
`physicalAirySpectralKernel_integrability`. -/
theorem measurable_physicalAiry_entry {X : Type*} [MeasurableSpace X]
    {d u v : X → ℝ} (hd : Measurable d) (hu : Measurable u) (hv : Measurable v) :
    Measurable (fun p => physicalAirySpectralKernel (d p) (u p) (v p)) := by
  -- Integrate each jointly measurable branch against its fixed half-line measure.
  have ha : Measurable physicalAiryProfile := continuous_airyContour.2.measurable
  have hf : Measurable (fun p : X × ℝ =>
      Real.exp (d p.1 * p.2) * physicalAiryProfile (u p.1 + p.2) *
        physicalAiryProfile (v p.1 + p.2)) :=
    ((Real.measurable_exp.comp ((hd.comp measurable_fst).mul measurable_snd)).mul
      (ha.comp ((hu.comp measurable_fst).add measurable_snd))).mul
      (ha.comp ((hv.comp measurable_fst).add measurable_snd))
  have hbranch (s : Set ℝ) :
      Measurable (fun p => ∫ z in s, Real.exp (d p * z) * physicalAiryProfile (u p + z) *
        physicalAiryProfile (v p + z)) :=
    (hf.stronglyMeasurable.integral_prod_right' (ν := volume.restrict s)).measurable
  exact ((hbranch (Iio 0)).neg).ite (measurableSet_lt measurable_const hd) (hbranch (Ioi 0))

/-- A common positive lower bound for nonzero forward gaps within each clock
block in the Airy Fredholm time-separation estimate. -/
theorem exists_airy_clock_gap {k l : ℕ} (t : Fin k → ℝ) (s : Fin l → ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧
      (∀ i j, t j - t i ≤ 0 ∨ δ ≤ t j - t i) ∧
      (∀ i j, s j - s i ≤ 0 ∨ δ ≤ s j - s i) := by
  classical
  -- Include 1 so the set of positive gaps has a minimum even for empty blocks.
  let gaps (n : ℕ) (a : Fin n → ℝ) :=
    (Finset.univ : Finset (Fin n × Fin n)).image (fun p => a p.2 - a p.1)
  let G := insert 1 ((gaps k t ∪ gaps l s).filter (fun x => 0 < x))
  have h1 : (1 : ℝ) ∈ G := Finset.mem_insert_self _ _
  let δ := G.min' ⟨1, h1⟩
  have hδ : 0 < δ := by
    rcases Finset.mem_insert.mp (G.min'_mem ⟨1, h1⟩) with h | h
    · rw [show δ = 1 from h]; norm_num
    · exact (Finset.mem_filter.mp h).2
  have hgap (x : ℝ) (hx : x ∈ gaps k t ∪ gaps l s) : x ≤ 0 ∨ δ ≤ x := by
    rcases le_or_gt x 0 with hn | hp
    · exact Or.inl hn
    · exact Or.inr (G.min'_le _ (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hx, hp⟩)))
  exact ⟨δ, hδ, G.min'_le _ h1,
    fun i j => hgap _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ (i,j)))),
    fun i j => hgap _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ
      (i,j))))⟩

/-- The two fixed, threshold-masked Airy Fredholm series factor in the
time-separation limit. Entrywise decay comes from
`physicalAirySpectralKernel_cross_decay`. The series limit and its product are
given by `tendsto_fredholm_expansion` and `fredholm_direct_sum_series`. -/
theorem tendsto_physicalAiry_fredholm_time_separation {k l : ℕ}
    (t : Fin k → ℝ) (s : Fin l → ℝ) (a b : ℝ)
    (h : Fin k → ℝ) (g : Fin l → ℝ)
    (ha : ∀ i, a ≤ h i) (hb : ∀ j, b ≤ g j)
    (T : ℕ → ℝ) (hT : Tendsto T atTop atTop) :
    let X := Fin k × ℝ
    let Y := Fin l × ℝ
    let μ : Measure X := Measure.count.prod (volume.restrict (Ioi a))
    let ν : Measure Y := Measure.count.prod (volume.restrict (Ioi b))
    let ρ : Measure (X ⊕ Y) := μ.map Sum.inl + ν.map Sum.inr
    let clock (r : ℝ) : X ⊕ Y → ℝ := Sum.elim (fun x => t x.1) (fun y => s y.1 + r)
    let coord : X ⊕ Y → ℝ := Sum.elim Prod.snd Prod.snd
    let active : X ⊕ Y → Prop :=
      Sum.elim (fun x => h x.1 < x.2) (fun y => g y.1 < y.2)
    let K (r : ℝ) (x y : X ⊕ Y) :=
      @ite ℝ (active x ∧ active y) (Classical.propDecidable _)
        (physicalAirySpectralKernel (clock r y - clock r x) (coord x) (coord y))
        0
    let L (x y : X) := K 0 (.inl x) (.inl y)
    let R (x y : Y) := K 0 (.inr x) (.inr y)
    (∀ m, Integrable (fun x : Fin m → X => (Matrix.of fun i j => L (x i) (x j)).det)
      (Measure.pi (fun _ => μ))) ∧
    (∀ m, Integrable (fun y : Fin m → Y => (Matrix.of fun i j => R (y i) (y j)).det)
      (Measure.pi (fun _ => ν))) ∧
    (∀ᶠ n in atTop, ∀ m, Integrable
      (fun z : Fin m → X ⊕ Y => (Matrix.of fun i j => K (T n) (z i) (z j)).det)
      (Measure.pi (fun _ => ρ))) ∧
    Tendsto (fun n => ∑' m : ℕ, (-1 : ℝ)^m / m.factorial *
      ∫ z : Fin m → X ⊕ Y, (Matrix.of fun i j => K (T n) (z i) (z j)).det
        ∂(Measure.pi (fun _ => ρ))) atTop
      (𝓝 ((∑' m : ℕ, (-1 : ℝ)^m / m.factorial *
        ∫ x : Fin m → X, (Matrix.of fun i j => L (x i) (x j)).det ∂(Measure.pi (fun _ => μ))) *
      (∑' m : ℕ, (-1 : ℝ)^m / m.factorial *
        ∫ y : Fin m → Y, (Matrix.of fun i j => R (y i) (y j)).det ∂(Measure.pi (fun _ => ν)))))
          := by
  classical
  intro X Y μ ν ρ clock coord active K L R
  -- The measures stay on the original labeled half-lines.
  let : SigmaFinite μ := inferInstanceAs
    (SigmaFinite ((Measure.count : Measure (Fin k)).prod (volume.restrict (Ioi a))))
  let : SigmaFinite ν := inferInstanceAs
    (SigmaFinite ((Measure.count : Measure (Fin l)).prod (volume.restrict (Ioi b))))
  let : SigmaFinite (μ.map (Sum.inl : X → X ⊕ Y)) :=
    (show MeasurableEmbedding (Sum.inl : X → X ⊕ Y) from
      ⟨Sum.inl_injective, measurable_inl, fun _ hs => hs.inl_image⟩).sigmaFinite_map
  let : SigmaFinite (ν.map (Sum.inr : Y → X ⊕ Y)) :=
    (show MeasurableEmbedding (Sum.inr : Y → X ⊕ Y) from
      ⟨Sum.inr_injective, measurable_inr, fun _ hs => hs.inr_image⟩).sigmaFinite_map
  let : SigmaFinite ρ := inferInstanceAs (SigmaFinite (μ.map Sum.inl + ν.map Sum.inr))
  have hmclock (r : ℝ) : Measurable (clock r) := measurable_fun_sum
    ((measurable_of_finite t).comp measurable_fst)
    (((measurable_of_finite s).comp measurable_fst).add_const r)
  have hmcoord : Measurable coord := measurable_fun_sum measurable_snd measurable_snd
  -- Both threshold masks are measurable and supported on the fixed half-lines.
  have hmthreshold : Measurable (Sum.elim (fun x : X => h x.1) (fun y : Y => g y.1)) :=
    measurable_fun_sum ((measurable_of_finite h).comp measurable_fst)
      ((measurable_of_finite g).comp measurable_fst)
  have hactive : MeasurableSet {x | active x} := by
    let base : X ⊕ Y → ℝ := Sum.elim (fun _ => a) (fun _ => b)
    have hbase : Measurable base := measurable_fun_sum measurable_const measurable_const
    convert (measurableSet_lt hmthreshold hmcoord).inter
      (measurableSet_lt hbase hmcoord) using 1
    ext x
    rcases x with u | v
    · change h u.1 < u.2 ↔ h u.1 < u.2 ∧ a < u.2
      exact ⟨fun hu => ⟨hu, (ha u.1).trans_lt hu⟩, And.left⟩
    · change g v.1 < v.2 ↔ g v.1 < v.2 ∧ b < v.2
      exact ⟨fun hv => ⟨hv, (hb v.1).trans_lt hv⟩, And.left⟩
  have hKm (r : ℝ) : Measurable (fun p : (X ⊕ Y) × (X ⊕ Y) => K r p.1 p.2) := by
    exact (measurable_physicalAiry_entry
      (((hmclock r).comp measurable_snd).sub ((hmclock r).comp measurable_fst))
      (hmcoord.comp measurable_fst) (hmcoord.comp measurable_snd)).ite
      ((measurable_fst hactive).inter (measurable_snd hactive)) measurable_const
  have hLm : Measurable (fun p : X × X => L p.1 p.2) :=
    (hKm 0).comp ((measurable_inl.comp measurable_fst).prodMk
      (measurable_inl.comp measurable_snd))
  have hRm : Measurable (fun p : Y × Y => R p.1 p.2) :=
    (hKm 0).comp ((measurable_inr.comp measurable_fst).prodMk
      (measurable_inr.comp measurable_snd))
  let S : (X ⊕ Y) → (X ⊕ Y) → ℝ := fun x y =>
    match x, y with
    | .inl u, .inl v => L u v
    | .inr u, .inr v => R u v
    | _, _ => 0
  have hSm : Measurable (fun p : (X ⊕ Y) × (X ⊕ Y) => S p.1 p.2) := by
    -- On the two same-block rectangles the limit uses the unshifted kernel.
    let U : Set (X ⊕ Y) := Sum.inl '' univ
    let V : Set (X ⊕ Y) := Sum.inr '' univ
    have hU : MeasurableSet U := MeasurableSet.univ.inl_image
    have hV : MeasurableSet V := MeasurableSet.univ.inr_image
    let W : Set ((X ⊕ Y) × (X ⊕ Y)) := (U ×ˢ U) ∪ (V ×ˢ V)
    have hW : MeasurableSet W := (hU.prod hU).union (hV.prod hV)
    have hm := @Measurable.ite _ _ _ _ _ _ (fun p => p ∈ W) (Classical.decPred _) hW (hKm 0)
      (measurable_const (a := (0 : ℝ)))
    convert hm using 1
    funext ⟨x, y⟩
    cases x <;> cases y <;> simp [W, U, V, S, L, R]
  -- One positive contour offset works for all within-block gaps and the tail.
  obtain ⟨δ, hδ, hδ1, ht, hs⟩ := exists_airy_clock_gap t s
  let c := δ / 4
  have hc : 0 < c := by dsimp [c]; linarith
  obtain ⟨B, hB, hentry⟩ := physicalAirySpectralKernel_shared_bound hc
    (show 2 * c < δ by dsimp [c]; linarith)
  let w := fun z : X ⊕ Y => Real.exp (-c * coord z)
  have hwpos (z) : 0 < w z := Real.exp_pos _
  have hwm : Measurable w := Real.measurable_exp.comp (measurable_const.mul hmcoord)
  have hhalf (r : ℝ) : IntegrableOn (fun x : ℝ => Real.exp (-c*x)^2) (Ioi r) := by
    convert integrableOn_exp_mul_Ioi (show -2*c < 0 by linarith) r using 1
    ext x
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  have hwX : Integrable (fun x : X => w (.inl x)^2) μ := by
    change Integrable (fun x : X => Real.exp (-c*x.2)^2) μ
    simpa only [one_mul] using
      (integrable_const (μ := (Measure.count : Measure (Fin k))) (1 : ℝ)).mul_prod (hhalf a)
  have hwY : Integrable (fun y : Y => w (.inr y)^2) ν := by
    change Integrable (fun y : Y => Real.exp (-c*y.2)^2) ν
    simpa only [one_mul] using
      (integrable_const (μ := (Measure.count : Measure (Fin l))) (1 : ℝ)).mul_prod (hhalf b)
  have hw : Integrable (fun z => w z ^ 2) ρ :=
    integrable_add_measure.mpr
      ⟨(integrable_map_measure (hwm.pow_const 2).aestronglyMeasurable
          measurable_inl.aemeasurable).mpr hwX,
        (integrable_map_measure (hwm.pow_const 2).aestronglyMeasurable
          measurable_inr.aemeasurable).mpr hwY⟩
  have hmasked (r : ℝ) (x y : X ⊕ Y)
      (hd : clock r y - clock r x ≤ 0 ∨ δ ≤ clock r y - clock r x) :
      |K r x y| ≤ B * w x * w y := by
    -- Inactive rows or columns vanish, and the mask leaves active entries unchanged.
    by_cases hm : active x ∧ active y
    · simpa only [K, ite_eq_left hm] using hentry _ _ _ hd
    · simp only [K, ite_eq_right hm, abs_zero]
      exact mul_nonneg (mul_nonneg hB (hwpos x).le) (hwpos y).le
  have hLbound (x y : X) : |L x y| ≤ B * w (.inl x) * w (.inl y) :=
    hmasked 0 (.inl x) (.inl y) (ht x.1 y.1)
  have hRbound (x y : Y) : |R x y| ≤ B * w (.inr x) * w (.inr y) := by
    apply hmasked
    change s y.1 + 0 - (s x.1 + 0) ≤ 0 ∨ δ ≤ s y.1 + 0 - (s x.1 + 0)
    simpa only [add_zero] using hs x.1 y.1
  have hsep : ∀ᶠ n in atTop, ∀ i j, 1 ≤ s j + T n - t i := by
    apply eventually_all.mpr
    intro i
    apply eventually_all.mpr
    intro j
    filter_upwards [hT.eventually (eventually_ge_atTop (1 + t i - s j))] with n hn
    linarith
  have hbound : ∀ᶠ n in atTop, ∀ x y, |K (T n) x y| ≤ B * w x * w y := by
    filter_upwards [hsep] with n hn
    intro x y
    apply hmasked
    rcases x with x | x <;> rcases y with y | y
    · exact ht x.1 y.1
    · exact Or.inr (hδ1.trans (hn x.1 y.1))
    · have hp := hn y.1 x.1
      exact Or.inl (show t y.1 - (s x.1 + T n) ≤ 0 by linarith)
    · rw [show clock (T n) (.inr y) - clock (T n) (.inr x) = s y.1 - s x.1 by
        change (s y.1 + T n) - (s x.1 + T n) = _; ring]
      exact hs x.1 y.1
  -- Common shifts cancel inside the second block. Cross-block entries decay
  -- in the corresponding positive or negative clock branch.
  have hlim (x y : X ⊕ Y) : Tendsto (fun n => K (T n) x y) atTop (𝓝 (S x y)) := by
    rcases x with x | x <;> rcases y with y | y
    · exact tendsto_const_nhds
    · by_cases hm : active (.inl x) ∧ active (.inr y)
      · have hshift : Tendsto (fun n => s y.1 + T n - t x.1) atTop atTop := by
          apply tendsto_atTop.mpr
          intro r
          filter_upwards [hT.eventually (eventually_ge_atTop (r + t x.1 - s y.1))] with n hn
          linarith
        simp only [K, ite_eq_left hm]
        change Tendsto (fun n => physicalAirySpectralKernel (s y.1 + T n - t x.1) x.2 y.2)
          atTop (𝓝 0)
        exact (physicalAirySpectralKernel_cross_decay x.2 y.2).1.comp hshift
      · simpa only [K, ite_eq_right hm] using
          (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))
    · by_cases hm : active (.inr x) ∧ active (.inl y)
      · have hshift : Tendsto (fun n => s x.1 + T n - t y.1) atTop atTop := by
          apply tendsto_atTop.mpr
          intro r
          filter_upwards [hT.eventually (eventually_ge_atTop (r + t y.1 - s x.1))] with n hn
          linarith
        simp only [K, ite_eq_left hm]
        change Tendsto (fun n => physicalAirySpectralKernel (t y.1 - (s x.1 + T n)) x.2 y.2)
          atTop (𝓝 0)
        simpa only [Function.comp_def, neg_sub] using
          (physicalAirySpectralKernel_cross_decay x.2 y.2).2.comp hshift
      · simpa only [K, ite_eq_right hm] using
          (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))
    · apply (tendsto_const_nhds (x := R x y)).congr
      intro n
      dsimp [K, R, clock]
      rw [show s y.1 + T n - (s x.1 + T n) = s y.1 + 0 - (s x.1 + 0) by ring]
  -- Dominate the Fredholm expansion on the fixed space, then factor the limit.
  have hconv := tendsto_fredholm_expansion ρ (fun n => K (T n)) S
    (fun n => hKm (T n)) hSm w hwpos hwm hw B hB hbound hlim
  have hfactor := fredholm_direct_sum_series μ ν L R hLm hRm
    (fun x => w (.inl x)) (fun y => w (.inr y)) (fun x => hwpos (.inl x))
    (fun y => hwpos (.inr y)) hwX hwY B B hB hB hLbound hRbound
  exact ⟨hfactor.1, hfactor.2.1, hconv.2.1, hfactor.2.2.2 ▸ hconv.2.2.2.2⟩

end PathLaws
